/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Order.Floor.Defs

/-! # Inconsistency of fully partitioned maximum likelihood under the multispecies coalescent -/

@[expose] public section

namespace WantedExt.Biology.PartitionedLikelihoodInconsistencyWanted

open MeasureTheory Filter Topology
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

/-- Per-branch rate parameters, indexed by the cluster below the branch: `θ` scales the
pairwise coalescence rate (`2 / θ`), and `μ` is the CFN mutation rate. -/
structure BranchRates where
  θ : ℝ
  μ : ℝ

/-- An ancestral lineage during the MSC construction: the taxa below it and the substitution
length accumulated since its top node. -/
structure Lineage (n : ℕ) where
  taxa : Finset (Fin n)
  acc : ℝ

/-- Simulation state: formed gene-tree clusters, substitution lengths above each cluster,
parent clusters, and the noise counter. -/
structure SimState (n : ℕ) where
  clusters : List (Finset (Fin n))
  lengths : Finset (Fin n) → ℝ
  parent : Finset (Fin n) → Finset (Fin n)
  counter : ℕ

/-- A gene tree: its clusters, the substitution length above each cluster, and parent
clusters. -/
structure GeneTree (n : ℕ) where
  clusters : List (Finset (Fin n))
  lengths : Finset (Fin n) → ℝ
  parent : Finset (Fin n) → Finset (Fin n)

/-- All index pairs `(i, j)` with `i < j < k`, in lexicographic order. -/
def pairsIdx (k : ℕ) : List (ℕ × ℕ) :=
  (List.finRange k).flatMap fun i =>
    ((List.finRange k).drop (i + 1)).map fun j => (i, j)

/-- Length of the branch above a subtree root: pendant lengths at leaves, stored lengths
at internal nodes. -/
def aboveLen (n : ℕ) (π : Fin n → ℝ) : SpeciesTree n → ℝ
  | .leaf i => π i
  | .node _ _ t => t

/-- Time of a subtree root, with leaves at time `0`. Totalized by `max` on
non-ultrametric inputs. -/
def nodeTime (n : ℕ) (π : Fin n → ℝ) : SpeciesTree n → ℝ
  | .leaf _ => 0
  | .node l r _ => max (nodeTime n π l + aboveLen n π l) (nodeTime n π r + aboveLen n π r)

/-- Time at which lineages exit the branch above a subtree root. -/
def exitTime (n : ℕ) (π : Fin n → ℝ) (σ : SpeciesTree n) : ℝ :=
  nodeTime n π σ + aboveLen n π σ

/-- Lineage sets below sibling subtrees are disjoint. -/
def DisjointTaxa (n : ℕ) : SpeciesTree n → Prop
  | .leaf _ => True
  | .node l r _ => DisjointTaxa n l ∧ DisjointTaxa n r ∧ Disjoint l.taxa r.taxa

/-- Every species in `Fin n` labels exactly one leaf. -/
def WellFormed (n : ℕ) (σ : SpeciesTree n) : Prop :=
  DisjointTaxa n σ ∧ σ.taxa = Finset.univ

/-- All lengths stored at internal vertices, including this subtree's root, are positive. -/
def PositiveInternalLengths (n : ℕ) : SpeciesTree n → Prop
  | .leaf _ => True
  | .node l r t =>
      PositiveInternalLengths n l ∧ PositiveInternalLengths n r ∧ 0 < t

/-- Internal edges below the root have positive lengths; the stored root value is
unrestricted since the root population lasts until all lineages coalesce. -/
def AdmissibleLengths (n : ℕ) : SpeciesTree n → Prop
  | .leaf _ => True
  | .node l r _ => PositiveInternalLengths n l ∧ PositiveInternalLengths n r

/-- Both daughter lineages reach every internal node at the same time. -/
def Ultrametric (n : ℕ) (π : Fin n → ℝ) : SpeciesTree n → Prop
  | .leaf _ => True
  | .node l r _ =>
      Ultrametric n π l ∧ Ultrametric n π r ∧
        nodeTime n π l + aboveLen n π l = nodeTime n π r + aboveLen n π r

/-- Noise stream: one uniform draw per natural-number index. -/
abbrev Noise := ℕ → unitInterval

/-- The law of the noise stream: independent uniforms. -/
noncomputable def noiseLaw : Measure Noise :=
  Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))

open Classical in
/-- Merge the `i`-th and `j`-th lineages after waiting `wait`, finalizing both substitution
lengths. All other lineages accumulate `μ * wait`. Off-list indices are totalized. -/
noncomputable def mergePairAt (n : ℕ) (μ τ wait : ℝ) (i j : ℕ)
    (lins : List (Lineage n)) (st : SimState n) :
    List (Lineage n) × ℝ × SimState n :=
  match lins[i]?, lins[j]? with
  | some A, some B =>
      let adv : Lineage n → Lineage n := fun L => ⟨L.taxa, L.acc + μ * wait⟩
      let rest := ((lins.eraseIdx j).eraseIdx i).map adv
      let C : Finset (Fin n) := A.taxa ∪ B.taxa
      let newLen : Finset (Fin n) → ℝ := fun D =>
        if D = A.taxa then A.acc + μ * wait
        else if D = B.taxa then B.acc + μ * wait
        else st.lengths D
      let newPar : Finset (Fin n) → Finset (Fin n) := fun D =>
        if D = A.taxa then C else if D = B.taxa then C else st.parent D
      (⟨C, 0⟩ :: rest, τ + wait,
        ⟨C :: st.clusters, newLen, newPar, st.counter + 2⟩)
  | _, _ => (lins, τ, st)

open Classical in
/-- Merge a uniformly chosen pair of lineages, drawing the pair index from the noise. -/
noncomputable def mscMergeDraw (n : ℕ) (noise : Noise) (μ τ wait : ℝ)
    (lins : List (Lineage n)) (st : SimState n) :
    List (Lineage n) × ℝ × SimState n :=
  let k := lins.length
  let npairs := k.choose 2
  let idx : ℕ :=
    Nat.floor ((noise (st.counter + 1) : ℝ) * (npairs : ℝ)) % npairs
  match (pairsIdx k)[idx]? with
  | some (i, j) => mergePairAt n μ τ wait i j lins st
  | none => (lins, τ, ⟨st.clusters, st.lengths, st.parent, st.counter + 2⟩)

open Classical in
/-- One coalescence step inside a species branch: draw an exponential waiting time at total
rate `C(k,2) * 2 / θ` and either merge a uniform pair or, past a finite deadline, advance
all lineages to it. A root branch (`none`) always merges while two lineages remain. -/
noncomputable def mscBranchEvent (n : ℕ) (noise : Noise) (θ μ τ : ℝ)
    (deadline : Option ℝ) (lins : List (Lineage n)) (st : SimState n) :
    List (Lineage n) × ℝ × SimState n :=
  let k := lins.length
  let npairs := k.choose 2
  let rate : ℝ := if 0 < θ then (npairs : ℝ) * 2 / θ else 0
  if 0 < rate then
    let wait : ℝ := -Real.log (noise st.counter : ℝ) / rate
    match deadline with
    | some d =>
        if τ + wait ≤ d then mscMergeDraw n noise μ τ wait lins st
        else
          let adv : Lineage n → Lineage n := fun L => ⟨L.taxa, L.acc + μ * (d - τ)⟩
          (lins.map adv, d, ⟨st.clusters, st.lengths, st.parent, st.counter + 1⟩)
    | none => mscMergeDraw n noise μ τ wait lins st
  else
    match deadline with
    | some d =>
        let adv : Lineage n → Lineage n := fun L => ⟨L.taxa, L.acc + μ * (d - τ)⟩
        (lins.map adv, d, st)
    | none => mergePairAt n μ τ 0 0 1 lins st

open Classical in
/-- A coalescence step that is the identity once fewer than two lineages remain or a
finite deadline is reached. -/
noncomputable def mscBranchStep (n : ℕ) (noise : Noise) (θ μ τ : ℝ)
    (deadline : Option ℝ) (lins : List (Lineage n)) (st : SimState n) :
    List (Lineage n) × ℝ × SimState n :=
  match lins with
  | [] => (lins, τ, st)
  | [_] => (lins, τ, st)
  | _ :: _ :: _ =>
      match deadline with
      | some d =>
          if d ≤ τ then (lins, τ, st)
          else mscBranchEvent n noise θ μ τ deadline lins st
      | none => mscBranchEvent n noise θ μ τ deadline lins st

open Classical in
/-- Run one species branch: fold coalescence steps, then advance surviving lineages to a
finite deadline. Each step merges a pair or finishes, so `length + 1` steps suffice. -/
noncomputable def runMscBranch (n : ℕ) (noise : Noise) (θ μ τ : ℝ)
    (deadline : Option ℝ) (lins : List (Lineage n)) (st : SimState n) :
    List (Lineage n) × ℝ × SimState n :=
  let fuel := lins.length + 1
  let (lins', τ', st') :=
    (List.range fuel).foldl
      (fun (acc : List (Lineage n) × ℝ × SimState n) _ =>
        mscBranchStep n noise θ μ acc.2.1 deadline acc.1 acc.2.2)
      (lins, τ, st)
  match deadline with
  | some d =>
      let adv : Lineage n → Lineage n :=
        fun L => ⟨L.taxa, L.acc + μ * max (d - τ') 0⟩
      (lins'.map adv, max τ' d, st')
  | none => (lins', τ', st')

open Classical in
/-- Process a species subtree, returning the lineages exiting the branch above its root.
Daughter lineages join at the node time and run the branch above the node. -/
noncomputable def processSubtree (n : ℕ) (noise : Noise)
    (ρ : Finset (Fin n) → BranchRates) (π : Fin n → ℝ) (σ : SpeciesTree n)
    (st : SimState n) : List (Lineage n) × SimState n :=
  match σ with
  | .leaf i =>
      let st1 : SimState n :=
        ⟨{i} :: st.clusters, st.lengths, st.parent, st.counter⟩
      let (lins, _, st2) :=
        runMscBranch n noise (ρ {i}).θ (ρ {i}).μ 0 (some (π i)) [⟨{i}, 0⟩] st1
      (lins, st2)
  | .node l r t =>
      let (ll, st1) := processSubtree n noise ρ π l st
      let (rl, st2) := processSubtree n noise ρ π r st1
      let τnode := max (exitTime n π l) (exitTime n π r)
      let C := l.taxa ∪ r.taxa
      let μnode := (ρ C).μ
      let advL : Lineage n → Lineage n :=
        fun L => ⟨L.taxa, L.acc + μnode * (τnode - exitTime n π l)⟩
      let advR : Lineage n → Lineage n :=
        fun L => ⟨L.taxa, L.acc + μnode * (τnode - exitTime n π r)⟩
      let (lins, _, st3) :=
        runMscBranch n noise (ρ C).θ μnode τnode (some (τnode + t))
          (ll.map advL ++ rl.map advR) st2
      (lins, st3)

open Classical in
/-- Process the whole species tree: daughter lineages join at the root and coalesce to
one lineage in the infinite root population. -/
noncomputable def processRoot (n : ℕ) (noise : Noise)
    (ρ : Finset (Fin n) → BranchRates) (π : Fin n → ℝ) (σ : SpeciesTree n)
    (st : SimState n) : List (Lineage n) × SimState n :=
  match σ with
  | .leaf i => ([⟨{i}, 0⟩], ⟨{i} :: st.clusters, st.lengths, st.parent, st.counter⟩)
  | .node l r _ =>
      let (ll, st1) := processSubtree n noise ρ π l st
      let (rl, st2) := processSubtree n noise ρ π r st1
      let τnode := max (exitTime n π l) (exitTime n π r)
      let C := l.taxa ∪ r.taxa
      let μroot := (ρ C).μ
      let advL : Lineage n → Lineage n :=
        fun L => ⟨L.taxa, L.acc + μroot * (τnode - exitTime n π l)⟩
      let advR : Lineage n → Lineage n :=
        fun L => ⟨L.taxa, L.acc + μroot * (τnode - exitTime n π r)⟩
      let (lins, _, st3) :=
        runMscBranch n noise (ρ C).θ μroot τnode none
          (ll.map advL ++ rl.map advR) st2
      (lins, st3)

open Classical in
/-- The gene tree drawn from the multispecies coalescent on a species tree: simulate the
coalescent from noise counter `start` and return the gene tree with the next counter. -/
noncomputable def geneTreeOfNoise (n : ℕ) (noise : Noise) (σ : SpeciesTree n)
    (ρ : Finset (Fin n) → BranchRates) (π : Fin n → ℝ) (start : ℕ) :
    GeneTree n × ℕ :=
  let st0 : SimState n := ⟨[], fun _ => 0, fun _ => Finset.univ, start⟩
  let (_, st1) := processRoot n noise ρ π σ st0
  (⟨st1.clusters, st1.lengths, st1.parent⟩, st1.counter)

/-- The CFN change probability across substitution length `lam`: `(1 - e ^ (-2λ)) / 2`. -/
noncomputable def cfnFlipProb (lam : ℝ) : ℝ :=
  (1 - Real.exp (-2 * lam)) / 2

open Classical in
/-- Sample binary states for all gene-tree clusters, parents before children: the root
cluster draws a uniform state and each other cluster flips its parent state with the
CFN probability of its substitution length. -/
noncomputable def sampleStates (n : ℕ) (noise : Noise) (G : GeneTree n) (start : ℕ) :
    ((Finset (Fin n) → Fin 2) × ℕ) :=
  let ks : List ℕ := (List.range (n + 1)).reverse
  let step := fun (acc : (Finset (Fin n) → Fin 2) × ℕ) (k : ℕ) =>
    let layer : List (Finset (Fin n)) :=
      G.clusters.filter (fun C => C.card = k)
    layer.foldl
      (fun (acc2 : (Finset (Fin n) → Fin 2) × ℕ) (C : Finset (Fin n)) =>
        if C = Finset.univ then
          let s : Fin 2 := if (noise acc2.2 : ℝ) < 1 / 2 then 0 else 1
          ((fun D => if D = C then s else acc2.1 D), acc2.2 + 1)
        else
          let p := cfnFlipProb (G.lengths C)
          let par := acc2.1 (G.parent C)
          let s : Fin 2 :=
            if (noise acc2.2 : ℝ) < p then (if par = 0 then 1 else 0) else par
          ((fun D => if D = C then s else acc2.1 D), acc2.2 + 1))
      acc
  ks.foldl step ((fun _ => 0), start)

open Classical in
/-- Sample one binary site pattern down a gene tree under CFN. -/
noncomputable def sampleSite (n : ℕ) (noise : Noise) (G : GeneTree n) (start : ℕ) :
    ((Fin n → Fin 2) × ℕ) :=
  let (states, c') := sampleStates n noise G start
  ((fun i => states {i}), c')

open Classical in
/-- Sample one locus: draw a gene tree from the multispecies coalescent, then evolve `L`
independent binary sites down it under CFN. -/
noncomputable def sampleLocus (n : ℕ) (noise : Noise) (σ : SpeciesTree n)
    (ρ : Finset (Fin n) → BranchRates) (π : Fin n → ℝ) (L : ℕ) (start : ℕ) :
    ((Fin L → Fin n → Fin 2) × ℕ) :=
  let (G, c1) := geneTreeOfNoise n noise σ ρ π start
  let (sites, c2) :=
    (List.range L).foldl
      (fun (acc : List (Fin n → Fin 2) × ℕ) _ =>
        let (pat, c') := sampleSite n noise G acc.2
        (acc.1 ++ [pat], c'))
      ([], c1)
  ((fun i : Fin L => (sites[i.val]?).getD (fun _ => 0)), c2)

open Classical in
/-- Sample `m` independent loci under MSC+CFN on a species tree with rates. -/
noncomputable def sampleLoci (n : ℕ) (noise : Noise) (σ : SpeciesTree n)
    (ρ : Finset (Fin n) → BranchRates) (π : Fin n → ℝ) (L m : ℕ) :
    (Fin m → Fin L → Fin n → Fin 2) :=
  let (loci, _) :=
    (List.range m).foldl
      (fun (acc : List (Fin L → Fin n → Fin 2) × ℕ) _ =>
        let (loc, c') := sampleLocus n noise σ ρ π L acc.2
        (acc.1 ++ [loc], c'))
      ([], 0)
  (fun j : Fin m => (loci[j.val]?).getD (fun _ _ => 0))

/-- The two leaf pairs of quartet `q`: `0` is `{0,1}|{2,3}`, `1` is `{0,2}|{1,3}`,
and `2` is `{0,3}|{1,2}`. -/
def quartetPairs (q : Fin 3) : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  if q = 0 then ((0, 1), (2, 3))
  else if q = 1 then ((0, 2), (1, 3))
  else ((0, 3), (1, 2))

/-- The three unrooted quartet splits on four taxa, as sets of two pairs. -/
def quartetSplit (q : Fin 3) : Finset (Finset (Fin 4)) :=
  if q = 0 then {{0, 1}, {2, 3}}
  else if q = 1 then {{0, 2}, {1, 3}}
  else {{0, 3}, {1, 2}}

/-- CFN transition probability across substitution length `lam`: no change with
`(1 + e ^ (-2λ)) / 2`, change with `(1 - e ^ (-2λ)) / 2`. -/
noncomputable def cfnTrans (x y : Fin 2) (lam : ℝ) : ℝ :=
  if x = y then (1 + Real.exp (-2 * lam)) / 2 else (1 - Real.exp (-2 * lam)) / 2

/-- CFN likelihood of binary pattern `χ` on quartet `q` with branch lengths `Λ`
(pendant, pendant, internal, pendant, pendant): uniform root state, summed over the
two internal node states. -/
noncomputable def cfnQuartetLik (q : Fin 3) (lam : Fin 5 → ℝ)
    (χ : Fin 4 → Fin 2) : ℝ :=
  let ((i1, i2), (j1, j2)) := quartetPairs q
  ∑ a : Fin 2, ∑ b : Fin 2, (1 / 2 : ℝ) *
    (cfnTrans (χ i1) a (lam 0) * cfnTrans (χ i2) a (lam 1) *
      cfnTrans a b (lam 2) * cfnTrans (χ j1) b (lam 3) * cfnTrans (χ j2) b (lam 4))

/-- Fully partitioned log-likelihood of quartet `q` with per-locus branch lengths: the
paper's `ℓ*(T, Λ₁, …, Λₘ) = Σⱼ Σᵢ log L(T, Λⱼ, χᵢⱼ)`. -/
noncomputable def partitionedLogLik {m L : ℕ} (q : Fin 3)
    (lam : Fin m → Fin 5 → ℝ) (X : Fin m → Fin L → Fin 4 → Fin 2) : ℝ :=
  ∑ j, ∑ i, Real.log (cfnQuartetLik q (lam j) (X j i))

/-- Maximum partitioned log-likelihood of quartet `q`: the supremum over strictly
positive per-locus branch lengths, where every pattern has positive probability. This
equals the paper's maximum over `Λ ≥ 0`, whose boundary values are `-∞` unless all
observed patterns keep positive probability, hence a limit of interior values. -/
noncomputable def mlValue {m L : ℕ} (q : Fin 3)
    (X : Fin m → Fin L → Fin 4 → Fin 2) : ℝ :=
  sSup {v | ∃ lam : Fin m → Fin 5 → ℝ,
    (∀ j e, 0 < lam j e) ∧ v = partitionedLogLik q lam X}

open Classical in
/-- The fully partitioned maximum likelihood quartets: those attaining the largest
value over the three quartets. -/
noncomputable def mlQuartets {m L : ℕ}
    (X : Fin m → Fin L → Fin 4 → Fin 2) : Finset (Fin 3) :=
  Finset.univ.filter (fun q => ∀ q', mlValue q' X ≤ mlValue q X)

open Classical in
/-- The unrooted quartet of a rooted four-taxon species tree: the split induced by a
two-taxon cluster. Totalized on trees without one. -/
noncomputable def speciesQuartet (σ : SpeciesTree 4) : Fin 3 :=
  let C : Finset (Fin 4) :=
    if h : ∃ C ∈ σ.clusters, C.card = 2 then Classical.choose h else {0, 1}
  let S : Finset (Finset (Fin 4)) := {C, Finset.univ \ C}
  if S = quartetSplit 0 then 0 else if S = quartetSplit 1 then 1 else 2

/-- The event that the partitioned-ML quartet from the first `m` loci is unique and
differs from the species tree's quartet. -/
noncomputable def misleadingEvent (σ : SpeciesTree 4)
    (ρ : Finset (Fin 4) → BranchRates) (π : Fin 4 → ℝ) (L m : ℕ) : Set Noise :=
  {ω | (mlQuartets (sampleLoci 4 ω σ ρ π L m)).card = 1 ∧
    ∀ q ∈ mlQuartets (sampleLoci 4 ω σ ρ π L m), q ≠ speciesQuartet σ}

/-- **Inconsistency of fully partitioned maximum likelihood under the multispecies
coalescent.** For every locus length `L ≥ 1` there is a four-species ultrametric species
tree with positive branch lengths and positive branch-specific rates `(θ, μ)` such that,
for data generated under MSC+CFN, as the number of loci `m → ∞` the partitioned maximum
likelihood quartet is unique and differs from the species tree's quartet with probability
tending to `1`.

The source proves this four-taxon case: the true quartet is `ab|cd` while partitioned
likelihood converges to `ac|bd` on a Felsenstein-zone tree with long `a, c` branches. The
source chooses a species tree that is highly likely to produce gene trees matching it.
`L ≥ 1` is the source's hypothesis, stated in its Claims; `L = 0` carries no information.
Branch times are in one scale with per-branch coalescence (`2 / θ`) and mutation (`μ`) rates,
a reparametrization of the source's per-branch lengths and rates. Probabilities use the noise
outer measure.

Sources: S. Roch, M. Nute and T. Warnow, *Long-branch attraction in species tree
estimation: inconsistency of partitioned likelihood and topology-based summary methods*,
arXiv:1803.02800, Theorem 1, https://doi.org/10.48550/arXiv.1803.02800. Published version:
Systematic Biology 68 (2019) 281–297, https://doi.org/10.1093/sysbio/syy061. -/
public theorem_wanted fullyPartitionedML_positivelyMisleading (L : ℕ) (hL : 1 ≤ L) :
    ∃ (σ : SpeciesTree 4) (ρ : Finset (Fin 4) → BranchRates) (π : Fin 4 → ℝ),
      WellFormed 4 σ ∧ Ultrametric 4 π σ ∧ AdmissibleLengths 4 σ ∧
      (∀ i, 0 < π i) ∧ (∀ C, 0 < (ρ C).θ ∧ 0 < (ρ C).μ) ∧
      Tendsto (fun m : ℕ => noiseLaw.real (misleadingEvent σ ρ π L m)) atTop (𝓝 1)

end WantedExt.Biology.PartitionedLikelihoodInconsistencyWanted
