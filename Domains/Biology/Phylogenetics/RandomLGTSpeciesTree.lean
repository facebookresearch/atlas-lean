/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
public import MathlibExt.Probability.Distributions.PoissonVoid
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Species and gene topologies under random lateral gene transfer

The species tree is a dated binary hierarchy. An edge is named by its descendant clade.
Tracing a sampled leaf backwards switches its ancestral branch at each recipient it encounters.
Cuts of these ancestry paths give the gene splits. Only the sampled taxa and the unoriented
splits, not the transfer history, root, clock, or extinct labels, are visible to an estimator.

Sources: S. Roch and S. Snir, *Recovering the tree-like trend of evolution despite extensive
lateral genetic transfer: A probabilistic analysis*, arXiv:1206.3520, §§2–3,
https://arxiv.org/abs/1206.3520; J. Comput. Biol. 20 (2013), 93–112.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped NNReal ENNReal unitInterval

namespace Domains.Biology.Phylogenetics.RandomLGT

noncomputable section

/-- A species tree with extant labels `0,…,n−1` and extinct labels `n,…,n+m−1`.
Its nodes are a binary hierarchy; elapsed times increase strictly down each branch and
all extant tips are contemporaneous. Every original nonroot edge has positive transfer rate.
The root is at time zero and has at least two descendant leaves.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
structure SpeciesTree (n m : ℕ) where
  /-- Descendant leaf sets of all the vertices.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1 (clade coordinates). -/
  nodes : Finset (Finset ℕ)
  /-- The clades form a full binary hierarchy on the extant and extinct labels together.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  binary : IsBinaryHierarchy (range (n + m)) nodes
  /-- The root is bifurcating, not a single leaf.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  bifurcating : 2 ≤ n + m
  /-- At least one leaf is extant.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  extant_pos : 0 < n
  /-- Elapsed time from the root to each node, read only on the hierarchy.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  time : Finset ℕ → ℝ≥0
  /-- The root has elapsed time zero.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1 (choice of time origin). -/
  root_time : time (range (n + m)) = 0
  /-- A strict descendant has strictly greater elapsed time than its ancestor.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  increasing : ∀ A ∈ nodes, ∀ B ∈ nodes, A ⊂ B → time B < time A
  /-- All extant tips are at the same time from the root.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  contemporaneous : ∀ i < n, ∀ j < n, time {i} = time {j}
  /-- Transfer rate per unit time, indexed by the clade below the edge.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  rate : Finset ℕ → ℝ≥0
  /-- Every nonroot clade has strictly positive transfer rate on its incoming edge.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  rate_pos : ∀ C ∈ nodes.erase (range (n + m)), 0 < rate C

variable {n m : ℕ}

namespace SpeciesTree

/-- Nonroot clades, one for each original species-tree edge.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1 (clade coordinates). -/
def edges (T : SpeciesTree n m) := T.nodes.erase (range (n + m))

/-- For a nonroot clade `C`, the start of its incoming edge is the greatest elapsed time
among its strict ancestors; the empty supremum is zero.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1 (clade coordinates). -/
def start (T : SpeciesTree n m) (C : Finset ℕ) : ℝ≥0 :=
  (T.nodes.filter fun D => C ⊂ D).sup T.time

/-- The duration of the edge into a nonroot clade is its end time minus its start time.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
def duration (T : SpeciesTree n m) (C : Finset ℕ) : ℝ≥0 := T.time C - T.start C

/-- For a subset `X` of the leaf labels, the minimal connecting subtree uses just the edges
whose descendant clade contains at least one but not every member of `X`.

Sources: Roch and Snir, arXiv:1206.3520, §2.1, tree restriction. -/
def span (T : SpeciesTree n m) (X : Finset ℕ) :=
  T.edges.filter fun C => (X ∩ C).Nonempty ∧ ¬ X ⊆ C

/-- Weight of the minimal subtree joining a set `X` of taxa: sum of the rate times the
original duration on precisely the edges having members of `X` on both sides. For the empty
set or a singleton the sum is zero; for all extant labels this is the extant transfer weight.

Sources: Roch and Snir, arXiv:1206.3520, §2.1 and §3.2, before Lemma 1. -/
def spanWeight (T : SpeciesTree n m) (X : Finset ℕ) : ℝ≥0 :=
  ∑ C ∈ T.span X, T.rate C * T.duration C

/-- Independent Poisson recipient counts on the original branches miss every edge of the
subtree joining `X` with probability `exp (−Λ_X)`, including when no edge separates `X`.
The product uses independent counts of mean rate times duration; it puts no restriction on
counts outside the spanning subtree.

Sources: Roch and Snir, arXiv:1206.3520, Definition 3 and proof of Lemma 1. -/
theorem probability_no_recipient_on_span (T : SpeciesTree n m) (X : Finset ℕ) :
    (Measure.pi fun e : T.edges => poissonMeasure (T.rate e * T.duration e))
      {k | ∀ e : T.edges, e.val ∈ T.span X → k e = 0} =
      ENNReal.ofReal (Real.exp (-(T.spanWeight X : ℝ))) := by
  classical
  let s := (T.span X).subtype (· ∈ T.edges)
  have hS : (s.map (Function.Embedding.subtype (· ∈ T.edges))) = T.span X := by
    ext e
    simp [s, span, and_assoc]
  have he : (∑ e ∈ s, ((T.rate e * T.duration e : ℝ≥0) : ℝ)) = T.spanWeight X := by
    unfold spanWeight
    push_cast
    rw [← hS, Finset.sum_map]
    simp
  rw [← he, ← pi_poissonMeasure_zero_on (fun e : T.edges => T.rate e * T.duration e) s]
  congr 1
  ext k
  simp [s]

/-- The bounded-rates conditions with parameters `rλ,rτ,L,D`: each ratio is strictly between
zero and one; the two upper bounds are positive. On all original edges the rate lies in
`[rλ L,L]`. For every nonempty proper extant clade the sum of durations on edges projecting
to it lies in `[rτ D,D]`: the lengths are bounded *after* suppressing degree-two vertices.

Sources: Roch and Snir, arXiv:1206.3520, Definition 4. -/
def BoundedRates (T : SpeciesTree n m) (rλ rτ L D : ℝ≥0) : Prop :=
  0 < rλ ∧ rλ < 1 ∧ 0 < rτ ∧ rτ < 1 ∧ 0 < L ∧ 0 < D ∧
    (∀ C ∈ T.edges, rλ * L ≤ T.rate C ∧ T.rate C ≤ L) ∧
    ∀ A ∈ (T.span (range n)).image (fun C => range n ∩ C),
      let d := ∑ C ∈ T.edges.filter (fun C => range n ∩ C = A), T.duration C
      rτ * D ≤ d ∧ d ≤ D

end SpeciesTree

/-- One realization uses independent counts on the original edges, two independent uniform
numbers per potential event (position and donor), and an independent uniform number for each
extant leaf. The array of event seeds is countable; only as many as indicated by a count are read.

Sources: Roch and Snir, arXiv:1206.3520, Definition 3 (uniform-mark coordinates). -/
abbrev GeneSeeds (T : SpeciesTree n m) :=
  (T.edges → ℕ) × ((T.edges × ℕ × Bool → I) × (Fin n → I))

/-- Product law of the primitive draws for one gene: independently on each original edge a
Poisson count of mean rate times duration; all event marks and taxon-sampling marks are iid
uniform on the unit interval and independent of those counts.

Sources: Roch and Snir, arXiv:1206.3520, Definition 3. -/
def SpeciesTree.seedLaw (T : SpeciesTree n m) : Measure (GeneSeeds T) :=
  (Measure.pi fun e : T.edges => poissonMeasure (T.rate e * T.duration e)).prod
    ((Measure.infinitePi fun _ : T.edges × ℕ × Bool => (volume : Measure I)).prod
      (Measure.pi fun _ : Fin n => (volume : Measure I)))

private abbrev Jump := ℝ≥0 × Finset ℕ × Finset ℕ

private def SpeciesTree.donors (T : SpeciesTree n m) (R : Option ℝ≥0) (t : ℝ≥0)
    (A : Finset ℕ) :=
  T.edges.filter fun B => T.start B < t ∧ t < T.time B ∧
    match R with
    | none => True
    | some r => ∃ C ∈ T.nodes, A ⊆ C ∧ B ⊆ C ∧ t ≤ T.time C + r

private def SpeciesTree.jumps (T : SpeciesTree n m) (R : Option ℝ≥0) (z : GeneSeeds T) :
    List Jump :=
  let events : List Jump := T.edges.attach.toList.flatMap fun e =>
    (List.range (z.1 e)).map fun j =>
      let t := T.start e + T.duration e * (z.2.1 (e, j, false)).toNNReal
      let choices := T.donors R t e
      let i := ⌊(choices.card : ℝ) * (z.2.1 (e, j, true) : ℝ)⌋₊
      (t, e.val, choices.toList[i]?.getD e.val)
  events.mergeSort (fun a b => decide (b.1 ≤ a.1))

-- Looking backwards, any descendant label of the donor names the same ancestral lineage
-- at all older times. The order of the list is from the youngest transfer to the oldest.
private def ancestor (t : ℝ≥0) (x : ℕ) (events : List Jump) : ℕ :=
  events.foldl (fun a j =>
    if t < j.1 ∧ a ∈ j.2.1 then j.2.2.toList.headD a else a) x

private theorem ancestor_of_disjoint (t : ℝ≥0) (x : ℕ) (events : List Jump)
    (h : ∀ j ∈ events, t < j.1 → x ∉ j.2.1) : ancestor t x events = x := by
  induction events with
  | nil => rfl
  | cons j js ih =>
    have hj : ¬ (t < j.1 ∧ x ∈ j.2.1) := fun hh => h j (by simp) hh.1 hh.2
    simpa [ancestor, hj] using ih (fun k hk => h k (by simp [hk]))

/-- An unrooted observation consists of the retained leaf labels and the family of both sides
of its nontrivial-in-the-sense-of-nonempty bipartitions (pendant edges included). The root,
branch lengths and extinct labels are not part of the data.

Sources: Roch and Snir, arXiv:1206.3520, Definitions 2–3. -/
abbrev Observation := Finset ℕ × Finset (Finset ℕ)

private def splitObservation (S : Finset ℕ) (clades : Finset (Finset ℕ)) : Observation :=
  let sides := (clades.image (S ∩ ·)).filter fun C => C.Nonempty ∧ C ≠ S
  (S, sides ∪ sides.image (S \ ·))

/-- The unrooted extant species topology, obtained by restriction to the first `n` labels,
forgetting the root, and identifying duplicate split sides.

Sources: Roch and Snir, arXiv:1206.3520, §2.2, Problem statement. -/
def SpeciesTree.extantTopology (T : SpeciesTree n m) : Observation :=
  splitObservation (range n) T.nodes

/-- At time `t`, the sampled descendants of edge `C` are those sampled labels whose
backward ancestral representative is in `C`. Jumps `(time,recipient,donor)` are read in the
order supplied, youngest first for a physical transfer history.

Sources: Roch and Snir, arXiv:1206.3520, Definition 3 (backward form of a transfer). -/
def cut (S : Finset ℕ) (events : List (ℝ≥0 × Finset ℕ × Finset ℕ)) (C : Finset ℕ) (t : ℝ≥0) :=
  S.filter fun x => ancestor t x events ∈ C

/-- If every transfer recipient is on an original edge outside the subtree spanning `X` and
no later than that edge's end, the cut of any spanned edge agrees on `X` with its species cut
at every time from the start of that edge onward. All labels in `X` must be sampled. This
also handles transfers above all of `X`, and imposes no restrictions on the donors.

Sources: Roch and Snir, arXiv:1206.3520, proof of Lemma 1; cut formulation derived here. -/
theorem cut_on_span_of_miss (T : SpeciesTree n m) (X S C : Finset ℕ) (hXS : X ⊆ S)
    (hC : C ∈ T.span X) (t : ℝ≥0) (ht : T.start C ≤ t)
    (events : List (ℝ≥0 × Finset ℕ × Finset ℕ))
    (miss : ∀ j ∈ events, j.2.1 ∈ T.edges ∧ j.1 ≤ T.time j.2.1 ∧ j.2.1 ∉ T.span X) :
    X ∩ cut S events C t = X ∩ C := by
  obtain ⟨he, ⟨w, hw⟩, hn⟩ := mem_filter.mp hC
  have hCn := mem_of_mem_erase he
  have fixed (x : ℕ) (hx : x ∈ X) : ancestor t x events = x := by
    apply ancestor_of_disjoint
    intro j hj htime hxA
    obtain ⟨hA, hAend, hm⟩ := miss j hj
    have sub : X ⊆ j.2.1 := by
      by_contra h
      exact hm (mem_filter.mpr ⟨hA, ⟨x, mem_inter.mpr ⟨hx, hxA⟩⟩, h⟩)
    have hwC := (mem_inter.mp hw).2
    have hwA := sub (mem_inter.mp hw).1
    obtain h | h | h := T.binary.2.2.2.1 C hCn _ (mem_of_mem_erase hA)
    · have strict : C ⊂ j.2.1 := ssubset_of_subset_of_ne h (fun eq => hn (eq ▸ sub))
      have ha : T.time j.2.1 ≤ T.start C := Finset.le_sup (f := T.time)
        (mem_filter.mpr ⟨mem_of_mem_erase hA, strict⟩)
      exact (not_lt_of_ge (hAend.trans (ha.trans ht))) htime
    · exact hn (sub.trans h)
    · exact disjoint_left.mp h hwC hwA
  ext x
  by_cases hx : x ∈ X
  · simp [cut, hx, hXS hx, fixed x hx]
  · simp [hx]

open Classical in
private def observed (T : SpeciesTree n m) (S : Finset ℕ) (events : List Jump) : Observation :=
  splitObservation S (S.powerset.filter fun B => ∃ C ∈ T.edges, ∃ t : ℝ≥0,
    T.start C < t ∧ t < T.time C ∧ B = cut S events C t)

/-- For one gene, keep each extant taxon independently with sampling probability `p`.
Conditional on each branch's Poisson count, its positions are independently uniform in its
length. At a recipient choose uniformly from the contemporaneous branches: unrestricted for
`R = none`, or with common ancestor at most `r` time units back for `R = some r` (`r > 0` in
the model). Reading the transfers from youngest to oldest traces ancestry from recipient to
donor. The returned unoriented splits are the cuts of these paths on the sampled taxa.
Endpoints of the uniform draws and coincident event times have probability zero.

Sources: Roch and Snir, arXiv:1206.3520, Definitions 1–3; backward ancestry description of
chronological prune-and-regraft derived here. -/
def SpeciesTree.gene (T : SpeciesTree n m) (R : Option ℝ≥0) (p : I) (z : GeneSeeds T) :
    Observation :=
  let S := (univ.filter fun i : Fin n => z.2.2 i < p).image Fin.val
  observed T S (T.jumps R z)

/-- An observed split displays a proposed resolution on `X` when its trace on `X` is one
of the sides in the resolution. For a quartet use a four-element subset of the retained taxa
and a two-versus-two resolution of that subset.

Sources: Roch and Snir, arXiv:1206.3520, §3.1, quartet splits. -/
def displays (G : Observation) (X : Finset ℕ) (ρ : Finset (Finset ℕ)) : Bool :=
  decide ((G.2.filter fun C => X ∩ C ∈ ρ).Nonempty)

open Classical in
/-- Among the `N` gene topologies, the frequency of a resolution `ρ` on `X` is the count of
covering genes inducing `ρ` divided by the count of genes containing `X`. It is zero when no
gene contains `X`. On a four-set `X`, evaluate this at the three resolutions of `X`.

Sources: Roch and Snir, arXiv:1206.3520, §3.1, Figure 2. -/
def quartetFrequency {N : ℕ} (genes : Fin N → Observation) (X : Finset ℕ)
    (ρ : Finset (Finset ℕ)) : ℝ :=
  let covered := univ.filter fun i => X ⊆ (genes i).1
  ((covered.filter fun i => displays (genes i) X ρ).card : ℝ) / covered.card

/-- Failure of QuartetPlurality on `N` independent gene topologies: some maximum-frequency
resolution of a four-set of extant taxa is not displayed by the extant species tree. Counting
any such tie as failure makes the success guarantee independent of tie-breaking. Each gene
uses the indicated radius (`none` for unrestricted) and sampling probability `p`.

Sources: Roch and Snir, arXiv:1206.3520, §3.1, Figure 2 and proof of Theorem 1. -/
def SpeciesTree.failure (T : SpeciesTree n m) (N : ℕ) (R : Option ℝ≥0) (p : I) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin N => T.seedLaw) {z | ∃ X ∈ (range n).powersetCard 4,
    ∃ ρ ∈ resolutions X, ¬ displays T.extantTopology X ρ ∧
      ∀ σ ∈ resolutions X, quartetFrequency (fun i => T.gene R p (z i)) X σ ≤
        quartetFrequency (fun i => T.gene R p (z i)) X ρ}

/-- Failure probability of an estimator given only the `N` independent, unrooted gene
observations (unrestricted donors, taxon sampling probability `p`). The true extant split
system is used only to evaluate the estimator, never as its input.

Sources: Roch and Snir, arXiv:1206.3520, §2.2 and Theorem 2. -/
def SpeciesTree.estimationError (T : SpeciesTree n m) {N : ℕ} (p : I)
    (estimate : (Fin N → Observation) → Observation) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin N => T.seedLaw) {z |
    estimate (fun i => T.gene none p (z i)) ≠ T.extantTopology}

private def pickIndex (k : ℕ) (u : I) := min (k - 1) ⌊(k : ℝ) * (u : ℝ)⌋₊

private def waitTime (ν : ℝ≥0) (k : ℕ) (u : I) : ℝ≥0 :=
  (-Real.log (u : ℝ) / (k * (ν : ℝ))).toNNReal

/-- Forward pure-birth geometry at `n ≥ 2` extant species. Starting with two lineages at
time zero, the wait with `k` lineages has exponential rate `kν` for `ν > 0`; at the next birth
a uniform lineage splits. Its continuing daughter retains its old index and its other daughter
gets the next unused index. Stop just before the `(n+1)`st lineage is added, retaining the last
waiting time. Independently shuffle the final labels uniformly. The list gives the clade and
elapsed time of each vertex, including the contemporaneous tips. The three uniform marks per
step, in order, drive waiting time, splitting lineage and label permutation.

Sources: Roch and Snir, arXiv:1206.3520, §2.2 (Yule process) and proof of Lemma 4;
explicit labeling convention derived here. -/
def yuleGeometry (n : ℕ) (ν : ℝ≥0) (u : ℕ → I) : List (Finset ℕ × ℝ≥0) :=
  let init : ℝ≥0 × List (Finset ℕ × ℝ≥0) := (0, [({0, 1}, 0)])
  let state := (List.range (n - 2)).foldl (fun acc i =>
    let k := i + 2
    let t := acc.1 + waitTime ν k (u (3 * i))
    let j := pickIndex k (u (3 * i + 1))
    (t, (({j, k} : Finset ℕ), t) :: acc.2.map (fun a =>
      (if j ∈ a.1 then insert k a.1 else a.1, a.2)))) init
  let stop := state.1 + waitTime ν n (u (3 * (n - 2)))
  let π := (List.range n).foldl (fun (σ : ℕ ≃ ℕ) i =>
    σ.trans (Equiv.swap i (pickIndex (i + 1) (u (3 * i + 2))))) (Equiv.refl ℕ)
  (state.2 ++ (List.range n).map (fun i => (({i} : Finset ℕ), stop))).map
    (fun a => (a.1.image π, a.2))

/-- The probability (over a Yule species tree with positive birth rate `ν`) of geometries
that admit a dated species tree, and on which *every* assignment of transfer rates between
`rλ L` and `L`, for some `L > 0`, satisfying the extant weight budget `b`, has conditional
QuartetPlurality failure probability at most `ε` for `N` genes, radius `R` and sampling `p`.
There are no extinct lineages; the probability over genes is inside the one over trees.

Sources: Roch and Snir, arXiv:1206.3520, §2.2, Theorems 3–4. -/
def yuleGoodProbability (n N : ℕ) (ν rλ : ℝ≥0) (R : Option ℝ≥0) (p : I) (b ε : ℝ) : ℝ≥0∞ :=
  (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) {u |
    let g := yuleGeometry n ν u
    let matches := fun (T : SpeciesTree n 0) =>
      T.nodes = (g.map Prod.fst).toFinset ∧ ∀ a ∈ g, T.time a.1 = a.2
    (∃ T, matches T) ∧ ∀ (T : SpeciesTree n 0), matches T →
      (∃ L : ℝ≥0, 0 < L ∧ ∀ C ∈ T.edges, rλ * L ≤ T.rate C ∧ T.rate C ≤ L) →
      (T.spanWeight (range n) : ℝ) ≤ b → T.failure N R p ≤ ENNReal.ofReal ε}

/-- On a nonempty finite taxon type, suppose each chosen quartet resolution maximizes its
score among the resolutions of that four-set (with any tie-breaking). If each species
resolution strictly outscores its competitors, then the choices are compatible with the
species tree and every binary tree displaying all choices is label-preservingly isomorphic
to the species tree. No absolute-majority assumption is necessary.

Sources: Roch and Snir, arXiv:1206.3520, §3.1, Definition 5 and Figure 2; the
tie-independent formulation is derived here. -/
theorem recover_of_quartet_plurality {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (S : UnrootedBinaryTree X) (f : Finset X → Finset (Finset X) → ℝ)
    (choose : Finset X → Finset (Finset X))
    (hchoose : ∀ q ∈ quartets, choose q ∈ resolutions q ∧
      ∀ ρ ∈ resolutions q, f q ρ ≤ f q (choose q)) (hS : IsStrictPlurality f S) :
    (∀ q ∈ quartets, Induces S q (choose q)) ∧
      ∀ T : UnrootedBinaryTree X, (∀ q ∈ quartets, Induces T q (choose q)) → T.Iso S := by
  have good : ∀ q ∈ quartets, Induces S q (choose q) := by
    intro q hq
    obtain ⟨ρ, hr, hs⟩ := exists_induces S hq
    by_contra bad
    exact (not_lt_of_ge ((hchoose q hq).2 ρ hr))
      (hS q hq ρ hr _ (hchoose q hq).1 hs bad)
  refine ⟨good, fun T hT => iso_of_induces_iff fun q hq ρ hr => ?_⟩
  have hc := (hchoose q hq).1
  constructor
  · intro h
    rw [induces_unique T hq hr hc h (hT q hq)]
    exact good q hq
  · intro h
    rw [induces_unique S hq hr hc h (good q hq)]
    exact hT q hq

end

end Domains.Biology.Phylogenetics.RandomLGT
