/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Relation

/-!
# Copy-number balance and alternating-walk decomposition of a diploid interval adjacency graph

Aganezov and Raphael's Theorem 1 for the diploid interval adjacency graph (DIAG): a weighted
DIAG whose vertices outside a telomere set `T` are copy-number balanced, and whose vertices of
`T` have copy-number excess, decomposes into segment–adjacency alternating walks — open walks
between vertices of `T` and closed walks — with exactly the excess number of open-walk ends at
each vertex of `T`; when every positive-multiplicity component meets `T`, open walks suffice.

## References

* S. Aganezov and B. J. Raphael, "Reconstruction of clone- and haplotype-specific cancer genome
  karyotypes from bulk tumor samples", *Genome Research* 30 (2020), 1274–1290,
  <https://doi.org/10.1101/gr.256701.119> (open access: PMCID PMC7545144), Methods ("Diploid
  interval adjacency graph"), Theorem 1, and Supplemental Methods ("On minimal path-cycle
  Eulerian decomposition of (D)IAGs").
* A. Kotzig, "Moves without forbidden transitions in a graph", *Matematický časopis* 18 (1968),
  76–80.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.DiploidIntervalAdjacencyDecompositionWanted

inductive Haplotype where
  | A
  | B
  deriving DecidableEq

inductive Extremity where
  | tail
  | head
  deriving DecidableEq

structure DiploidEnd (m : ℕ) where
  seg : Fin m
  hap : Haplotype
  ext : Extremity
  deriving DecidableEq

inductive DiagEdge (m : ℕ) (ρ ν : Type*) where
  | segment (j : Fin m) (H : Haplotype)
  | reference (r : ρ)
  | novel (a : ν)
  deriving DecidableEq

namespace DiagEdge

variable {m : ℕ} {ρ ν : Type*}

def isSegment : DiagEdge m ρ ν → Bool
  | .segment _ _ => true
  | .reference _ => false
  | .novel _ => false

end DiagEdge

structure DiploidIAG (m : ℕ) (ρ ν : Type*) where
  refEdge : ρ → Sym2 (DiploidEnd m)
  refEdge_not_isDiag : ∀ r, ¬ (refEdge r).IsDiag
  refUnique : ∀ v r r', v ∈ refEdge r → v ∈ refEdge r' → r = r'
  novelEdge : ν → Sym2 (DiploidEnd m)

namespace DiploidIAG

variable {m : ℕ} {ρ ν : Type*} (G : DiploidIAG m ρ ν)

def edgeEnds : DiagEdge m ρ ν → Sym2 (DiploidEnd m)
  | .segment j H => s(⟨j, H, Extremity.tail⟩, ⟨j, H, Extremity.head⟩)
  | .reference r => G.refEdge r
  | .novel a => G.novelEdge a

def loopFactor (e : Sym2 (DiploidEnd m)) : ℕ :=
  if e.IsDiag then 2 else 1

def adjMult [Fintype ρ] [Fintype ν] (μ : DiagEdge m ρ ν → ℕ) (v : DiploidEnd m) : ℕ :=
  (∑ r with v ∈ G.refEdge r, μ (.reference r)) +
    ∑ a with v ∈ G.novelEdge a, loopFactor (G.novelEdge a) * μ (.novel a)

def Balanced [Fintype ρ] [Fintype ν] (T : Finset (DiploidEnd m))
    (μ : DiagEdge m ρ ν → ℕ) : Prop :=
  ∀ v ∉ T, μ (.segment v.seg v.hap) = G.adjMult μ v

def excess [Fintype ρ] [Fintype ν] (μ : DiagEdge m ρ ν → ℕ) (v : DiploidEnd m) : ℕ :=
  μ (.segment v.seg v.hap) - G.adjMult μ v

structure DiagStep (μ : DiagEdge m ρ ν → ℕ) where
  copy : Σ e : DiagEdge m ρ ν, Fin (μ e)
  src : DiploidEnd m
  tgt : DiploidEnd m
  deriving DecidableEq

def IsWalk (μ : DiagEdge m ρ ν → ℕ) :
    DiploidEnd m → DiploidEnd m → List (DiagStep μ) → Prop
  | u, w, [] => u = w
  | u, w, d :: ds => d.src = u ∧ s(d.src, d.tgt) = G.edgeEnds d.copy.1 ∧ IsWalk μ d.tgt w ds

def IsAlternating (μ : DiagEdge m ρ ν → ℕ) (ds : List (DiagStep μ)) : Prop :=
  ds.IsChain fun d d' => d.copy.1.isSegment ≠ d'.copy.1.isSegment

def IsOpenTrail (μ : DiagEdge m ρ ν → ℕ) (T : Finset (DiploidEnd m))
    (ds : List (DiagStep μ)) : Prop :=
  (∃ u ∈ T, ∃ w ∈ T, G.IsWalk μ u w ds ∧ IsAlternating μ ds) ∧
    ds.head?.map (·.copy.1.isSegment) = some true ∧
    ds.getLast?.map (·.copy.1.isSegment) = some true

def IsClosedTrail (μ : DiagEdge m ρ ν → ℕ) (ds : List (DiagStep μ)) : Prop :=
  (∃ u, G.IsWalk μ u u ds ∧ IsAlternating μ ds) ∧
    ∃ d₀ ∈ ds.head?, ∃ d₁ ∈ ds.getLast?, d₀.copy.1.isSegment ≠ d₁.copy.1.isSegment

def IsWalkDecomposition (μ : DiagEdge m ρ ν → ℕ) (T : Finset (DiploidEnd m))
    (opens closeds : List (List (DiagStep μ))) : Prop :=
  (∀ ds ∈ opens, G.IsOpenTrail μ T ds) ∧
  (∀ ds ∈ closeds, G.IsClosedTrail μ ds) ∧
  ((opens ++ closeds).flatten.map DiagStep.copy).Nodup ∧
    ∀ c, c ∈ (opens ++ closeds).flatten.map DiagStep.copy

def walkEnds (μ : DiagEdge m ρ ν → ℕ) (opens : List (List (DiagStep μ)))
    (t : DiploidEnd m) : ℕ :=
  (opens.filter (fun ds => ds.head?.map DiagStep.src = some t)).length +
    (opens.filter (fun ds => ds.getLast?.map DiagStep.tgt = some t)).length

def SupportAdj (μ : DiagEdge m ρ ν → ℕ) (u w : DiploidEnd m) : Prop :=
  ∃ e, μ e > 0 ∧ s(u, w) = G.edgeEnds e

def SupportReachable (μ : DiagEdge m ρ ν → ℕ) (v t : DiploidEnd m) : Prop :=
  Relation.ReflTransGen (G.SupportAdj μ) v t

/-- **Copy-number balance and alternating-walk decomposition of a diploid interval adjacency
graph** (Aganezov and Raphael, Theorem 1). Let `(V, E, μ)` be a weighted diploid interval
adjacency graph: `V` the ends `j_H^σ` of the `m` reference segments on the haplotypes
`H ∈ {A, B}`, `E` the segment edges `E_S`, the reference adjacencies `E_R` (at most one per
vertex) and the haplotype-labelled novel adjacencies `E_N` (self-loops allowed), and `μ : E → ℕ`
the multiplicities. Write `l(e) = 2` for a self-loop and `l(e) = 1` otherwise. If every vertex
outside the telomere set `T` is copy-number balanced
(`μ(e_S(v)) = μ(e_R(v)) + ∑_{e ∈ E_N(v)} l(e) μ(e)`, with `μ(e_R(v)) = 0` when `v` has no
reference edge) and every vertex of `T` has copy-number excess (the left side strictly larger),
then the `μ(e)` copies of each edge `e` partition into segment–adjacency alternating walks, each
an open walk between vertices of `T` starting and ending with segment edges or a closed
alternating walk, with exactly the excess of `t` open-walk ends at each `t ∈ T`. If moreover
every connected component of the subgraph of edges with `μ(e) > 0` contains a vertex of `T`, the
partition can be chosen with open walks only.

Source: S. Aganezov and B. J. Raphael, "Reconstruction of clone- and haplotype-specific cancer
genome karyotypes from bulk tumor samples", Genome Research 30 (2020), 1274–1290, Methods
("Diploid interval adjacency graph"), Theorem 1, and Supplemental Methods ("On minimal
path-cycle Eulerian decomposition of (D)IAGs"), https://doi.org/10.1101/gr.256701.119 (open
access: PMCID PMC7545144). -/
public theorem_wanted balanced_exists_alternatingDecomposition
    [Fintype ρ] [Fintype ν] (T : Finset (DiploidEnd m)) (μ : DiagEdge m ρ ν → ℕ)
    (hBal : G.Balanced T μ)
    (hTel : ∀ t ∈ T, G.adjMult μ t < μ (.segment t.seg t.hap)) :
    ∃ opens closeds, G.IsWalkDecomposition μ T opens closeds ∧
      (∀ t ∈ T, walkEnds μ opens t = G.excess μ t) ∧
      ((∀ v, (∃ e, μ e > 0 ∧ v ∈ G.edgeEnds e) →
          ∃ t ∈ T, G.SupportReachable μ v t) →
        ∃ opens' : List (List (DiagStep μ)),
          (∀ ds ∈ opens', G.IsOpenTrail μ T ds) ∧
          (opens'.flatten.map DiagStep.copy).Nodup ∧
          (∀ c, c ∈ opens'.flatten.map DiagStep.copy) ∧
          ∀ t ∈ T, walkEnds μ opens' t = G.excess μ t)

end DiploidIAG

end WantedExt.Biology.CancerGenomics.DiploidIntervalAdjacencyDecompositionWanted
