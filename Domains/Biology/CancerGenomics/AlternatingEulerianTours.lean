/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import MathlibExt.Probability.PoissonWeakConvergence

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Alternating Eulerian tours and copy-number balance

Oesper, Ritz, Aerni, Drebin and Raphael reconstruct a cancer genome from paired-end reads on an
interval-adjacency graph. The reference genome is cut into intervals `I_j = [s_j, t_j]`, and the
graph `G = (V, E_I ∪ E_R ∪ E_A)` has the interval ends as vertices, the interval edge
`e_I(j) = (s_j, t_j)` of every interval, a reference edge `(t_j, s_k)` when `I_k` follows `I_j` on
a reference chromosome, and a variant edge for every adjacency of the cancer genome that the
reference genome lacks. A multiplicity `μ : E → ℕ` gives the multigraph `G_μ` with `μ e` parallel
copies of each edge `e`. A cancer genome is an alternating walk through `G`: blocks (interval
edges) alternate with junctions (reference or variant edges), so away from the telomeric vertices
`T` every pass through a vertex uses one edge of each kind. This forces the copy-number balance
conditions

  `μ(e_I(v)) = μ(e_R(v)) + ∑_{a ∈ E_A(v)} μ(a)` for all `v ∈ V \ T`,                        (1)

where `μ(e_R(v)) = 0` when `v` has no reference edge. If the number `r_j` of concordant read pairs
in interval `j` is Poisson with mean `ρ_j μ_j`, where `μ_j = μ(e_I(j))`, the maximum-likelihood
balanced multiplicities solve

  `min_μ ∑_j (ρ_j μ_j - r_j log(ρ_j μ_j))`                                                 (2)

subject to `μ(e_I(v)) - μ(e_R(v)) - ∑_{a ∈ E_A(v)} μ(a) = 0` for all `v ∈ V \ T`.          (3)

## Main results

* `IntervalAdjacencyGraph.exists_balanced_iff_exists_isAlternatingEulerianTour` (Theorem 1):
  for one chromosome, a balanced `μ` exists if and only if some `G_μ` has an alternating
  Eulerian tour from `s_1` to `t_n`.
* `IntervalAdjacencyGraph.exists_balanced_iff_exists_isTelomericDecomposition` (Theorem 2):
  for several chromosomes and any telomeric set `T`, a `μ` balanced outside `T` exists if and
  only if some `G_μ` is the union of edge-disjoint telomeric trails.
* For a fixed `μ`: an alternating Eulerian tour or a telomeric decomposition of `G_μ` makes `μ`
  balanced (`balanced_of_isAlternatingEulerianTour`, `balanced_of_isTelomericDecomposition`);
  a tour from `s_1` to `t_n` also forces multiplicity one on the telomeric interval edges and
  reaches the whole support of `μ` (`interval_zero_eq_one_of_isAlternatingEulerianTour`,
  `reachable_of_isAlternatingEulerianTour`). When telomeric vertices meet only interval edges,
  `μ` is balanced exactly when `G_μ` is the edge-disjoint union of telomeric trails and closed
  alternating trails avoiding `T` (`balanced_iff_exists_isTrailDecomposition`).
* Balance alone does not give the tours: `not_isAlternatingEulerianTour_doubleInterval`,
  `not_isAlternatingEulerianTour_cycle`, `not_isTelomericDecomposition_cycle`.
* Objective (2) is the negative Poisson log-likelihood up to a constant
  (`neg_log_prod_poissonProbMeasure`, `neg_log_likelihood`, read from `poissonProbMeasure`); it is
  separable and convex (`convexOn_negLogLikelihood`, `strictConvexOn_poissonTerm`), its
  unconstrained minimizer is `μ_j = r_j / ρ_j` (`negLogLikelihood_div_le`,
  `negLogLikelihood_eq_div_iff`), and a balanced `μ` with `ρ_j μ_j = r_j` for every `j` is a
  maximum-likelihood solution of (2)–(3) (`isMaxLikelihood_of_mul_eq`).
* `IsMaxLikelihood`, which minimizes objective (2) over balanced multiplicities of positive
  likelihood, is maximum likelihood: `μ` is such a minimizer exactly when it is balanced, its
  Poisson likelihood `likelihood ρ r μ` is positive, and no balanced multiplicity has a larger
  likelihood (`isMaxLikelihood_iff`).

## Conventions

* Intervals form a type `ι`; the vertices are their ends `IntervalEnd.s j` and `IntervalEnd.t j`.
  Reference edges are indexed by `κ`, the reference edge `r` joining `t_{refPrev r}` to
  `s_{refNext r}`; variant edges are indexed by `α`, each an unordered pair (`Sym2`) of two
  distinct ends. The results do not need a variant edge to differ from a reference adjacency.
* The edges of `G_μ` are the copies `⟨e, k⟩` with `k < μ e`. A walk is a list of steps, each
  traversing a copy between the two ends of its edge; a trail traverses no copy twice, and an
  Eulerian tour traverses every copy. The balance conditions are the predicate `Balanced`, whose
  reference sum has at most one term (`card_reference_at_le_one`).
* One chromosome has `n = m + 1` intervals indexed by `Fin (m + 1)`, interval `j` being
  `I_{j+1}`, and telomeric vertices `T = {s_1, t_n}` (`oneChromosome`,
  `oneChromosomeTelomeres`); it is always connected (`reachable_oneChromosome`), so the
  connectivity hypothesis of Theorem 1 holds. In Theorem 2, `T` is any set of interval ends, which
  covers telomeres lost inside a chromosome. Its tours are telomeric trails: nonempty alternating
  trails between vertices of `T` whose first and last steps traverse interval edges, as every such
  trail does when the vertices of `T` meet only interval edges.
* Theorems 1 and 2 are existential in `μ`, and both of their sides always hold: the reference
  genome (one copy of each interval and reference edge) is a balanced tour for one chromosome, and
  `μ = 0` with no trails witnesses Theorem 2. They do not say that a prescribed balanced `μ`, such
  as one with measured copy numbers on the interval edges, admits the tours.
* In the source, telomeric vertices meet only interval edges. The theorems that need this take it
  as a hypothesis (`∀ e, v ∈ G.edgeEnds e → e.isInterval = true` at the vertices concerned).
* The expected count per copy is `ρ_j = λ_j / τ = N L_j / (L_R τ)` in the source's notation (`N`
  concordant pairs in all, interval length `L_j`, reference length `L_R`, `τ` expected copies of
  an interval in a non-rearranged genome). Objective (2) is defined for real multiplicities, so
  its convexity concerns the real relaxation `x_j > 0`. Lean's `log 0 = 0` gives a term `0` where
  `ρ_j μ_j = 0`; there the Poisson probability of `r_j > 0` reads is zero, and
  `IsMaxLikelihood` compares only multiplicities of positive likelihood. A multiplicity whose
  likelihood is not positive has likelihood zero (`likelihood_eq_zero_of_not_positiveLikelihood`),
  so `IsMaxLikelihood` maximizes the likelihood over all balanced multiplicities
  (`isMaxLikelihood_iff`).

## Reference

L. Oesper, A. Ritz, S. J. Aerni, R. Drebin and B. J. Raphael, *Reconstructing cancer genomes from
paired-end sequencing data*, BMC Bioinformatics 13 (Suppl 6), S10 (2012),
<https://doi.org/10.1186/1471-2105-13-S6-S10> (PMCID PMC3358655). Methods: the
interval-adjacency graph, Eq. (1) and Theorem 1; Eqs. (2) and (3); "Extensions: multiple
chromosomes and telomere loss", Theorem 2.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.AlternatingEulerianTours

open Finset

/-- An end of a reference interval `I_j = [s_j, t_j]`: its start `s j` (`s_j`) or its end `t j`
(`t_j`). These are the vertices of an interval-adjacency graph. -/
inductive IntervalEnd (ι : Type*) where
  /-- The start `s_j` of interval `j`. -/
  | s (j : ι)
  /-- The end `t_j` of interval `j`. -/
  | t (j : ι)
  deriving DecidableEq, Fintype

namespace IntervalEnd

variable {ι : Type*}

/-- The interval that an end belongs to: `s_j` and `t_j` both belong to interval `j`. -/
def interval : IntervalEnd ι → ι
  | s j => j
  | t j => j

@[simp] theorem interval_s (j : ι) : (s j).interval = j := rfl

@[simp] theorem interval_t (j : ι) : (t j).interval = j := rfl

end IntervalEnd

/-- An edge of an interval-adjacency graph, by kind: the interval edge `e_I(j) = (s_j, t_j)` of
interval `j : ι`, the reference edge `r : κ`, or the variant edge `a : α`. -/
inductive Edge (ι κ α : Type*) where
  /-- The interval edge `e_I(j) = (s_j, t_j)`. -/
  | interval (j : ι)
  /-- A reference edge. -/
  | reference (r : κ)
  /-- A variant edge. -/
  | variant (a : α)
  deriving DecidableEq

namespace Edge

variable {ι κ α : Type*}

/-- Whether an edge is an interval edge. Alternating trails alternate between interval edges and
the other edges (reference or variant edges). -/
def isInterval : Edge ι κ α → Bool
  | interval _ => true
  | reference _ => false
  | variant _ => false

/-- Edges of each kind, as a sum type. -/
def equivSum : Edge ι κ α ≃ ι ⊕ κ ⊕ α where
  toFun
    | interval j => .inl j
    | reference r => .inr (.inl r)
    | variant a => .inr (.inr a)
  invFun
    | .inl j => interval j
    | .inr (.inl r) => reference r
    | .inr (.inr a) => variant a
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with j | r | a <;> rfl

instance [Fintype ι] [Fintype κ] [Fintype α] : Fintype (Edge ι κ α) :=
  Fintype.ofEquiv _ equivSum.symm

/-- A sum over all edges splits into the interval, reference and variant edges. -/
theorem sum_eq [Fintype ι] [Fintype κ] [Fintype α] {M : Type*} [AddCommMonoid M]
    (f : Edge ι κ α → M) :
    ∑ e, f e = ∑ j, f (interval j) + ∑ r, f (reference r) + ∑ a, f (variant a) := by
  rw [Fintype.sum_equiv equivSum f (fun x => f (equivSum.symm x)) (fun e => by simp),
    Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  rfl

end Edge

/-- A traversal of one edge copy of the multigraph `G_μ`, from `src` to `tgt`. The edges of `G_μ`
are the pairs `⟨e, k⟩` with `k < μ e`: `μ e` parallel copies of the edge `e`, and none when
`μ e = 0`. -/
structure Step {ι κ α : Type*} (μ : Edge ι κ α → ℕ) where
  /-- The edge copy `⟨e, k⟩`, `k < μ e`, that the step traverses. -/
  copy : Σ e : Edge ι κ α, Fin (μ e)
  /-- The vertex the step leaves. -/
  src : IntervalEnd ι
  /-- The vertex the step enters. -/
  tgt : IntervalEnd ι
  deriving DecidableEq

/-- An interval-adjacency graph `G = (V, E_I ∪ E_R ∪ E_A)` on the ends `V` of the intervals `ι`
(Oesper et al., Methods). Every interval `j` has its interval edge `e_I(j) = (s_j, t_j)`. Each
reference edge `r : κ` joins `t_{refPrev r}` to `s_{refNext r}`: interval `refNext r` follows
interval `refPrev r` on a reference chromosome; an end lies on at most one reference edge, so
`refPrev` and `refNext` are injective. Each variant edge `a : α` joins two distinct interval ends,
`variantEdge a`.

Source: L. Oesper, A. Ritz, S. J. Aerni, R. Drebin, B. J. Raphael, Reconstructing cancer genomes
from paired-end sequencing data, BMC Bioinformatics 13 (Suppl 6), S10 (2012), Methods, the
interval-adjacency graph; <https://doi.org/10.1186/1471-2105-13-S6-S10>. -/
structure IntervalAdjacencyGraph (ι κ α : Type*) where
  /-- The interval whose end `t_j` the reference edge leaves. -/
  refPrev : κ → ι
  /-- The interval whose start `s_k` the reference edge enters. -/
  refNext : κ → ι
  refPrev_injective : Function.Injective refPrev
  refNext_injective : Function.Injective refNext
  /-- The two ends joined by a variant edge. -/
  variantEdge : α → Sym2 (IntervalEnd ι)
  variantEdge_not_isDiag : ∀ a, ¬ (variantEdge a).IsDiag

namespace IntervalAdjacencyGraph

variable {ι κ α : Type*} (G : IntervalAdjacencyGraph ι κ α)

/-- The two ends of an edge: `(s_j, t_j)` for the interval edge of `j`, `(t_{refPrev r},
s_{refNext r})` for the reference edge `r`, and `variantEdge a` for the variant edge `a`. -/
def edgeEnds : Edge ι κ α → Sym2 (IntervalEnd ι)
  | .interval j => s(.s j, .t j)
  | .reference r => s(.t (G.refPrev r), .s (G.refNext r))
  | .variant a => G.variantEdge a

@[simp] theorem edgeEnds_interval (j : ι) : G.edgeEnds (.interval j) = s(.s j, .t j) := rfl

@[simp] theorem edgeEnds_reference (r : κ) :
    G.edgeEnds (.reference r) = s(.t (G.refPrev r), .s (G.refNext r)) := rfl

@[simp] theorem edgeEnds_variant (a : α) : G.edgeEnds (.variant a) = G.variantEdge a := rfl

/-- No edge is a loop. -/
theorem edgeEnds_not_isDiag (e : Edge ι κ α) : ¬ (G.edgeEnds e).IsDiag := by
  cases e with
  | interval j => simp
  | reference r => simp
  | variant a => exact G.variantEdge_not_isDiag a

/-- The interval edge `e_I(v)` is the only interval edge at `v`. -/
theorem mem_edgeEnds_interval {v : IntervalEnd ι} {j : ι} :
    v ∈ G.edgeEnds (.interval j) ↔ v.interval = j := by
  cases v <;> simp [eq_comm]

/-- **Copy-number balance (1).** A multiplicity `μ : E → ℕ` is balanced outside `T` if at every
vertex `v ∉ T` the multiplicity of the interval edge `e_I(v)` equals the multiplicity of the
reference edge at `v` (zero when `v` has none; there is at most one, see
`card_reference_at_le_one`) plus the multiplicities of the variant edges at `v`:
`μ(e_I(v)) = μ(e_R(v)) + ∑_{a ∈ E_A(v)} μ(a)`.

Source: L. Oesper, A. Ritz, S. J. Aerni, R. Drebin, B. J. Raphael, Reconstructing cancer genomes
from paired-end sequencing data, BMC Bioinformatics 13 (Suppl 6), S10 (2012), Eq. (1);
<https://doi.org/10.1186/1471-2105-13-S6-S10>. -/
def Balanced [Fintype κ] [Fintype α] [DecidableEq ι] (T : Set (IntervalEnd ι))
    (μ : Edge ι κ α → ℕ) : Prop :=
  ∀ v ∉ T, μ (.interval v.interval) =
    (∑ r with v ∈ G.edgeEnds (.reference r), μ (.reference r)) +
      ∑ a with v ∈ G.variantEdge a, μ (.variant a)

/-- An end lies on at most one reference edge, so the reference sum in `Balanced` is the
multiplicity `μ(e_R(v))` of the reference edge at `v`, or zero. -/
theorem card_reference_at_le_one [Fintype κ] [DecidableEq ι] (v : IntervalEnd ι) :
    #{r | v ∈ G.edgeEnds (.reference r)} ≤ 1 := by
  rw [Finset.card_le_one]
  intro r hr r' hr'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeEnds_reference, Sym2.mem_iff]
    at hr hr'
  cases v with
  | s j =>
    simp only [reduceCtorEq, IntervalEnd.s.injEq, false_or] at hr hr'
    exact G.refNext_injective (hr.symm.trans hr')
  | t j =>
    simp only [IntervalEnd.t.injEq, reduceCtorEq, or_false] at hr hr'
    exact G.refPrev_injective (hr.symm.trans hr')

/-! ### Walks, alternating trails and tours in `G_μ` -/

section Walks

variable {μ : Edge ι κ α → ℕ}

/-- `G.IsWalk u w ds`: the steps `ds` form a walk in `G_μ` from `u` to `w`. Each step traverses
its edge copy between the two ends of its edge, the first step leaves `u`, each later step leaves
the vertex the previous one entered, and the last enters `w`; the empty walk joins `u` to itself. -/
def IsWalk : IntervalEnd ι → IntervalEnd ι → List (Step μ) → Prop
  | u, w, [] => u = w
  | u, w, d :: ds => d.src = u ∧ s(d.src, d.tgt) = G.edgeEnds d.copy.1 ∧ IsWalk d.tgt w ds

/-- A walk alternates if consecutive steps traverse one interval edge and one reference or
variant edge, in either order. -/
def IsAlternating (ds : List (Step μ)) : Prop :=
  ds.IsChain fun d d' => d.copy.1.isInterval ≠ d'.copy.1.isInterval

/-- An alternating trail in `G_μ` from `u` to `w`: an alternating walk that traverses no edge
copy twice. -/
def IsAlternatingTrail (u w : IntervalEnd ι) (ds : List (Step μ)) : Prop :=
  G.IsWalk u w ds ∧ IsAlternating ds ∧ (ds.map Step.copy).Nodup

/-- An alternating Eulerian tour of `G_μ` from `u` to `w`: an alternating trail from `u` to `w`
that traverses every edge copy of `G_μ`, hence each exactly once. -/
def IsAlternatingEulerianTour (u w : IntervalEnd ι) (ds : List (Step μ)) : Prop :=
  G.IsAlternatingTrail u w ds ∧ ∀ c, c ∈ ds.map Step.copy

/-- A telomeric trail: a nonempty alternating trail between two vertices of `T` whose first and
last steps traverse interval edges. -/
def IsTelomericTrail (T : Set (IntervalEnd ι)) (ds : List (Step μ)) : Prop :=
  (∃ u ∈ T, ∃ w ∈ T, G.IsAlternatingTrail u w ds) ∧
    ds.head?.map (·.copy.1.isInterval) = some true ∧
      ds.getLast?.map (·.copy.1.isInterval) = some true

/-- A decomposition of `G_μ` into telomeric trails: the trails `dss` are telomeric for `T`, no edge
copy is traversed twice by them together (they are edge-disjoint), and together they traverse
every edge copy (their union is the edge multiset of `G_μ`). -/
def IsTelomericDecomposition (T : Set (IntervalEnd ι)) (dss : List (List (Step μ))) : Prop :=
  (∀ ds ∈ dss, G.IsTelomericTrail T ds) ∧ (dss.flatten.map Step.copy).Nodup ∧
    ∀ c, c ∈ dss.flatten.map Step.copy

instance instDecidableIsWalk [DecidableEq ι] :
    ∀ (u w : IntervalEnd ι) (ds : List (Step μ)), Decidable (G.IsWalk u w ds)
  | u, w, [] => inferInstanceAs (Decidable (u = w))
  | u, w, d :: ds =>
    have := instDecidableIsWalk d.tgt w ds
    inferInstanceAs
      (Decidable (d.src = u ∧ s(d.src, d.tgt) = G.edgeEnds d.copy.1 ∧ G.IsWalk d.tgt w ds))

instance (ds : List (Step μ)) : Decidable (IsAlternating ds) :=
  inferInstanceAs (Decidable (List.IsChain _ ds))

instance [DecidableEq ι] [DecidableEq κ] [DecidableEq α] (u w : IntervalEnd ι)
    (ds : List (Step μ)) : Decidable (G.IsAlternatingTrail u w ds) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [Fintype ι] [Fintype κ] [Fintype α]
    (u w : IntervalEnd ι) (ds : List (Step μ)) : Decidable (G.IsAlternatingEulerianTour u w ds) :=
  inferInstanceAs (Decidable (_ ∧ ∀ c, c ∈ ds.map Step.copy))

theorem isWalk_append {u x w : IntervalEnd ι} {l₁ l₂ : List (Step μ)}
    (h₁ : G.IsWalk u x l₁) (h₂ : G.IsWalk x w l₂) : G.IsWalk u w (l₁ ++ l₂) := by
  induction l₁ generalizing u with
  | nil => cases h₁; exact h₂
  | cons d l ih => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩

/-- Every step of a walk traverses a copy of an edge between that edge's two ends. -/
theorem step_ends_of_isWalk {u w : IntervalEnd ι} {ds : List (Step μ)} (h : G.IsWalk u w ds) :
    ∀ d ∈ ds, s(d.src, d.tgt) = G.edgeEnds d.copy.1 := by
  induction ds generalizing u with
  | nil => simp
  | cons d l ih =>
    intro d' hd'
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact h.2.1
    · exact ih h.2.2 d' hd'

end Walks

/-! ### Necessity of copy-number balance -/

section Necessity

variable {μ : Edge ι κ α → ℕ} [DecidableEq ι]

/-- `+1` on interval edges, `-1` on the other edges. -/
private def sgn (e : Edge ι κ α) : ℤ := if e.isInterval then 1 else -1

/-- How many of the two ends of a step are `v`. -/
private def inc (v : IntervalEnd ι) (d : Step μ) : ℤ :=
  (if d.src = v then 1 else 0) + (if d.tgt = v then 1 else 0)

/-- The signed incidence count of an alternating walk at `v` only sees its two end vertices. -/
private theorem sum_sgn_inc_walk (v : IntervalEnd ι) :
    ∀ (u w : IntervalEnd ι) (ds : List (Step μ)), G.IsWalk u w ds → IsAlternating ds →
      (ds.map fun d => sgn d.copy.1 * inc v d).sum =
        (ds.head?.elim 0 fun d => sgn d.copy.1) * (if u = v then 1 else 0) +
          (ds.getLast?.elim 0 fun d => sgn d.copy.1) * (if w = v then 1 else 0)
  | u, w, [], _, _ => by simp
  | u, w, [d], h, _ => by
    obtain ⟨rfl, -, rfl⟩ := h
    simp only [inc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.head?_cons,
      List.getLast?_singleton, Option.elim]
    ring
  | u, w, d :: d' :: ds, h, ha => by
    obtain ⟨rfl, -, h'⟩ := h
    rw [IsAlternating, List.isChain_cons_cons] at ha
    have ih := sum_sgn_inc_walk v d.tgt w (d' :: ds) h' ha.2
    have hd' : d'.src = d.tgt := h'.1
    have hs : sgn d'.copy.1 = -sgn d.copy.1 := by
      have h1 := ha.1
      unfold sgn
      revert h1
      cases d.copy.1.isInterval <;> cases d'.copy.1.isInterval <;> simp
    rw [List.map_cons, List.sum_cons, ih, List.getLast?_cons_cons, List.head?_cons,
      List.head?_cons, Option.elim, Option.elim, hs, inc]
    ring

/-- Away from its two end vertices, an alternating walk has signed incidence count zero. -/
private theorem sum_sgn_inc_walk_eq_zero {v u w : IntervalEnd ι} {ds : List (Step μ)}
    (h : G.IsWalk u w ds) (ha : IsAlternating ds) (hu : u ≠ v) (hw : w ≠ v) :
    (ds.map fun d => sgn d.copy.1 * inc v d).sum = 0 := by
  rw [G.sum_sgn_inc_walk v u w ds h ha]
  simp [hu, hw]

/-- A step between the two ends of its edge meets `v` once if `v` is an end of the edge, and
otherwise not at all (edges are not loops). -/
private theorem inc_eq {d : Step μ} (hd : s(d.src, d.tgt) = G.edgeEnds d.copy.1)
    (v : IntervalEnd ι) : inc v d = if v ∈ G.edgeEnds d.copy.1 then 1 else 0 := by
  have hne : d.src ≠ d.tgt := by
    intro h
    exact G.edgeEnds_not_isDiag d.copy.1 (hd ▸ (Sym2.mk_isDiag_iff.2 h))
  have hmem : v ∈ G.edgeEnds d.copy.1 ↔ d.src = v ∨ d.tgt = v := by
    rw [← hd, Sym2.mem_iff, eq_comm, @eq_comm _ v d.tgt]
  simp only [inc, hmem]
  by_cases h1 : d.src = v <;> by_cases h2 : d.tgt = v
  · exact absurd (h1.trans h2.symm) hne
  all_goals simp [h1, h2]

omit [DecidableEq ι] in
/-- Summing over a list of steps that traverses every edge copy of `G_μ` exactly once is summing
over the edge copies. -/
private theorem sum_map_copy [Fintype ι] [Fintype κ] [Fintype α] {L : List (Step μ)}
    (hnodup : (L.map Step.copy).Nodup)
    (hcover : ∀ c, c ∈ L.map Step.copy) (g : Edge ι κ α → ℤ) :
    (L.map fun d => g d.copy.1).sum = ∑ e, (μ e : ℤ) * g e := by
  classical
  have h := List.sum_toFinset (fun c : Σ e : Edge ι κ α, Fin (μ e) => g c.1) hnodup
  rw [show (L.map Step.copy).toFinset = Finset.univ from
    Finset.eq_univ_iff_forall.2 fun c => List.mem_toFinset.2 (hcover c), List.map_map] at h
  rw [show (fun d : Step μ => g d.copy.1) = (fun c : Σ e : Edge ι κ α, Fin (μ e) => g c.1) ∘
    Step.copy from rfl, ← h, Fintype.sum_sigma]
  simp

/-- The balance defect at `v`, as a signed sum over all edges at `v`. -/
private theorem sum_sgn_mem [Fintype ι] [Fintype κ] [Fintype α] (v : IntervalEnd ι) :
    ∑ e, (μ e : ℤ) * (sgn e * if v ∈ G.edgeEnds e then 1 else 0) =
      (μ (.interval v.interval) : ℤ) -
        (∑ r with v ∈ G.edgeEnds (.reference r), μ (.reference r) : ℕ) -
          (∑ a with v ∈ G.variantEdge a, μ (.variant a) : ℕ) := by
  have hI : ∑ j, (μ (.interval j) : ℤ) *
      (sgn (.interval j : Edge ι κ α) * if v ∈ G.edgeEnds (.interval j) then 1 else 0) =
        μ (.interval v.interval) := by
    simp only [sgn, Edge.isInterval, ite_true, G.mem_edgeEnds_interval, mul_ite, mul_one,
      mul_zero]
    simp
  have hR : ∑ r, (μ (.reference r) : ℤ) *
      (sgn (.reference r : Edge ι κ α) * if v ∈ G.edgeEnds (.reference r) then 1 else 0) =
        -(∑ r with v ∈ G.edgeEnds (.reference r), μ (.reference r) : ℕ) := by
    rw [Nat.cast_sum, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [sgn, Edge.isInterval, Bool.false_eq_true, ite_false]
    split_ifs <;> simp
  have hA : ∑ a, (μ (.variant a) : ℤ) *
      (sgn (.variant a : Edge ι κ α) * if v ∈ G.edgeEnds (.variant a) then 1 else 0) =
        -(∑ a with v ∈ G.variantEdge a, μ (.variant a) : ℕ) := by
    rw [Nat.cast_sum, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : v ∈ G.variantEdge a <;> simp [sgn, Edge.isInterval, h]
  rw [Edge.sum_eq, hI, hR, hA]
  ring

/-- **Copy-number balance as linear equations.** Balance (1) outside `T` is the constraint Eq. (3):
`μ(e_I(v)) - μ(e_R(v)) - ∑_{a ∈ E_A(v)} μ(a) = 0` at every `v ∉ T`, as an integer equation. -/
theorem balanced_iff_sub_eq_zero [Fintype κ] [Fintype α]
    {T : Set (IntervalEnd ι)} : G.Balanced T μ ↔ ∀ v ∉ T,
      (μ (.interval v.interval) : ℤ) -
        (∑ r with v ∈ G.edgeEnds (.reference r), μ (.reference r) : ℕ) -
          (∑ a with v ∈ G.variantEdge a, μ (.variant a) : ℕ) = 0 := by
  refine forall₂_congr fun v _ => ?_
  rw [sub_sub, sub_eq_zero]
  norm_cast

/-- Lists of steps that together traverse every edge copy of `G_μ` exactly once, each with zero
signed incidence count at every vertex outside `T`, make `μ` balanced outside `T`. -/
private theorem balanced_of_sums [Finite ι] [Fintype κ] [Fintype α] {T : Set (IntervalEnd ι)}
    (dss : List (List (Step μ)))
    (hends : ∀ ds ∈ dss, ∀ d ∈ ds, s(d.src, d.tgt) = G.edgeEnds d.copy.1)
    (hzero : ∀ ds ∈ dss, ∀ v ∉ T, (ds.map fun d => sgn d.copy.1 * inc v d).sum = 0)
    (hnodup : (dss.flatten.map Step.copy).Nodup) (hcover : ∀ c, c ∈ dss.flatten.map Step.copy) :
    G.Balanced T μ := by
  have := Fintype.ofFinite ι
  rw [balanced_iff_sub_eq_zero]
  intro v hv
  rw [← G.sum_sgn_mem v]
  rw [← sum_map_copy hnodup hcover (fun e => sgn e * if v ∈ G.edgeEnds e then 1 else 0)]
  have hrw : (dss.flatten.map fun d => sgn d.copy.1 * if v ∈ G.edgeEnds d.copy.1 then 1 else 0) =
      dss.flatten.map fun d => sgn d.copy.1 * inc v d :=
    List.map_congr_left fun d hd => by
      obtain ⟨ds, hds, hd⟩ := List.mem_flatten.1 hd
      rw [G.inc_eq (hends ds hds d hd)]
  rw [hrw, List.map_flatten, List.sum_flatten, List.map_map]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨ds, hds, rfl⟩ := List.mem_map.1 hx
  exact hzero ds hds v hv

/-- **Necessity of balance.** If alternating walks, each from a vertex of `T` to a vertex of `T`,
together traverse every edge copy of `G_μ` exactly once, then `μ` is balanced outside `T`: each
pass through a vertex `v ∉ T` uses one interval edge and one reference or variant edge at `v`. -/
theorem balanced_of_walks [Finite ι] [Fintype κ] [Fintype α] {T : Set (IntervalEnd ι)}
    (dss : List (List (Step μ)))
    (hwalk : ∀ ds ∈ dss, ∃ u ∈ T, ∃ w ∈ T, G.IsWalk u w ds ∧ IsAlternating ds)
    (hnodup : (dss.flatten.map Step.copy).Nodup) (hcover : ∀ c, c ∈ dss.flatten.map Step.copy) :
    G.Balanced T μ :=
  G.balanced_of_sums dss
    (fun ds hds => by
      obtain ⟨u, -, w, -, h, -⟩ := hwalk ds hds
      exact G.step_ends_of_isWalk h)
    (fun ds hds v hv => by
      obtain ⟨u, hu, w, hw, h, ha⟩ := hwalk ds hds
      exact G.sum_sgn_inc_walk_eq_zero h ha (fun h => hv (h ▸ hu)) (fun h => hv (h ▸ hw)))
    hnodup hcover

/-- **Necessity, one tour.** If `G_μ` has an alternating Eulerian tour between two vertices of `T`,
then `μ` is balanced outside `T`. -/
theorem balanced_of_isAlternatingEulerianTour [Finite ι] [Fintype κ] [Fintype α]
    {T : Set (IntervalEnd ι)} {u w : IntervalEnd ι}
    {ds : List (Step μ)} (hu : u ∈ T) (hw : w ∈ T) (h : G.IsAlternatingEulerianTour u w ds) :
    G.Balanced T μ :=
  G.balanced_of_walks [ds] (by simpa using ⟨u, hu, w, hw, h.1.1, h.1.2.1⟩)
    (by simpa using h.1.2.2) (by simpa using h.2)

/-- **Necessity, several tours.** If `G_μ` decomposes into telomeric trails for `T`, then `μ` is
balanced outside `T`. -/
theorem balanced_of_isTelomericDecomposition [Finite ι] [Fintype κ] [Fintype α]
    {T : Set (IntervalEnd ι)} {dss : List (List (Step μ))}
    (h : G.IsTelomericDecomposition T dss) : G.Balanced T μ :=
  G.balanced_of_walks dss (fun ds hds => by
    obtain ⟨⟨u, hu, w, hw, hwalk, ha, -⟩, -⟩ := h.1 ds hds
    exact ⟨u, hu, w, hw, hwalk, ha⟩) h.2.1 h.2.2

end Necessity

/-! ### Balance as a decomposition into telomeric and closed alternating trails -/

section Decomposition

variable {μ : Edge ι κ α → ℕ}

/-- A closed alternating trail of `G_μ` through no vertex of `T`: a nonempty alternating trail
from a vertex back to itself whose last and first steps also alternate (one interval edge and one
reference or variant edge), and none of whose steps meets `T`. Such a trail spells a circular
chromosome. -/
def IsClosedAlternatingTrail (T : Set (IntervalEnd ι)) (ds : List (Step μ)) : Prop :=
  (∃ u, G.IsAlternatingTrail u u ds) ∧ (∀ d ∈ ds, d.src ∉ T ∧ d.tgt ∉ T) ∧
    ∃ d₀ ∈ ds.head?, ∃ d₁ ∈ ds.getLast?, d₀.copy.1.isInterval ≠ d₁.copy.1.isInterval

/-- A decomposition of `G_μ` into trails that are each telomeric for `T` or closed alternating
through no vertex of `T`, edge-disjoint, with union the edge multiset of `G_μ`. -/
def IsTrailDecomposition (T : Set (IntervalEnd ι)) (dss : List (List (Step μ))) : Prop :=
  (∀ ds ∈ dss, G.IsTelomericTrail T ds ∨ G.IsClosedAlternatingTrail T ds) ∧
    (dss.flatten.map Step.copy).Nodup ∧ ∀ c, c ∈ dss.flatten.map Step.copy

/-- The steps of a telomeric or closed alternating trail traverse copies between their ends. -/
private theorem step_ends_of_good {T : Set (IntervalEnd ι)} {ds : List (Step μ)}
    (h : G.IsTelomericTrail T ds ∨ G.IsClosedAlternatingTrail T ds) :
    ∀ d ∈ ds, s(d.src, d.tgt) = G.edgeEnds d.copy.1 := by
  rcases h with ⟨⟨u, -, w, -, hwalk, -⟩, -⟩ | ⟨⟨u, hwalk, -⟩, -⟩ <;>
    exact G.step_ends_of_isWalk hwalk

/-- The last step of a nonempty walk enters the walk's end. -/
private theorem tgt_eq_of_isWalk {u w : IntervalEnd ι} {ds : List (Step μ)} {dl : Step μ}
    (h : G.IsWalk u w ds) (hdl : ds.getLast? = some dl) : dl.tgt = w := by
  induction ds generalizing u with
  | nil => simp at hdl
  | cons d l ih =>
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hdl
      subst hdl
      exact h.2.2
    | cons d' l' =>
      rw [List.getLast?_cons_cons] at hdl
      exact ih h.2.2 hdl

variable [DecidableEq ι]

/-- A closed alternating trail has zero signed incidence count at every vertex. -/
private theorem sum_sgn_inc_closed {T : Set (IntervalEnd ι)} {ds : List (Step μ)}
    (h : G.IsClosedAlternatingTrail T ds) (v : IntervalEnd ι) :
    (ds.map fun d => sgn d.copy.1 * inc v d).sum = 0 := by
  obtain ⟨⟨u, hw, ha, -⟩, -, d₀, hd₀, d₁, hd₁, hne⟩ := h
  rw [G.sum_sgn_inc_walk v u u ds hw ha, Option.mem_def.1 hd₀, Option.mem_def.1 hd₁]
  have hs : sgn d₀.copy.1 = -sgn d₁.copy.1 := by
    unfold sgn
    revert hne
    cases d₀.copy.1.isInterval <;> cases d₁.copy.1.isInterval <;> simp
  simp only [Option.elim, hs]
  ring

/-- Telomeric and closed alternating trails have zero signed incidence count outside `T`. -/
private theorem sum_sgn_inc_eq_zero_of_good {T : Set (IntervalEnd ι)} {ds : List (Step μ)}
    (h : G.IsTelomericTrail T ds ∨ G.IsClosedAlternatingTrail T ds) {v : IntervalEnd ι}
    (hv : v ∉ T) : (ds.map fun d => sgn d.copy.1 * inc v d).sum = 0 := by
  rcases h with ⟨⟨u, hu, w, hw, hwalk, ha, -⟩, -⟩ | h
  · exact G.sum_sgn_inc_walk_eq_zero hwalk ha (fun h => hv (h ▸ hu)) (fun h => hv (h ▸ hw))
  · exact G.sum_sgn_inc_closed h v

/-- **Necessity, telomeric and closed trails.** A decomposition of `G_μ` into telomeric trails and
closed alternating trails through no vertex of `T` makes `μ` balanced outside `T`. -/
theorem balanced_of_isTrailDecomposition [Finite ι] [Fintype κ] [Fintype α]
    {T : Set (IntervalEnd ι)} {dss : List (List (Step μ))} (h : G.IsTrailDecomposition T dss) :
    G.Balanced T μ :=
  G.balanced_of_sums dss (fun ds hds => G.step_ends_of_good (h.1 ds hds))
    (fun ds hds _ hv => G.sum_sgn_inc_eq_zero_of_good (h.1 ds hds) hv) h.2.1 h.2.2

/-- The signed incidence count at `v` of a set `S` of edge copies. -/
private def setDefect (S : Finset (Σ e : Edge ι κ α, Fin (μ e))) (v : IntervalEnd ι) : ℤ :=
  ∑ c ∈ S, sgn c.1 * if v ∈ G.edgeEnds c.1 then 1 else 0

/-- For a balanced `μ` the set of all edge copies has zero signed incidence count outside `T`. -/
private theorem setDefect_univ [Fintype ι] [Fintype κ] [Fintype α] {T : Set (IntervalEnd ι)}
    (hbal : G.Balanced T μ) {v : IntervalEnd ι} (hv : v ∉ T) :
    G.setDefect (μ := μ) Finset.univ v = 0 := by
  have h : G.setDefect (μ := μ) Finset.univ v =
      ∑ e, (μ e : ℤ) * (sgn e * if v ∈ G.edgeEnds e then 1 else 0) := by
    rw [setDefect, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp
  rw [h, G.sum_sgn_mem v]
  exact (G.balanced_iff_sub_eq_zero.1 hbal) v hv

/-- Removing the copies of a trail from a set of copies removes its signed incidence count. -/
private theorem setDefect_sdiff [DecidableEq κ] [DecidableEq α]
    {S : Finset (Σ e : Edge ι κ α, Fin (μ e))} {ds : List (Step μ)}
    (hends : ∀ d ∈ ds, s(d.src, d.tgt) = G.edgeEnds d.copy.1)
    (hnodup : (ds.map Step.copy).Nodup) (hsub : ∀ c ∈ ds.map Step.copy, c ∈ S)
    (v : IntervalEnd ι) :
    G.setDefect S v = G.setDefect (S \ (ds.map Step.copy).toFinset) v +
      (ds.map fun d => sgn d.copy.1 * inc v d).sum := by
  rw [setDefect, setDefect, ← Finset.sum_sdiff (s₁ := (ds.map Step.copy).toFinset)
    (fun c hc => hsub c (List.mem_toFinset.1 hc)), List.sum_toFinset _ hnodup, List.map_map]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun d hd => by
    simp only [Function.comp_apply]
    rw [G.inc_eq (hends d hd)])

/-- **Extending a trail.** Inside a set `S` of edge copies with zero signed incidence count at the
end `w ∉ T` of an alternating trail that uses copies of `S`, the trail can be extended at `w` by
an unused copy of `S` of the other color, unless the trail is closed at `w` and alternates
there. -/
private theorem exists_extend {T : Set (IntervalEnd ι)}
    {S : Finset (Σ e : Edge ι κ α, Fin (μ e))} (hS : ∀ v ∉ T, G.setDefect S v = 0)
    {u w : IntervalEnd ι} {ds : List (Step μ)} (htrail : G.IsAlternatingTrail u w ds)
    (hsub : ∀ c ∈ ds.map Step.copy, c ∈ S) (hw : w ∉ T) {dl : Step μ}
    (hdl : ds.getLast? = some dl)
    (hshape : u ≠ w ∨ ∃ d₀ ∈ ds.head?, d₀.copy.1.isInterval = dl.copy.1.isInterval) :
    ∃ d : Step μ, d.src = w ∧ s(d.src, d.tgt) = G.edgeEnds d.copy.1 ∧ d.copy ∈ S ∧
      d.copy ∉ ds.map Step.copy ∧ dl.copy.1.isInterval ≠ d.copy.1.isInterval := by
  classical
  obtain ⟨hwalk, ha, hnodup⟩ := htrail
  have hends := G.step_ends_of_isWalk hwalk
  have hsplit := G.setDefect_sdiff hends hnodup hsub w
  rw [hS w hw, G.sum_sgn_inc_walk w u w ds hwalk ha, hdl] at hsplit
  simp only [Option.elim_some, ite_true, mul_one] at hsplit
  set S' := S \ (ds.map Step.copy).toFinset with hS'
  set X := (ds.head?.elim 0 fun d => sgn d.copy.1) * (if u = w then (1 : ℤ) else 0) with hX
  have hsq : sgn dl.copy.1 * sgn dl.copy.1 = 1 := by unfold sgn; split_ifs <;> norm_num
  -- the trail's own count at `w`, times the sign of its last step, is positive
  have hpos : 0 < (X + sgn dl.copy.1) * sgn dl.copy.1 := by
    rcases hshape with huw | ⟨d₀, hd₀, hcol⟩
    · simp [hX, huw, hsq]
    · rw [hX, Option.mem_def.1 hd₀]
      have hsg : sgn d₀.copy.1 = sgn dl.copy.1 := by unfold sgn; rw [hcol]
      simp only [Option.elim, hsg]
      split_ifs <;> nlinarith
  have hD : G.setDefect S' w = -(X + sgn dl.copy.1) := by linarith
  by_contra hno
  push Not at hno
  have hnonneg : 0 ≤ G.setDefect S' w * sgn dl.copy.1 := by
    rw [setDefect, Finset.sum_mul]
    refine Finset.sum_nonneg fun c hc => ?_
    by_cases hmem : w ∈ G.edgeEnds c.1
    · have hcol : dl.copy.1.isInterval = c.1.isInterval := by
        by_contra hcol
        have hcS : c ∈ S := (Finset.mem_sdiff.1 hc).1
        have hcn : c ∉ ds.map Step.copy := fun h' =>
          (Finset.mem_sdiff.1 hc).2 (List.mem_toFinset.2 h')
        exact hcol (hno ⟨c, w, Sym2.Mem.other hmem⟩ rfl (Sym2.other_spec hmem) hcS hcn)
      have hsg : sgn c.1 = sgn dl.copy.1 := by unfold sgn; rw [hcol]
      simp [hmem, hsg, hsq]
    · simp [hmem]
  rw [hD] at hnonneg
  nlinarith

/-- Among lists with a property whose lengths are bounded, every list with the property extends to
one with the property that cannot be extended by one more element. -/
private theorem exists_maximal {β : Type*} (P : List β → Prop) (N : ℕ)
    (hN : ∀ l, P l → l.length ≤ N) : ∀ (k : ℕ) (l₀ : List β), N - l₀.length = k → P l₀ →
      ∃ l, P l ∧ l₀ <+: l ∧ ∀ b, ¬ P (l ++ [b]) := by
  intro k
  induction k with
  | zero =>
    intro l₀ hk h₀
    refine ⟨l₀, h₀, List.prefix_refl _, fun b hb => ?_⟩
    have := hN _ hb
    simp only [List.length_append, List.length_singleton] at this
    omega
  | succ k ih =>
    intro l₀ hk h₀
    by_cases hext : ∃ b, P (l₀ ++ [b])
    · obtain ⟨b, hb⟩ := hext
      have := hN _ hb
      simp only [List.length_append, List.length_singleton] at this
      have hk' : N - (l₀ ++ [b]).length = k := by
        simp only [List.length_append, List.length_singleton]
        omega
      obtain ⟨l, hl, hpre, hmax⟩ := ih (l₀ ++ [b]) hk' hb
      exact ⟨l, hl, (List.prefix_append _ _).trans hpre, hmax⟩
    · exact ⟨l₀, h₀, List.prefix_refl _, fun b hb => hext ⟨b, hb⟩⟩

omit [DecidableEq ι] in
/-- A trail of copies of `S`, starting with the step `d₀`, that cannot be extended inside `S`. -/
private theorem exists_maximal_trail
    (S : Finset (Σ e : Edge ι κ α, Fin (μ e))) (d₀ : Step μ)
    (hd₀ : s(d₀.src, d₀.tgt) = G.edgeEnds d₀.copy.1) (hS₀ : d₀.copy ∈ S) :
    ∃ (l : List (Step μ)) (w : IntervalEnd ι), G.IsAlternatingTrail d₀.src w (d₀ :: l) ∧
      (∀ c ∈ (d₀ :: l).map Step.copy, c ∈ S) ∧
      ∀ d : Step μ, d.src = w → s(d.src, d.tgt) = G.edgeEnds d.copy.1 → d.copy ∈ S →
        d.copy ∉ (d₀ :: l).map Step.copy →
          ∀ dl ∈ (d₀ :: l).getLast?, dl.copy.1.isInterval = d.copy.1.isInterval := by
  classical
  let P : List (Step μ) → Prop := fun l => ∃ w, G.IsAlternatingTrail d₀.src w l ∧
    ∀ c ∈ l.map Step.copy, c ∈ S
  have hN : ∀ l, P l → l.length ≤ S.card := by
    rintro l ⟨w, ⟨-, -, hnodup⟩, hsub⟩
    rw [← List.length_map (f := Step.copy), ← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card fun c hc => hsub c (List.mem_toFinset.1 hc)
  have h₀ : P [d₀] := ⟨d₀.tgt, ⟨⟨rfl, hd₀, rfl⟩, List.isChain_singleton _, by simp⟩,
    by simpa using hS₀⟩
  obtain ⟨l, ⟨w, htrail, hsub⟩, hpre, hmax⟩ := exists_maximal P S.card hN _ [d₀] rfl h₀
  obtain ⟨t, rfl⟩ := hpre
  simp only [List.singleton_append] at htrail hsub hmax
  refine ⟨t, w, htrail, hsub, fun d hdw hd hdS hdn dl hdl => ?_⟩
  by_contra hcol
  apply hmax d
  refine ⟨d.tgt, ⟨G.isWalk_append htrail.1 ⟨hdw, hd, rfl⟩, ?_, ?_⟩, ?_⟩
  · rw [IsAlternating, List.isChain_append]
    refine ⟨htrail.2.1, List.isChain_singleton _, fun x hx y hy => ?_⟩
    rw [Option.mem_def.1 hdl] at hx
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx hy
    exact hcol
  · rw [List.map_append, List.nodup_append]
    exact ⟨htrail.2.2, by simp, fun a ha b hb => by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      exact fun hab => hdn (hab ▸ ha)⟩
  · intro c hc
    rw [List.map_append, List.mem_append] at hc
    rcases hc with hc | hc
    · exact hsub c hc
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
      exact hc ▸ hdS

/-- **Peeling one trail.** If the vertices of `T` meet only interval edges, a nonempty set `S` of
edge copies with zero signed incidence count outside `T` contains the copies of a telomeric trail
or of a closed alternating trail through no vertex of `T`. -/
private theorem exists_good_trail {T : Set (IntervalEnd ι)}
    (hT : ∀ v ∈ T, ∀ e, v ∈ G.edgeEnds e → e.isInterval = true)
    {S : Finset (Σ e : Edge ι κ α, Fin (μ e))} (hS : ∀ v ∉ T, G.setDefect S v = 0)
    (hne : S.Nonempty) :
    ∃ ds : List (Step μ), ds ≠ [] ∧
      (G.IsTelomericTrail T ds ∨ G.IsClosedAlternatingTrail T ds) ∧
      (ds.map Step.copy).Nodup ∧ ∀ c ∈ ds.map Step.copy, c ∈ S := by
  classical
  by_cases hstart : ∃ c ∈ S, ∃ t ∈ T, t ∈ G.edgeEnds c.1
  · obtain ⟨c, hcS, t, htT, htc⟩ := hstart
    let d₀ : Step μ := ⟨c, t, Sym2.Mem.other htc⟩
    obtain ⟨l, w, htrail, hsub, hmax⟩ :=
      G.exists_maximal_trail S d₀ (Sym2.other_spec htc) hcS
    obtain ⟨dl, hdl⟩ : ∃ dl, (d₀ :: l).getLast? = some dl :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil d₀ l)⟩
    have hwT : w ∈ T := by
      by_contra hwT
      obtain ⟨d, hdw, hd, hdS, hdn, hcol⟩ := G.exists_extend hS htrail hsub hwT hdl
        (Or.inl fun h => hwT (h ▸ htT))
      exact hcol (hmax d hdw hd hdS hdn dl hdl)
    have hlast : dl.copy.1.isInterval = true := by
      have hdlw := G.tgt_eq_of_isWalk htrail.1 hdl
      refine hT w hwT _ ?_
      rw [← G.step_ends_of_isWalk htrail.1 dl (List.mem_of_getLast? hdl), hdlw]
      exact Sym2.mem_mk_right _ _
    refine ⟨d₀ :: l, List.cons_ne_nil _ _, Or.inl ⟨⟨t, htT, w, hwT, htrail⟩, ?_, ?_⟩,
      htrail.2.2, hsub⟩
    · simp [d₀, hT t htT c.1 htc]
    · rw [hdl]
      simp [hlast]
  · push Not at hstart
    obtain ⟨c, hcS⟩ := hne
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (G.edgeEnds c.1)
    let d₀ : Step μ := ⟨c, x, y⟩
    obtain ⟨l, w, htrail, hsub, hmax⟩ := G.exists_maximal_trail S d₀ hxy hcS
    obtain ⟨dl, hdl⟩ : ∃ dl, (d₀ :: l).getLast? = some dl :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil d₀ l)⟩
    have hoff : ∀ d ∈ d₀ :: l, d.src ∉ T ∧ d.tgt ∉ T := by
      intro d hd
      have hdS := hsub d.copy (List.mem_map_of_mem hd)
      have hends := G.step_ends_of_isWalk htrail.1 d hd
      exact ⟨fun h => hstart d.copy hdS d.src h (hends ▸ Sym2.mem_mk_left _ _),
        fun h => hstart d.copy hdS d.tgt h (hends ▸ Sym2.mem_mk_right _ _)⟩
    have hwT : w ∉ T := G.tgt_eq_of_isWalk htrail.1 hdl ▸ (hoff dl (List.mem_of_getLast? hdl)).2
    have hclosed : x = w ∧ c.1.isInterval ≠ dl.copy.1.isInterval := by
      by_contra hshape
      have hshape' : x ≠ w ∨ ∃ d ∈ (d₀ :: l).head?, d.copy.1.isInterval = dl.copy.1.isInterval := by
        by_cases hxw : x = w
        · exact Or.inr ⟨d₀, rfl, by_contra fun h => hshape ⟨hxw, h⟩⟩
        · exact Or.inl hxw
      obtain ⟨d, hdw, hd, hdS, hdn, hcol⟩ := G.exists_extend hS htrail hsub hwT hdl hshape'
      exact hcol (hmax d hdw hd hdS hdn dl hdl)
    obtain ⟨rfl, hcol⟩ := hclosed
    exact ⟨d₀ :: l, List.cons_ne_nil _ _,
      Or.inr ⟨⟨x, htrail⟩, hoff, d₀, rfl, dl, hdl, hcol⟩, htrail.2.2, hsub⟩

/-- Every set of edge copies with zero signed incidence count outside `T` is the edge-disjoint union
of telomeric trails and closed alternating trails through no vertex of `T`. -/
private theorem exists_decomposition_of_setDefect
    {T : Set (IntervalEnd ι)} (hT : ∀ v ∈ T, ∀ e, v ∈ G.edgeEnds e → e.isInterval = true) :
    ∀ (n : ℕ) (S : Finset (Σ e : Edge ι κ α, Fin (μ e))), S.card = n →
      (∀ v ∉ T, G.setDefect S v = 0) →
      ∃ dss : List (List (Step μ)),
        (∀ ds ∈ dss, G.IsTelomericTrail T ds ∨ G.IsClosedAlternatingTrail T ds) ∧
          (dss.flatten.map Step.copy).Nodup ∧ ∀ c, c ∈ dss.flatten.map Step.copy ↔ c ∈ S := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], by simp, by simp, by simp⟩
    obtain ⟨ds, hds, hgood, hnodup, hsub⟩ := G.exists_good_trail hT hS hne
    set S' := S \ (ds.map Step.copy).toFinset with hS'
    have hends := G.step_ends_of_good hgood
    have hS'zero : ∀ v ∉ T, G.setDefect S' v = 0 := by
      intro v hv
      have := G.setDefect_sdiff hends hnodup hsub v
      rw [hS v hv, G.sum_sgn_inc_eq_zero_of_good hgood hv, add_zero] at this
      exact this.symm
    have hlt : S'.card < n := by
      rw [← hcard]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, ?_⟩)
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil ds hds
      intro heq
      have hdS : d.copy ∈ S := hsub _ (List.mem_map_of_mem hd)
      rw [← heq] at hdS
      exact (Finset.mem_sdiff.1 hdS).2 (List.mem_toFinset.2 (List.mem_map_of_mem hd))
    obtain ⟨dss, hgood', hnodup', hmem'⟩ := ih _ hlt S' rfl hS'zero
    refine ⟨ds :: dss, ?_, ?_, fun c => ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hgood
      · exact hgood' x hx
    · rw [List.flatten_cons, List.map_append, List.nodup_append]
      refine ⟨hnodup, hnodup', fun a ha b hb hab => ?_⟩
      subst hab
      exact (Finset.mem_sdiff.1 ((hmem' a).1 hb)).2 (List.mem_toFinset.2 ha)
    · rw [List.flatten_cons, List.map_append, List.mem_append, hmem', hS', Finset.mem_sdiff,
        List.mem_toFinset]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact hsub c h
        · exact h
      · intro h
        by_cases hc : c ∈ ds.map Step.copy
        · exact Or.inl hc
        · exact Or.inr ⟨h, hc⟩

/-- **Balance as a trail decomposition.** If every vertex of `T` meets only interval edges, then
`μ` satisfies the balance conditions (1) outside `T` if and only if the edge copies of `G_μ`
partition into edge-disjoint trails, each a telomeric trail or a closed alternating trail through
no vertex of `T`. Balance alone does not give telomeric trails only
(`not_isTelomericDecomposition_cycle`). -/
theorem balanced_iff_exists_isTrailDecomposition [Finite ι] [Fintype κ] [Fintype α]
    {T : Set (IntervalEnd ι)} (hT : ∀ v ∈ T, ∀ e, v ∈ G.edgeEnds e → e.isInterval = true) :
    G.Balanced T μ ↔ ∃ dss : List (List (Step μ)), G.IsTrailDecomposition T dss := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun hbal => ?_, fun ⟨dss, h⟩ => G.balanced_of_isTrailDecomposition h⟩
  obtain ⟨dss, hgood, hnodup, hmem⟩ := G.exists_decomposition_of_setDefect hT _ Finset.univ rfl
    fun v hv => G.setDefect_univ hbal hv
  exact ⟨dss, hgood, hnodup, fun c => (hmem c).2 (Finset.mem_univ c)⟩

end Decomposition

/-! ### Telomeric vertices and the support of `μ` -/

section Telomeres

variable {μ : Edge ι κ α → ℕ}

/-- At a vertex whose only edges are interval edges, an alternating walk passes only at its two
ends: its incidence count there is `[u = v] + [w = v]`. -/
private theorem sum_inc_walk_of_onlyInterval [DecidableEq ι] {v : IntervalEnd ι}
    (hv : ∀ e, v ∈ G.edgeEnds e → e.isInterval = true) :
    ∀ (u w : IntervalEnd ι) (ds : List (Step μ)), G.IsWalk u w ds → IsAlternating ds →
      ds ≠ [] → (ds.map (inc v)).sum = (if u = v then 1 else 0) + (if w = v then 1 else 0)
  | u, w, [], _, _, hne => (hne rfl).elim
  | u, w, [d], h, _, _ => by
    obtain ⟨rfl, -, rfl⟩ := h
    simp [inc]
  | u, w, d :: d' :: ds, h, ha, _ => by
    obtain ⟨rfl, hd, h'⟩ := h
    rw [IsAlternating, List.isChain_cons_cons] at ha
    have hx : d.tgt ≠ v := by
      rintro rfl
      have h1 : d.copy.1.isInterval = true := by
        refine hv _ ?_
        rw [← hd]
        exact Sym2.mem_mk_right _ _
      have h2 : d'.copy.1.isInterval = true := by
        refine hv _ ?_
        rw [← h'.2.1, h'.1]
        exact Sym2.mem_mk_left _ _
      exact ha.1 (h1.trans h2.symm)
    have ih := sum_inc_walk_of_onlyInterval hv d.tgt w (d' :: ds) h' ha.2 (List.cons_ne_nil _ _)
    rw [List.map_cons, List.sum_cons, ih, inc]
    simp [hx]

/-- **Telomeres of one tour.** At a vertex `v` whose only edges are interval edges, as at a
telomeric vertex of the source, an alternating Eulerian tour of `G_μ` from `u` to `w ≠ u` gives
`μ(e_I(v)) = [u = v] + [w = v]`: the tour meets `v` only at its ends. -/
theorem interval_eq_of_isAlternatingEulerianTour [Finite ι] [Finite κ] [Finite α]
    [DecidableEq ι] {u w v : IntervalEnd ι} {ds : List (Step μ)}
    (hv : ∀ e, v ∈ G.edgeEnds e → e.isInterval = true) (huw : u ≠ w)
    (h : G.IsAlternatingEulerianTour u w ds) :
    μ (.interval v.interval) = (if u = v then 1 else 0) + (if w = v then 1 else 0) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite α
  have hne : ds ≠ [] := by
    rintro rfl
    exact huw h.1.1
  have h1 := G.sum_inc_walk_of_onlyInterval hv u w ds h.1.1 h.1.2.1 hne
  have h2 : (ds.map (inc v)).sum = ∑ e, (μ e : ℤ) * (if v ∈ G.edgeEnds e then 1 else 0) :=
    Eq.trans (congrArg List.sum (List.map_congr_left fun d hd =>
      G.inc_eq (G.step_ends_of_isWalk h.1.1 d hd) v))
      (sum_map_copy h.1.2.2 h.2 (fun e => if v ∈ G.edgeEnds e then (1 : ℤ) else 0))
  rw [Edge.sum_eq] at h2
  have hR : ∀ r : κ, v ∉ G.edgeEnds (.reference r) := fun r hr => by
    simpa [Edge.isInterval] using hv _ hr
  have hA : ∀ a : α, v ∉ G.edgeEnds (.variant a) := fun a ha => by
    simpa [Edge.isInterval] using hv _ ha
  simp only [G.mem_edgeEnds_interval, hR, hA, ite_false, mul_zero, Finset.sum_const_zero,
    add_zero, mul_ite, mul_one] at h2
  rw [Finset.sum_ite_eq] at h2
  simp only [Finset.mem_univ, ite_true] at h2
  rw [h1] at h2
  have h3 : ((μ (.interval v.interval) : ℕ) : ℤ) =
      (((if u = v then 1 else 0) + (if w = v then 1 else 0) : ℕ) : ℤ) := by
    rw [← h2]
    push_cast
    rfl
  exact_mod_cast h3

/-- Two vertices are joined by an edge of positive multiplicity, that is, by an edge of `G_μ`. -/
def PosAdj (μ : Edge ι κ α → ℕ) (x y : IntervalEnd ι) : Prop :=
  ∃ e, 0 < μ e ∧ s(x, y) = G.edgeEnds e

/-- Every vertex that a walk of `G_μ` visits is reached from its start along edges of `G_μ`. -/
theorem reachable_of_isWalk {u w : IntervalEnd ι} {ds : List (Step μ)} (h : G.IsWalk u w ds) :
    ∀ d ∈ ds, Relation.ReflTransGen (G.PosAdj μ) u d.src ∧
      Relation.ReflTransGen (G.PosAdj μ) u d.tgt := by
  induction ds generalizing u with
  | nil => simp
  | cons d l ih =>
    obtain ⟨rfl, hd, hl⟩ := h
    have hstep : G.PosAdj μ d.src d.tgt := ⟨d.copy.1, Nat.lt_of_le_of_lt (Nat.zero_le _)
      d.copy.2.isLt, hd⟩
    intro d' hd'
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact ⟨.refl, .single hstep⟩
    · obtain ⟨h1, h2⟩ := ih hl d' hd'
      exact ⟨.head hstep h1, .head hstep h2⟩

/-- **Support of one tour.** If `G_μ` has an alternating Eulerian tour from `u`, then both ends of
every edge of positive multiplicity are reached from `u` along edges of positive multiplicity. -/
theorem reachable_of_isAlternatingEulerianTour {u w : IntervalEnd ι} {ds : List (Step μ)}
    (h : G.IsAlternatingEulerianTour u w ds) {e : Edge ι κ α} (he : 0 < μ e)
    {x : IntervalEnd ι} (hx : x ∈ G.edgeEnds e) : Relation.ReflTransGen (G.PosAdj μ) u x := by
  obtain ⟨d, hd, hde⟩ := List.mem_map.1 (h.2 ⟨e, ⟨0, he⟩⟩)
  have hends := G.step_ends_of_isWalk h.1.1 d hd
  rw [hde] at hends
  rw [← hends, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact (G.reachable_of_isWalk h.1.1 d hd).1
  · exact (G.reachable_of_isWalk h.1.1 d hd).2

/-- A walk that starts at a vertex with no edge of positive multiplicity is empty. -/
theorem eq_nil_of_isWalk {u w : IntervalEnd ι} {ds : List (Step μ)}
    (hu : ∀ e, u ∈ G.edgeEnds e → μ e = 0) (h : G.IsWalk u w ds) : ds = [] := by
  cases ds with
  | nil => rfl
  | cons d l =>
    obtain ⟨rfl, hd, -⟩ := h
    have h0 := hu d.copy.1 (by rw [← hd]; exact Sym2.mem_mk_left _ _)
    have := d.copy.2.isLt
    omega

end Telomeres

/-! ### One chromosome -/

/-- The interval-adjacency graph of one reference chromosome `I_1 ⋯ I_n` with `n = m + 1`
intervals. Interval `I_{j+1}` is the index `j : Fin (m + 1)`, with ends `IntervalEnd.s j` and
`IntervalEnd.t j`; the reference edge `j : Fin m` joins `IntervalEnd.t j` to `IntervalEnd.s (j + 1)`
(the source's `(t_{j+1}, s_{j+2})`); the variant edges are `variantEdge`, each joining two distinct
ends. Its telomeric vertices are `{s_1, t_n} = {IntervalEnd.s 0, IntervalEnd.t (Fin.last m)}`
(`oneChromosomeTelomeres`). -/
def oneChromosome (m : ℕ) (variantEdge : α → Sym2 (IntervalEnd (Fin (m + 1))))
    (h : ∀ a, ¬ (variantEdge a).IsDiag) : IntervalAdjacencyGraph (Fin (m + 1)) (Fin m) α where
  refPrev := Fin.castSucc
  refNext := Fin.succ
  refPrev_injective := Fin.castSucc_injective m
  refNext_injective := Fin.succ_injective m
  variantEdge := variantEdge
  variantEdge_not_isDiag := h

/-- The telomeric vertices `T = {s_1, t_n}` of one chromosome with `n = m + 1` intervals:
`IntervalEnd.s 0` and `IntervalEnd.t (Fin.last m)`. -/
def oneChromosomeTelomeres (m : ℕ) : Set (IntervalEnd (Fin (m + 1))) :=
  {.s 0, .t (Fin.last m)}

/-- The multiplicities of the reference genome: one copy of each interval edge and each reference
edge, and no copy of a variant edge. -/
def referenceMultiplicity : Edge ι κ α → ℕ
  | .interval _ => 1
  | .reference _ => 1
  | .variant _ => 0

/-- The steps of the reference chromosome from `s_1` to the end `t_j` of interval `j`:
`s_1 → t_1 → s_2 → ⋯ → s_j → t_j`, through the interval edges and the reference edges between them,
as steps of `G_μ` for `μ = referenceMultiplicity`. For the last interval it is an alternating
Eulerian tour (`isAlternatingEulerianTour_referenceTour`). -/
def referenceTour (m : ℕ) (α : Type*) :
    Fin (m + 1) → List (Step (referenceMultiplicity : Edge (Fin (m + 1)) (Fin m) α → ℕ)) :=
  Fin.induction [⟨⟨.interval 0, ⟨0, Nat.one_pos⟩⟩, .s 0, .t 0⟩] fun k l =>
    l ++ [⟨⟨.reference k, ⟨0, Nat.one_pos⟩⟩, .t k.castSucc, .s k.succ⟩,
      ⟨⟨.interval k.succ, ⟨0, Nat.one_pos⟩⟩, .s k.succ, .t k.succ⟩]

section OneChromosome

variable {m : ℕ} {variantEdge : α → Sym2 (IntervalEnd (Fin (m + 1)))}
  {hvar : ∀ a, ¬ (variantEdge a).IsDiag}

theorem referenceTour_zero :
    referenceTour m α 0 = [⟨⟨.interval 0, ⟨0, Nat.one_pos⟩⟩, .s 0, .t 0⟩] := by
  simp [referenceTour]

theorem referenceTour_succ (k : Fin m) :
    referenceTour m α k.succ = referenceTour m α k.castSucc ++
      [⟨⟨.reference k, ⟨0, Nat.one_pos⟩⟩, .t k.castSucc, .s k.succ⟩,
        ⟨⟨.interval k.succ, ⟨0, Nat.one_pos⟩⟩, .s k.succ, .t k.succ⟩] := by
  simp [referenceTour, Fin.induction_succ]

private theorem isWalk_referenceTour (j : Fin (m + 1)) :
    (oneChromosome m variantEdge hvar).IsWalk (.s 0) (.t j) (referenceTour m α j) := by
  induction j using Fin.induction with
  | zero => rw [referenceTour_zero]; exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rw [referenceTour_succ]
    exact isWalk_append _ ih ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem isAlternating_referenceTour (j : Fin (m + 1)) :
    IsAlternating (referenceTour m α j) ∧
      ∀ d ∈ (referenceTour m α j).getLast?, d.copy.1.isInterval = true := by
  induction j using Fin.induction with
  | zero => simp [referenceTour_zero, IsAlternating, Edge.isInterval]
  | succ k ih =>
    rw [referenceTour_succ, IsAlternating, List.isChain_append]
    refine ⟨⟨ih.1, ?_, fun x hx y hy => ?_⟩, ?_⟩
    · simp [Edge.isInterval]
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      rw [ih.2 x hx]
      simp [Edge.isInterval]
    · simp [Edge.isInterval]

/-- Positions along the reference tour: `2 j` for the interval edge `j`, `2 j + 1` for the
reference edge `j`. -/
private def tourPosition :
    (Σ e : Edge (Fin (m + 1)) (Fin m) α, Fin (referenceMultiplicity e)) → ℕ
  | ⟨.interval j, _⟩ => 2 * j
  | ⟨.reference r, _⟩ => 2 * r + 1
  | ⟨.variant _, _⟩ => 0

private theorem map_tourPosition_referenceTour (j : Fin (m + 1)) :
    (referenceTour m α j).map (fun d => tourPosition d.copy) = List.range (2 * j + 1) := by
  induction j using Fin.induction with
  | zero => simp [referenceTour_zero, tourPosition]
  | succ k ih =>
    rw [referenceTour_succ, List.map_append, ih]
    simp only [List.map_cons, List.map_nil, tourPosition, Fin.val_castSucc, Fin.val_succ]
    rw [show 2 * (k.1 + 1) = 2 * k.1 + 1 + 1 by ring, List.range_succ (n := 2 * k.1 + 1 + 1),
      List.range_succ (n := 2 * k.1 + 1)]
    simp

private theorem tourPosition_injective :
    Function.Injective (tourPosition (m := m) (α := α)) := by
  rintro ⟨e, i⟩ ⟨e', i'⟩ h
  cases e with
  | interval j =>
    cases e' with
    | interval j' =>
      have hj : j = j' := Fin.ext (by simp only [tourPosition] at h; omega)
      subst hj
      have hi : i = i' := Fin.ext (by
        have := i.isLt; have := i'.isLt; simp_all [referenceMultiplicity])
      rw [hi]
    | reference r' => simp only [tourPosition] at h; omega
    | variant a' => exact i'.elim0
  | reference r =>
    cases e' with
    | interval j' => simp only [tourPosition] at h; omega
    | reference r' =>
      have hr : r = r' := Fin.ext (by simp only [tourPosition] at h; omega)
      subst hr
      have hi : i = i' := Fin.ext (by
        have := i.isLt; have := i'.isLt; simp_all [referenceMultiplicity])
      rw [hi]
    | variant a' => exact i'.elim0
  | variant a => exact i.elim0

private theorem tourPosition_lt (c : Σ e : Edge (Fin (m + 1)) (Fin m) α,
    Fin (referenceMultiplicity e)) : tourPosition c < 2 * (Fin.last m : ℕ) + 1 := by
  rcases c with ⟨e, i⟩
  cases e with
  | interval j => simp only [tourPosition, Fin.val_last]; omega
  | reference r => simp only [tourPosition, Fin.val_last]; omega
  | variant a => exact i.elim0

/-- **The reference genome is an alternating Eulerian tour.** For every one-chromosome
interval-adjacency graph, the reference chromosome `s_1 → t_1 → s_2 → ⋯ → t_n` is an alternating
Eulerian tour of `G_μ` from `s_1` to `t_n` for the reference multiplicities. -/
theorem isAlternatingEulerianTour_referenceTour :
    (oneChromosome m variantEdge hvar).IsAlternatingEulerianTour (.s 0) (.t (Fin.last m))
      (referenceTour m α (Fin.last m)) := by
  have hpos := map_tourPosition_referenceTour (α := α) (Fin.last m)
  have hnodup : ((referenceTour m α (Fin.last m)).map Step.copy).Nodup := by
    refine List.Nodup.of_map tourPosition ?_
    rw [List.map_map]
    exact hpos ▸ List.nodup_range
  refine ⟨⟨isWalk_referenceTour _, (isAlternating_referenceTour _).1, hnodup⟩, fun c => ?_⟩
  have hc : tourPosition c ∈ (referenceTour m α (Fin.last m)).map (fun d => tourPosition d.copy) :=
    hpos ▸ List.mem_range.2 (tourPosition_lt c)
  obtain ⟨d, hd, hdc⟩ := List.mem_map.1 hc
  exact List.mem_map.2 ⟨d, hd, tourPosition_injective hdc⟩

/-- The reference multiplicities are balanced outside `{s_1, t_n}`. -/
theorem balanced_referenceMultiplicity [Fintype α] :
    (oneChromosome m variantEdge hvar).Balanced (oneChromosomeTelomeres m)
      referenceMultiplicity :=
  balanced_of_isAlternatingEulerianTour _ (by simp [oneChromosomeTelomeres])
    (by simp [oneChromosomeTelomeres]) isAlternatingEulerianTour_referenceTour

/-- **One chromosome is connected.** Every vertex of a one-chromosome interval-adjacency graph is
reached from `s_1` through interval and reference edges (edges of positive reference
multiplicity), so the connectivity hypothesis of Theorem 1 always holds. -/
theorem reachable_oneChromosome (x : IntervalEnd (Fin (m + 1))) :
    Relation.ReflTransGen ((oneChromosome m variantEdge hvar).PosAdj referenceMultiplicity)
      (.s 0) x :=
  reachable_of_isAlternatingEulerianTour _ isAlternatingEulerianTour_referenceTour
    (e := .interval x.interval) Nat.one_pos (by cases x <;> simp)

/-- **Copy-number balance and alternating Eulerian tours, one chromosome.** This is Theorem 1 of
the source: for a one-chromosome interval-adjacency graph with `n = m + 1` intervals, telomeric
vertices `T = {s_1, t_n}` and any variant edges, there is a multiplicity `μ : E → ℕ` satisfying the
copy-number balance conditions (1) if and only if there is a multigraph `G_μ` with an alternating
Eulerian tour beginning at `s_1` and ending at `t_n`. The source assumes
`G` connected; a one-chromosome graph always is (`reachable_oneChromosome`). Both sides always
hold, witnessed by the reference genome (`isAlternatingEulerianTour_referenceTour`); for a fixed
`μ`, a tour forces balance (`balanced_of_isAlternatingEulerianTour`) but balance does not give a
tour (`not_isAlternatingEulerianTour_doubleInterval`, `not_isAlternatingEulerianTour_cycle`).

Source: L. Oesper, A. Ritz, S. J. Aerni, R. Drebin, B. J. Raphael, Reconstructing cancer genomes
from paired-end sequencing data, BMC Bioinformatics 13 (Suppl 6), S10 (2012), Theorem 1;
<https://doi.org/10.1186/1471-2105-13-S6-S10>. -/
theorem exists_balanced_iff_exists_isAlternatingEulerianTour [Fintype α] :
    (∃ μ, (oneChromosome m variantEdge hvar).Balanced (oneChromosomeTelomeres m) μ) ↔
      ∃ (μ : Edge (Fin (m + 1)) (Fin m) α → ℕ) (ds : List (Step μ)),
        (oneChromosome m variantEdge hvar).IsAlternatingEulerianTour (.s 0) (.t (Fin.last m)) ds :=
  ⟨fun _ => ⟨referenceMultiplicity, referenceTour m α (Fin.last m),
      isAlternatingEulerianTour_referenceTour⟩,
    fun ⟨μ, _, h⟩ => ⟨μ, balanced_of_isAlternatingEulerianTour _
      (by simp [oneChromosomeTelomeres]) (by simp [oneChromosomeTelomeres]) h⟩⟩

/-- **Fixed `μ`, first telomere.** If no variant edge meets `s_1`, an alternating Eulerian tour of
`G_μ` from `s_1` to `t_n` forces `μ(e_I(1)) = 1` for the interval edge of `I_1` (index `0`). -/
theorem interval_zero_eq_one_of_isAlternatingEulerianTour [Finite α]
    {μ : Edge (Fin (m + 1)) (Fin m) α → ℕ} {ds : List (Step μ)}
    (hs : ∀ a, (IntervalEnd.s 0 : IntervalEnd (Fin (m + 1))) ∉ variantEdge a)
    (h : (oneChromosome m variantEdge hvar).IsAlternatingEulerianTour (.s 0) (.t (Fin.last m)) ds) :
    μ (.interval 0) = 1 := by
  have hv : ∀ e, (IntervalEnd.s 0 : IntervalEnd (Fin (m + 1))) ∈
      (oneChromosome m variantEdge hvar).edgeEnds e → e.isInterval = true := by
    intro e he
    cases e with
    | interval j => rfl
    | reference r =>
      simp [oneChromosome, Sym2.mem_iff, (Fin.succ_ne_zero r).symm] at he
    | variant a => exact absurd he (hs a)
  simpa using interval_eq_of_isAlternatingEulerianTour _ hv (by simp) h

/-- **Fixed `μ`, last telomere.** If no variant edge meets `t_n`, an alternating Eulerian tour of
`G_μ` from `s_1` to `t_n` forces `μ(e_I(n)) = 1` for the interval edge of `I_n` (index
`Fin.last m`). -/
theorem interval_last_eq_one_of_isAlternatingEulerianTour [Finite α]
    {μ : Edge (Fin (m + 1)) (Fin m) α → ℕ} {ds : List (Step μ)}
    (ht : ∀ a, (IntervalEnd.t (Fin.last m) : IntervalEnd (Fin (m + 1))) ∉ variantEdge a)
    (h : (oneChromosome m variantEdge hvar).IsAlternatingEulerianTour (.s 0) (.t (Fin.last m)) ds) :
    μ (.interval (Fin.last m)) = 1 := by
  have hv : ∀ e, (IntervalEnd.t (Fin.last m) : IntervalEnd (Fin (m + 1))) ∈
      (oneChromosome m variantEdge hvar).edgeEnds e → e.isInterval = true := by
    intro e he
    cases e with
    | interval j => rfl
    | reference r =>
      simp only [oneChromosome, edgeEnds_reference, Sym2.mem_iff, IntervalEnd.t.injEq,
        reduceCtorEq, or_false] at he
      exact absurd he (Fin.castSucc_lt_last r).ne'
    | variant a => exact absurd he (ht a)
  simpa using interval_eq_of_isAlternatingEulerianTour _ hv (by simp) h

end OneChromosome

/-- **Copy-number balance and telomeric trail decompositions.** This is Theorem 2 of the source: for
an interval-adjacency graph `G` of several chromosomes with any set `T` of telomeric vertices
(including telomeres other than the reference chromosome ends), there is a multiplicity
`μ : E → ℕ` satisfying the copy-number balance conditions (1) at every `v ∉ T` if and only if there
is a multigraph `G_μ` with a set of edge-disjoint telomeric trails whose union is the edge multiset
of `G_μ`. Both sides always hold (`μ = 0` and no trails); for a fixed `μ`, such trails force
balance (`balanced_of_isTelomericDecomposition`) but balance does not give them
(`not_isTelomericDecomposition_cycle`).

Source: L. Oesper, A. Ritz, S. J. Aerni, R. Drebin, B. J. Raphael, Reconstructing cancer genomes
from paired-end sequencing data, BMC Bioinformatics 13 (Suppl 6), S10 (2012), Theorem 2;
<https://doi.org/10.1186/1471-2105-13-S6-S10>. -/
theorem exists_balanced_iff_exists_isTelomericDecomposition [Fintype κ] [Fintype α]
    [DecidableEq ι] [Finite ι] (T : Set (IntervalEnd ι)) :
    (∃ μ, G.Balanced T μ) ↔
      ∃ (μ : Edge ι κ α → ℕ) (dss : List (List (Step μ))), G.IsTelomericDecomposition T dss :=
  ⟨fun _ => ⟨fun _ => 0, [], by simp, by simp,
      fun c => c.2.elim0⟩,
    fun ⟨μ, _, h⟩ => ⟨μ, G.balanced_of_isTelomericDecomposition h⟩⟩

/-! ### For a fixed `μ`, balance does not give tours -/

/-- The interval-adjacency graph of one interval `I_1`, with no variant edge. -/
abbrev singleInterval : IntervalAdjacencyGraph (Fin 1) (Fin 0) Empty :=
  oneChromosome 0 Empty.elim fun a => a.elim

/-- Two copies of the interval edge of a single interval, and nothing else. -/
def doubleInterval : Edge (Fin 1) (Fin 0) Empty → ℕ
  | .interval _ => 2
  | .reference _ => 0
  | .variant _ => 0

/-- Balance is vacuous for one interval: both of its ends are telomeric. -/
theorem balanced_doubleInterval :
    singleInterval.Balanced (oneChromosomeTelomeres 0) doubleInterval := by
  intro v hv
  exfalso
  apply hv
  rcases v with j | j <;> fin_cases j <;> simp [oneChromosomeTelomeres]

/-- **A balanced multiplicity without a tour.** For one interval with `μ(e_I(1)) = 2`, condition (1)
holds vacuously, yet the two copies of the interval edge do not form one alternating trail from
`s_1` to `t_1`. -/
theorem not_isAlternatingEulerianTour_doubleInterval (ds : List (Step doubleInterval)) :
    ¬ singleInterval.IsAlternatingEulerianTour (.s 0) (.t (Fin.last 0)) ds := fun h => by
  have := interval_zero_eq_one_of_isAlternatingEulerianTour (fun a => a.elim) h
  simp [doubleInterval] at this

/-- One chromosome of three intervals `I_1 I_2 I_3` (indices `0, 1, 2`) with the
tandem-duplication variant edge `(t_2, s_2)` (ends `IntervalEnd.t 1` and `IntervalEnd.s 1`), which
joins the end of the middle interval to its own start. -/
abbrev tandemDuplicationGraph : IntervalAdjacencyGraph (Fin 3) (Fin 2) Unit :=
  oneChromosome 2 (fun _ => s(.t 1, .s 1)) fun _ => by simp

/-- One copy of the middle interval edge `e_I(2)` and one of the duplication edge `(t_2, s_2)`:
a cycle of positive multiplicity that avoids the telomeres `s_1, t_3`. -/
def cycleMultiplicity : Edge (Fin 3) (Fin 2) Unit → ℕ
  | .interval j => if j = 1 then 1 else 0
  | .reference _ => 0
  | .variant _ => 1

/-- The cycle `cycleMultiplicity` is balanced outside the telomeres `{s_1, t_3}`. -/
theorem balanced_cycleMultiplicity :
    tandemDuplicationGraph.Balanced (oneChromosomeTelomeres 2) cycleMultiplicity := by
  intro v _
  rcases v with j | j <;> fin_cases j <;> decide

/-- Neither telomere `s_1`, `t_3` meets an edge of positive multiplicity in `cycleMultiplicity`. -/
private theorem cycleMultiplicity_eq_zero_at_telomere {u : IntervalEnd (Fin 3)}
    (hu : u ∈ oneChromosomeTelomeres 2) (e : Edge (Fin 3) (Fin 2) Unit)
    (he : u ∈ tandemDuplicationGraph.edgeEnds e) : cycleMultiplicity e = 0 := by
  simp only [oneChromosomeTelomeres, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl <;> revert e <;> decide

/-- **A balanced cycle without a tour.** The balanced `cycleMultiplicity` admits no alternating
Eulerian tour from `s_1` to `t_3`, although the unweighted graph is connected. -/
theorem not_isAlternatingEulerianTour_cycle (ds : List (Step cycleMultiplicity)) :
    ¬ tandemDuplicationGraph.IsAlternatingEulerianTour (.s 0) (.t (Fin.last 2)) ds := fun h => by
  have := eq_nil_of_isWalk _ (cycleMultiplicity_eq_zero_at_telomere (by
    simp [oneChromosomeTelomeres])) h.1.1
  subst this
  exact absurd h.1.1 (by simp [IsWalk])

/-- **A balanced cycle without telomeric trails.** The balanced `cycleMultiplicity` admits no
decomposition of `G_μ` into telomeric trails: no trail can leave a telomere, and the cycle must
be covered. -/
theorem not_isTelomericDecomposition_cycle (dss : List (List (Step cycleMultiplicity))) :
    ¬ tandemDuplicationGraph.IsTelomericDecomposition (oneChromosomeTelomeres 2) dss :=
  fun h => by
  have hnil : ∀ ds ∈ dss, False := fun ds hds => by
    obtain ⟨⟨u, hu, w, -, hw, -, -⟩, hhead, -⟩ := h.1 ds hds
    have := eq_nil_of_isWalk _ (cycleMultiplicity_eq_zero_at_telomere hu) hw
    subst this
    simp at hhead
  obtain ⟨d, hd, -⟩ := List.mem_map.1 (h.2.2 ⟨.interval 1, ⟨0, by decide⟩⟩)
  obtain ⟨ds, hds, -⟩ := List.mem_flatten.1 hd
  exact hnil ds hds

end IntervalAdjacencyGraph

/-! ### Maximum-likelihood multiplicities, Eqs. (2)–(3) -/

section Likelihood

open MeasureTheory ProbabilityTheory MathlibExt.Probability.PoissonWeakConvergence
open scoped NNReal

/-- The term `ρ x - r log(ρ x)` of objective (2) for one interval: `r` reads, `ρ` expected reads per
copy (in the source `ρ_j = λ_j / τ = N L_j / (L_R τ)`, with `N` concordant reads in all, interval
length `L_j`, reference length `L_R` and `τ` expected copies of an interval in a non-rearranged
sample) and multiplicity `x`. Lean's `log 0 = 0` makes it `0` at `ρ x = 0`, where the Poisson
probability of `r > 0` reads is zero (`poissonProbMeasure_zero_real_singleton`). Where `ρ x > 0` or
`r = 0`, it equals `-log P(r | ρ x) - log r!` (`neg_log_poissonProbMeasure_real_singleton`). -/
noncomputable def poissonTerm (ρ r x : ℝ) : ℝ := ρ * x - r * Real.log (ρ * x)

/-- **Poisson negative log-likelihood of interval multiplicities.** Objective Eq. (2) at the
interval multiplicities `x j` (`μ_j = μ(e_I(j))` for integer multiplicities):
`∑_j (ρ_j x_j - r_j log(ρ_j x_j))`. Where every interval with reads has `ρ_j x_j > 0`, it is the
negative Poisson log-likelihood with the constant `∑_j log r_j!` removed
(`neg_log_prod_poissonProbMeasure`, `IntervalAdjacencyGraph.neg_log_likelihood`).

Source: L. Oesper, A. Ritz, S. J. Aerni, R. Drebin, B. J. Raphael, Reconstructing cancer genomes
from paired-end sequencing data, BMC Bioinformatics 13 (Suppl 6), S10 (2012), Eq. (2);
<https://doi.org/10.1186/1471-2105-13-S6-S10>. -/
noncomputable def negLogLikelihood {ι : Type*} [Fintype ι] (ρ : ι → ℝ≥0) (r : ι → ℕ)
    (x : ι → ℝ) : ℝ :=
  ∑ j, poissonTerm (ρ j) (r j) (x j)

/-- **The objective is the negative log-likelihood.** If the read count of interval `j` is Poisson
with mean `ρ_j x_j`, independently over intervals, the likelihood of the counts `r` is
`∏_j P(r_j | ρ_j x_j)`. Where every interval with reads has `ρ_j x_j > 0`, its negative logarithm
is objective (2) plus the constant `∑_j log r_j!`. -/
theorem neg_log_prod_poissonProbMeasure {ι : Type*} [Fintype ι] (ρ : ι → ℝ≥0) (r : ι → ℕ)
    (x : ι → ℝ≥0) (hx : ∀ j, 0 < ρ j * x j ∨ r j = 0) :
    -Real.log (∏ j, (poissonProbMeasure (ρ j * x j) : Measure ℝ).real {(r j : ℝ)}) =
      negLogLikelihood ρ r (fun j => (x j : ℝ)) + ∑ j, Real.log (r j).factorial := by
  have hpos : ∀ j, (poissonProbMeasure (ρ j * x j) : Measure ℝ).real {(r j : ℝ)} ≠ 0 := by
    intro j
    rw [poissonProbMeasure_real_singleton]
    rcases hx j with h | h
    · positivity
    · simp [h]
  rw [Real.log_prod fun j _ => hpos j, ← Finset.sum_neg_distrib, negLogLikelihood,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_log_poissonProbMeasure_real_singleton _ _ (hx j), poissonTerm]
  push_cast
  ring

/-- Each term of objective (2) is convex in the multiplicity `x > 0`. -/
theorem convexOn_poissonTerm {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) :
    ConvexOn ℝ (Set.Ioi 0) (poissonTerm ρ r) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  simp only [smul_eq_mul, poissonTerm]
  rcases hρ.eq_or_lt with rfl | hρ
  · simp
  have hxy : 0 < a * x + b * y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hlog
  rw [Real.log_mul hρ.ne' hxy.ne', Real.log_mul hρ.ne' hx'.ne', Real.log_mul hρ.ne' hy'.ne']
  have hab' : a * (r * Real.log ρ) + b * (r * Real.log ρ) = r * Real.log ρ := by
    rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hlog hr]

/-- With reads (`r > 0`) and `ρ > 0`, each term of objective (2) is strictly convex in `x > 0`. -/
theorem strictConvexOn_poissonTerm {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    StrictConvexOn ℝ (Set.Ioi 0) (poissonTerm ρ r) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  simp only [smul_eq_mul, poissonTerm]
  have hxy' : 0 < a * x + b * y := (convex_Ioi (0 : ℝ)) hx hy ha.le hb.le hab
  have hlog := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hlog
  rw [Real.log_mul hρ.ne' hxy'.ne', Real.log_mul hρ.ne' hx'.ne', Real.log_mul hρ.ne' hy'.ne']
  have hab' : a * (r * Real.log ρ) + b * (r * Real.log ρ) = r * Real.log ρ := by
    rw [← add_mul, hab, one_mul]
  nlinarith [mul_lt_mul_of_pos_left hlog hr]

/-- **Convexity of the Poisson objective.** Objective Eq. (2) is convex on the multiplicities `x`
with every `x_j > 0`: it is a sum of convex functions of one coordinate each (separable
convex). -/
theorem convexOn_negLogLikelihood {ι : Type*} [Fintype ι] (ρ : ι → ℝ≥0) (r : ι → ℕ) :
    ConvexOn ℝ {x : ι → ℝ | ∀ j, 0 < x j} (negLogLikelihood ρ r) := by
  have hset : {x : ι → ℝ | ∀ j, 0 < x j} = Set.univ.pi fun _ => Set.Ioi 0 := by
    ext x
    simp
  have hconv : Convex ℝ {x : ι → ℝ | ∀ j, 0 < x j} := hset ▸ convex_pi fun _ _ => convex_Ioi 0
  refine ⟨hconv, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [negLogLikelihood, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := (convexOn_poissonTerm (ρ j).coe_nonneg (Nat.cast_nonneg (r j))).2
    (hx j) (hy j) ha hb hab
  simpa only [smul_eq_mul] using h

/-- The value `r - r log r` of a term of objective (2) at `x = r / ρ`. -/
theorem poissonTerm_div {ρ r : ℝ} (hρ : 0 < ρ) :
    poissonTerm ρ r (r / ρ) = r - r * Real.log r := by
  rw [poissonTerm, mul_div_cancel₀ _ hρ.ne']

/-- A term of objective (2) depends on the multiplicity only through the mean `ρ x`, and is
smallest when the mean is the read count: `ρ x₀ = r` gives `poissonTerm ρ r x₀ ≤ poissonTerm ρ r x`
for every `x` with `ρ x > 0`, and, when `r = 0`, for every `x` with `ρ x ≥ 0`. -/
theorem poissonTerm_le_of_mul_eq {ρ r x₀ x : ℝ} (hr : 0 ≤ r) (hx₀ : ρ * x₀ = r)
    (hx : 0 < ρ * x ∨ (r = 0 ∧ 0 ≤ ρ * x)) : poissonTerm ρ r x₀ ≤ poissonTerm ρ r x := by
  rcases hx with hx | ⟨rfl, hx⟩
  · rcases hr.eq_or_lt with hr0 | hr0
    · subst hr0
      simp [poissonTerm, hx₀, hx.le]
    rw [poissonTerm, poissonTerm, hx₀]
    have h := Real.log_le_sub_one_of_pos (div_pos hx hr0)
    rw [Real.log_div hx.ne' hr0.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hr0.le
    have hrne := hr0.ne'
    have h'' : r * (ρ * x / r - 1) = ρ * x - r := by field_simp
    nlinarith
  · simp [poissonTerm, hx₀, hx]

/-- **Unconstrained maximum likelihood, one interval.** With reads (`r > 0`) and `ρ > 0`, the term
`ρ x - r log(ρ x)` of objective (2) is minimized over `x > 0` exactly at `x = r / ρ`. -/
theorem poissonTerm_div_le {ρ r x : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hx : 0 < x) :
    poissonTerm ρ r (r / ρ) ≤ poissonTerm ρ r x :=
  poissonTerm_le_of_mul_eq hr.le (mul_div_cancel₀ _ hρ.ne') (Or.inl (mul_pos hρ hx))

/-- The minimizer `x = r / ρ` of a term of objective (2) is unique. -/
theorem poissonTerm_eq_div_iff {ρ r x : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hx : 0 < x) :
    poissonTerm ρ r x = poissonTerm ρ r (r / ρ) ↔ x = r / ρ := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hne
  have hy : 0 < ρ * x := mul_pos hρ hx
  have hyr : ρ * x / r ≠ 1 := by
    intro h1
    apply hne
    field_simp
    linarith [(div_eq_one_iff_eq hr.ne').1 h1]
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hy hr) hyr
  rw [Real.log_div hy.ne' hr.ne'] at hlt
  have h' := mul_lt_mul_of_pos_left hlt hr
  have hrne := hr.ne'
  have h'' : r * (ρ * x / r - 1) = ρ * x - r := by field_simp
  rw [poissonTerm_div hρ, poissonTerm] at h
  nlinarith

/-- With no reads (`r = 0`), the term `ρ x` of objective (2) has no minimizer over `x > 0` when
`ρ > 0`: halving `x` always lowers it, and its infimum `0` is attained only at `x = 0`. -/
theorem poissonTerm_zero_half_lt {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    poissonTerm ρ 0 (x / 2) < poissonTerm ρ 0 x := by
  simp only [poissonTerm, zero_mul, sub_zero]
  nlinarith

/-- **Unconstrained maximum likelihood.** With reads in every interval (`r_j > 0`) and every
`ρ_j > 0`, objective (2) is minimized over the multiplicities `x` with every `x_j > 0` exactly at
`x_j = r_j / ρ_j`. -/
theorem negLogLikelihood_div_le {ι : Type*} [Fintype ι] {ρ : ι → ℝ≥0} {r : ι → ℕ}
    (hρ : ∀ j, 0 < ρ j) (hr : ∀ j, 0 < r j) {x : ι → ℝ} (hx : ∀ j, 0 < x j) :
    negLogLikelihood ρ r (fun j => r j / ρ j) ≤ negLogLikelihood ρ r x :=
  Finset.sum_le_sum fun j _ => poissonTerm_div_le (by exact_mod_cast hρ j)
    (by exact_mod_cast hr j) (hx j)

/-- The minimizer `x_j = r_j / ρ_j` of objective (2) is unique. -/
theorem negLogLikelihood_eq_div_iff {ι : Type*} [Fintype ι] {ρ : ι → ℝ≥0} {r : ι → ℕ}
    (hρ : ∀ j, 0 < ρ j) (hr : ∀ j, 0 < r j) {x : ι → ℝ} (hx : ∀ j, 0 < x j) :
    negLogLikelihood ρ r x = negLogLikelihood ρ r (fun j => r j / ρ j) ↔
      x = fun j => (r j : ℝ) / ρ j := by
  refine ⟨fun h => funext fun j => ?_, fun h => h ▸ rfl⟩
  have hρj : (0 : ℝ) < ρ j := by exact_mod_cast hρ j
  have hrj : (0 : ℝ) < r j := by exact_mod_cast hr j
  have hle : ∀ i ∈ Finset.univ, 0 ≤ poissonTerm (ρ i) (r i) (x i) -
      poissonTerm (ρ i) (r i) (r i / ρ i) := fun i _ => sub_nonneg.2
    (poissonTerm_div_le (by exact_mod_cast hρ i) (by exact_mod_cast hr i) (hx i))
  have hsum : ∑ i, (poissonTerm (ρ i) (r i) (x i) - poissonTerm (ρ i) (r i) (r i / ρ i)) = 0 := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  have hj := (Finset.sum_eq_zero_iff_of_nonneg hle).1 hsum j (Finset.mem_univ j)
  exact (poissonTerm_eq_div_iff hρj hrj (hx j)).1 (sub_eq_zero.1 hj)

namespace IntervalAdjacencyGraph

variable {ι κ α : Type*} (G : IntervalAdjacencyGraph ι κ α)

/-- **Poisson likelihood of interval multiplicities.** The likelihood `∏_j P(r_j | ρ_j μ_j)` of
the read counts `r` under the multiplicity `μ`, the read count of interval `j` being Poisson with
mean `ρ_j μ_j` (`μ_j = μ(e_I(j))`), independently over intervals: the factor of interval `j` is the
probability that the Poisson law `poissonProbMeasure (ρ_j μ_j)` on `ℝ` gives the point `r_j`.

Source: L. Oesper, A. Ritz, S. J. Aerni, R. Drebin, B. J. Raphael, Reconstructing cancer genomes
from paired-end sequencing data, BMC Bioinformatics 13 (Suppl 6), S10 (2012), Methods, Eq. (2);
<https://doi.org/10.1186/1471-2105-13-S6-S10>. -/
noncomputable def likelihood [Fintype ι] (ρ : ι → ℝ≥0) (r : ι → ℕ) (μ : Edge ι κ α → ℕ) : ℝ :=
  ∏ j, (poissonProbMeasure (ρ j * μ (.interval j)) : Measure ℝ).real {(r j : ℝ)}

/-- Every interval with reads has a positive expected count `ρ_j μ_j`. This holds exactly when
the Poisson likelihood `likelihood ρ r μ` of the counts is positive (`positiveLikelihood_iff`). -/
def PositiveLikelihood (ρ : ι → ℝ≥0) (r : ι → ℕ) (μ : Edge ι κ α → ℕ) : Prop :=
  ∀ j, r j ≠ 0 → 0 < (ρ j : ℝ) * μ (.interval j)

/-- A Poisson point probability is positive exactly when the point is `0` or the rate is
positive. -/
private theorem real_singleton_pos_iff (lam : ℝ≥0) (r : ℕ) :
    0 < (poissonProbMeasure lam : Measure ℝ).real {(r : ℝ)} ↔ (r ≠ 0 → 0 < (lam : ℝ)) := by
  rw [poissonProbMeasure_real_singleton]
  constructor
  · intro h hr
    by_contra hl
    have h0 : (lam : ℝ) = 0 := le_antisymm (not_lt.1 hl) lam.coe_nonneg
    rw [h0, zero_pow hr] at h
    simp at h
  · intro h
    rcases eq_or_ne r 0 with rfl | hr
    · simp [Real.exp_pos]
    · have hl : 0 < lam := by exact_mod_cast h hr
      positivity

/-- **Positive likelihood.** The Poisson likelihood of the read counts is positive exactly when
every interval with reads has a positive expected count `ρ_j μ_j`. -/
theorem positiveLikelihood_iff [Fintype ι] {ρ : ι → ℝ≥0} {r : ι → ℕ} {μ : Edge ι κ α → ℕ} :
    PositiveLikelihood ρ r μ ↔ 0 < likelihood ρ r μ := by
  constructor
  · intro h
    refine Finset.prod_pos fun j _ => (real_singleton_pos_iff _ _).2 fun hr => ?_
    push_cast
    exact h j hr
  · intro h j hr
    by_contra hj
    have h0 : (poissonProbMeasure (ρ j * μ (.interval j)) : Measure ℝ).real {(r j : ℝ)} = 0 := by
      refine le_antisymm (not_lt.1 fun hp => hj ?_) measureReal_nonneg
      have h' := (real_singleton_pos_iff _ _).1 hp hr
      push_cast at h'
      exact h'
    rw [likelihood, Finset.prod_eq_zero (Finset.mem_univ j) h0] at h
    exact lt_irrefl _ h

/-- **Zero likelihood.** If some interval with reads has expected count `ρ_j μ_j = 0`, the
Poisson likelihood of the read counts is zero. -/
theorem likelihood_eq_zero_of_not_positiveLikelihood [Fintype ι] {ρ : ι → ℝ≥0} {r : ι → ℕ}
    {μ : Edge ι κ α → ℕ} (h : ¬ PositiveLikelihood ρ r μ) : likelihood ρ r μ = 0 :=
  le_antisymm (not_lt.1 (mt positiveLikelihood_iff.2 h))
    (Finset.prod_nonneg fun _ _ => measureReal_nonneg)

/-- **Negative log of the Poisson likelihood.** If every interval with reads has a positive expected
count, the negative logarithm of the Poisson likelihood of the read counts is objective (2) at
`x_j = μ_j` plus the constant `∑_j log r_j!`. -/
theorem neg_log_likelihood [Fintype ι] {ρ : ι → ℝ≥0} {r : ι → ℕ} {μ : Edge ι κ α → ℕ}
    (hμ : PositiveLikelihood ρ r μ) :
    -Real.log (likelihood ρ r μ) =
      negLogLikelihood ρ r (fun j => (μ (.interval j) : ℝ)) + ∑ j, Real.log (r j).factorial := by
  have h := neg_log_prod_poissonProbMeasure ρ r (fun j => (μ (.interval j) : ℝ≥0)) fun j => by
    rcases eq_or_ne (r j) 0 with hr | hr
    · exact Or.inr hr
    · left
      exact_mod_cast hμ j hr
  rw [likelihood, h]
  simp only [NNReal.coe_natCast]

/-- **Maximum-likelihood balanced multiplicities, Eqs. (2)–(3).** `μ` satisfies the balance
constraints (3) outside `T`, has positive likelihood, and minimizes objective (2) among all
multiplicities with these two properties. Equivalently, `μ` is balanced, has positive likelihood
and maximizes the Poisson likelihood `likelihood ρ r` over all balanced multiplicities
(`isMaxLikelihood_iff`).

Source: L. Oesper, A. Ritz, S. J. Aerni, R. Drebin, B. J. Raphael, Reconstructing cancer genomes
from paired-end sequencing data, BMC Bioinformatics 13 (Suppl 6), S10 (2012), Eqs. (2) and (3);
<https://doi.org/10.1186/1471-2105-13-S6-S10>. -/
def IsMaxLikelihood [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι]
    (T : Set (IntervalEnd ι)) (ρ : ι → ℝ≥0) (r : ι → ℕ) (μ : Edge ι κ α → ℕ) : Prop :=
  G.Balanced T μ ∧ PositiveLikelihood ρ r μ ∧
    ∀ ν, G.Balanced T ν → PositiveLikelihood ρ r ν →
      negLogLikelihood ρ r (fun j => μ (.interval j)) ≤
        negLogLikelihood ρ r (fun j => ν (.interval j))

/-- **Minimizing objective (2) is maximizing the likelihood.** `μ` is a maximum-likelihood
balanced multiplicity (Eqs. (2)–(3)) exactly when it is balanced outside `T`, its Poisson
likelihood is positive, and no multiplicity balanced outside `T` has a larger likelihood. -/
theorem isMaxLikelihood_iff [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι]
    {T : Set (IntervalEnd ι)} {ρ : ι → ℝ≥0} {r : ι → ℕ} {μ : Edge ι κ α → ℕ} :
    G.IsMaxLikelihood T ρ r μ ↔ G.Balanced T μ ∧ 0 < likelihood ρ r μ ∧
      ∀ ν, G.Balanced T ν → likelihood ρ r ν ≤ likelihood ρ r μ := by
  have key : ∀ {ν : Edge ι κ α → ℕ}, PositiveLikelihood ρ r μ → PositiveLikelihood ρ r ν →
      (negLogLikelihood ρ r (fun j => (μ (.interval j) : ℝ)) ≤
          negLogLikelihood ρ r (fun j => (ν (.interval j) : ℝ)) ↔
        likelihood ρ r ν ≤ likelihood ρ r μ) := by
    intro ν hμ hν
    have hμ' := neg_log_likelihood hμ
    have hν' := neg_log_likelihood hν
    rw [← Real.log_le_log_iff (positiveLikelihood_iff.1 hν) (positiveLikelihood_iff.1 hμ)]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨hbal, hμ, hmin⟩
    refine ⟨hbal, positiveLikelihood_iff.1 hμ, fun ν hν => ?_⟩
    by_cases hpos : PositiveLikelihood ρ r ν
    · exact (key hμ hpos).1 (hmin ν hν hpos)
    · rw [likelihood_eq_zero_of_not_positiveLikelihood hpos]
      exact (positiveLikelihood_iff.1 hμ).le
  · rintro ⟨hbal, hpos, hmax⟩
    have hμ := positiveLikelihood_iff.2 hpos
    exact ⟨hbal, hμ, fun ν hν hνpos => (key hμ hνpos).2 (hmax ν hν)⟩

/-- **When the counts fit exactly.** A balanced multiplicity whose expected counts equal the read
counts (`ρ_j μ_j = r_j` for every interval) is a maximum-likelihood balanced multiplicity. -/
theorem isMaxLikelihood_of_mul_eq [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι]
    {T : Set (IntervalEnd ι)} {ρ : ι → ℝ≥0} {r : ι → ℕ} {μ : Edge ι κ α → ℕ}
    (hbal : G.Balanced T μ) (hμ : ∀ j, (ρ j : ℝ) * μ (.interval j) = r j) :
    G.IsMaxLikelihood T ρ r μ := by
  refine ⟨hbal, fun j hj => ?_, fun ν _ hν => Finset.sum_le_sum fun j _ => ?_⟩
  · rw [hμ j]
    exact_mod_cast Nat.pos_of_ne_zero hj
  · refine poissonTerm_le_of_mul_eq (Nat.cast_nonneg _) (hμ j) ?_
    by_cases hj : r j = 0
    · exact Or.inr ⟨by exact_mod_cast hj, by positivity⟩
    · exact Or.inl (hν j hj)

end IntervalAdjacencyGraph

end Likelihood

end Domains.Biology.CancerGenomics.AlternatingEulerianTours
