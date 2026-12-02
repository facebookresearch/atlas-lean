/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Probability.Statistics.PCA

/-!
# Weighted topological overlap

On a finite vertex type, let `A` be a symmetric real matrix with zero diagonal and entries
in `[0,1]`. The entry `(A * A) i j` sums products, not counts: only common neighbors of
positive weight contribute. For distinct vertices the topological overlap adds their direct
weight and divides by their smaller weighted degree plus one minus the direct weight.
The diagonal convention is one, including for an isolated vertex.

For nonconstant profiles on the same `n + 2` observations and a real power `β ≥ 1`, the
unsigned empirical adjacency uses the absolute centered Pearson correlation to the power `β`
off the diagonal and zero on it. Increasing the power suppresses a strictly weaker positive
correlation magnitude *relative* to a stronger one; it need not increase either weight.

## References

* B. Zhang and S. Horvath, *A general framework for weighted gene co-expression network
  analysis* (2005), pp. 4–5, 7: absolute Pearson similarity, the power adjacency (3), and
  the extension of topological overlap (4) to real weights in `[0,1]`,
  <https://doi.org/10.2202/1544-6115.1128>.
* K. L. Childs, R. M. Davidson and C. R. Buell, *Gene coexpression network analysis as a
  source of functional annotation for rice genes* (2011), Materials and Methods,
  <https://doi.org/10.1371/journal.pone.0022196> (unsigned soft thresholding).
* A. M. Yip and S. Horvath, *Gene network interconnectedness and the generalized topological
  overlap measure* (2007), Methods, equation (7), <https://doi.org/10.1186/1471-2105-8-22>
  (ordinary unweighted topological overlap and its diagonal convention).
-/

@[expose] public section

namespace WeightedTopologicalOverlap

open Finset Matrix

variable {V : Type*}

/-- The graph hypotheses on a real weight matrix: symmetry, zero diagonal and unit-interval
entries. This predicate does not assume a formula or bound for overlap. -/
structure IsWeightMatrix (A : Matrix V V ℝ) : Prop where
  symm : A.IsSymm
  diag (i : V) : A i i = 0
  weight (i j : V) : A i j ∈ Set.Icc 0 1

section FiniteGraph

variable [Fintype V]

/-- Sum of the incident weights in row `i` of a finite real matrix. -/
noncomputable def connectivity (A : Matrix V V ℝ) (i : V) : ℝ := ∑ u, A i u

/-- For a finite real matrix `A`, the overlap is one on the diagonal. For `i ≠ j` it is
`((A * A) i j + A i j) / (min (connectivity A i) (connectivity A j) + 1 - A i j)`.
For symmetric loopless weights in `[0,1]` this denominator is at least one; outside these
hypotheses the formula still uses real division, so a zero denominator gives zero. -/
noncomputable def overlap [DecidableEq V] (A : Matrix V V ℝ) (i j : V) : ℝ :=
  if i = j then 1 else
    ((A * A) i j + A i j) / (min (connectivity A i) (connectivity A j) + 1 - A i j)

variable {A : Matrix V V ℝ}

/-- In a finite loopless real matrix, deleting both endpoints does not change the sum of
products giving a matrix-square entry, even when the endpoints coincide. -/
theorem square_eq_sum_off_endpoints [DecidableEq V] (h : ∀ u, A u u = 0) (i j : V) :
    (A * A) i j = ∑ u ∈ univ.filter (fun u => u ≠ i ∧ u ≠ j), A i u * A u j := by
  rw [Matrix.mul_apply]
  apply (sum_filter_of_ne _).symm
  intro u _ hu
  exact ⟨fun e => hu (by subst u; simp [h]), fun e => hu (by subst u; simp [h])⟩

/-- For a finite nonnegative real matrix the matrix-square entry is the sum of the two-edge
products over exactly the intermediates having positive incoming and outgoing weights. -/
theorem square_eq_sum_positive (h : ∀ u v, 0 ≤ A u v) (i j : V) :
    (A * A) i j = ∑ u ∈ univ.filter (fun u => 0 < A i u ∧ 0 < A u j), A i u * A u j := by
  rw [Matrix.mul_apply]
  apply (sum_filter_of_ne _).symm
  intro u _ hu
  exact ⟨lt_of_le_of_ne (h i u) fun e => hu (by rw [← e, zero_mul]),
    lt_of_le_of_ne (h u j) fun e => hu (by rw [← e, mul_zero])⟩

private theorem square_symm (h : A.IsSymm) : (A * A).IsSymm := by
  change (A * A)ᵀ = A * A
  rw [transpose_mul, h.eq]

private theorem square_le_row_sub (h : IsWeightMatrix A) (i j : V) :
    (A * A) i j ≤ connectivity A i - A i j := by
  classical
  have remove := univ.sum_erase_add (fun u => A i u * A u j) (mem_univ j)
  rw [h.diag, mul_zero, add_zero] at remove
  rw [Matrix.mul_apply, ← remove, le_sub_iff_add_le, connectivity,
    ← univ.sum_erase_add (A i) (mem_univ j)]
  exact add_le_add (sum_le_sum fun u _ =>
    mul_le_of_le_one_right (h.weight i u).1 (h.weight u j).2) le_rfl

/-- For a finite symmetric loopless real matrix in `[0,1]`, the shared two-edge weight is
at most the smaller of the two row sums after deducting their direct weight. -/
theorem square_le_min_sub (h : IsWeightMatrix A) (i j : V) :
    (A * A) i j ≤ min (connectivity A i - A i j) (connectivity A j - A i j) := by
  refine le_min (square_le_row_sub h i j) ?_
  simpa only [(square_symm h.symm).apply i j, h.symm.apply i j] using square_le_row_sub h j i

/-- For any two vertices of a finite symmetric nonnegative real matrix, the denominator
used off the diagonal is at least one, including when both vertices are isolated. -/
theorem one_le_denominator (hs : A.IsSymm) (hn : ∀ u v, 0 ≤ A u v) (i j : V) :
    1 ≤ min (connectivity A i) (connectivity A j) + 1 - A i j := by
  have row (u v : V) : A u v ≤ connectivity A u :=
    single_le_sum (fun w _ => hn u w) (mem_univ v)
  have := le_min (row i j) ((hs.apply i j).symm ▸ row j i : A i j ≤ connectivity A j)
  linarith

variable [DecidableEq V]

/-- The diagonal convention for topological overlap on a finite real matrix is one,
independently of its diagonal weights. -/
@[simp] theorem overlap_self (A : Matrix V V ℝ) (i : V) : overlap A i i = 1 := by
  simp [overlap]

/-- The topological-overlap formula is symmetric on any finite symmetric real matrix. -/
theorem overlap_comm (h : A.IsSymm) (i j : V) : overlap A i j = overlap A j i := by
  by_cases e : i = j
  · subst j; rfl
  · simp only [overlap, ite_eq_right e, ite_eq_right (Ne.symm e), (square_symm h).apply i j,
      h.apply i j, min_comm (connectivity A j)]

omit [DecidableEq V] in
private theorem square_nonneg (hn : ∀ u v, 0 ≤ A u v) (i j : V) : 0 ≤ (A * A) i j := by
  rw [Matrix.mul_apply]
  exact sum_nonneg fun u _ => mul_nonneg (hn i u) (hn u j)

/-- Every topological overlap of a finite symmetric loopless real matrix with entries in
`[0,1]` lies in the closed interval `[0,1]`. -/
theorem overlap_mem_Icc (h : IsWeightMatrix A) (i j : V) : overlap A i j ∈ Set.Icc 0 1 := by
  by_cases e : i = j
  · subst j; simp
  rw [overlap, ite_eq_right e]
  have hn := fun u v => (h.weight u v).1
  have hd := one_le_denominator h.symm hn i j
  have hp := lt_of_lt_of_le zero_lt_one hd
  refine ⟨div_nonneg (add_nonneg (square_nonneg hn i j) (hn i j)) hp.le,
    (div_le_one hp).2 ?_⟩
  have bound := square_le_min_sub h i j
  rw [min_sub_sub_right] at bound
  linarith [(h.weight i j).2]

/-- For distinct vertices of a finite symmetric nonnegative real matrix, topological overlap
vanishes exactly when the direct weight is zero and no two positive steps join the pair.
No unit upper bound on the weights is needed for this zero test. -/
theorem overlap_eq_zero_iff (hs : A.IsSymm) (hn : ∀ u v, 0 ≤ A u v) {i j : V} (e : i ≠ j) :
    overlap A i j = 0 ↔ A i j = 0 ∧ ¬ ∃ u, 0 < A i u ∧ 0 < A u j := by
  have hd := lt_of_lt_of_le zero_lt_one (one_le_denominator hs hn i j)
  rw [overlap, ite_eq_right e, div_eq_zero_iff, or_iff_left hd.ne',
    add_eq_zero_iff_of_nonneg (square_nonneg hn i j) (hn i j), Matrix.mul_apply,
    sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (hn i u) (hn u j)]
  simp only [mem_univ, forall_const]
  constructor
  · rintro ⟨hz, ha⟩
    exact ⟨ha, fun ⟨u, h₁, h₂⟩ => (mul_pos h₁ h₂).ne' (hz u)⟩
  · rintro ⟨ha, hno⟩
    refine ⟨fun u => ?_, ha⟩
    by_contra hne
    rcases mul_ne_zero_iff.mp hne with ⟨h₁, h₂⟩
    exact hno ⟨u, (hn i u).lt_of_ne h₁.symm, (hn u j).lt_of_ne h₂.symm⟩

/-- For distinct vertices `i,j` of a finite simple graph, let `c` be their number of common
neighbors and `e` their adjacency indicator (one for an edge, zero otherwise). Their binary
topological overlap is `(c + e) / (min (deg i) (deg j) + 1 - e)`, with real division. -/
theorem overlap_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V} (e : i ≠ j) :
    overlap (G.adjMatrix ℝ) i j =
      ((Fintype.card (G.commonNeighbors i j) : ℝ) + (if G.Adj i j then 1 else 0)) /
        (min (G.degree i : ℝ) (G.degree j : ℝ) + 1 - (if G.Adj i j then 1 else 0)) := by
  have degree (v : V) : connectivity (G.adjMatrix ℝ) v = G.degree v := by
    simp [connectivity, sum_boole, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  have common : (G.neighborFinset i).filter (fun u => G.Adj u j) =
      (G.commonNeighbors i j).toFinset := by
    ext u
    simp [SimpleGraph.mem_commonNeighbors, G.adj_comm j u]
  rw [overlap, ite_eq_right e, degree, degree, G.adjMatrix_mul_apply]
  simp only [SimpleGraph.adjMatrix_apply, sum_boole, common, Set.toFinset_card]

end FiniteGraph

section Profiles

open MathlibExt.Probability.Statistics.PCA (center)

/-- A nonconstant real profile on `n + 2` observations (so at least two samples).
The two different observations are witnessed by their values, not postulated variances. -/
abbrev Profile (n : ℕ) := {x : Fin (n + 2) → ℝ // ∃ s t, x s ≠ x t}

variable {n : ℕ}

/-- Center a nonconstant profile on `n + 2` observations as a single data column,
using the arithmetic sample mean. -/
noncomputable def Profile.centered (x : Profile n) (s : Fin (n + 2)) : ℝ :=
  center (Matrix.of fun t (_ : Fin 1) => x.val t) s 0

/-- A nonconstant profile on `n + 2` observations has strictly positive centered sum of squares. -/
theorem Profile.centered_energy_pos (x : Profile n) : 0 < ∑ s, x.centered s ^ 2 := by
  apply sum_pos' (fun s _ => sq_nonneg _)
  obtain ⟨s, t, h⟩ := x.property
  have hn : x.centered s ≠ 0 ∨ x.centered t ≠ 0 := by
    by_contra! he
    simp only [Profile.centered, center, Matrix.of_apply, sub_eq_zero] at he
    exact h (he.1.trans he.2.symm)
  rcases hn with hs | ht
  · exact ⟨s, mem_univ _, sq_pos_of_ne_zero hs⟩
  · exact ⟨t, mem_univ _, sq_pos_of_ne_zero ht⟩

/-- Empirical Pearson coefficient of two nonconstant profiles on the same `n + 2` observations:
the centered cross sum divided by the square root of the product of centered sums of squares.
Both the population and sample covariance normalizers cancel in this quotient. -/
noncomputable def Profile.pearson (x y : Profile n) : ℝ :=
  (∑ s, x.centered s * y.centered s) /
    Real.sqrt ((∑ s, x.centered s ^ 2) * ∑ s, y.centered s ^ 2)

private theorem pearson_comm (x y : Profile n) : x.pearson y = y.pearson x := by
  simp only [Profile.pearson, mul_comm]

private theorem abs_pearson_le_one (x y : Profile n) : |x.pearson y| ≤ 1 := by
  have hd := Real.sqrt_pos.2 (mul_pos x.centered_energy_pos y.centered_energy_pos)
  rw [Profile.pearson, abs_div, abs_of_pos hd, div_le_one hd]
  exact Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq univ x.centered y.centered)

variable [DecidableEq V]

/-- For vertex profiles nonconstant on the same `n + 2` observations, the unsigned adjacency
is zero on the diagonal and `|(x i).pearson (x j)| ^ β` off the diagonal. The definition
accepts any real power; the soft-threshold model uses `β ≥ 1`. -/
noncomputable def adjacency (x : V → Profile n) (β : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if i = j then 0 else |(x i).pearson (x j)| ^ β

/-- For profiles nonconstant on the same `n + 2` observations and real `β ≥ 1`, the unsigned
empirical adjacency is symmetric, is loopless and has entries in `[0,1]`. -/
theorem adjacency_isWeightMatrix (x : V → Profile n) {β : ℝ} (hβ : 1 ≤ β) :
    IsWeightMatrix (adjacency x β) where
  symm := by
    ext i j
    simp only [Matrix.transpose_apply, adjacency, Matrix.of_apply, @eq_comm V j i,
      pearson_comm (x j) (x i)]
  diag i := by simp [adjacency]
  weight i j := by
    by_cases e : i = j
    · subst j; simp [adjacency]
    · simp only [adjacency, Matrix.of_apply, ite_eq_right e]
      exact ⟨Real.rpow_nonneg (abs_nonneg _) _,
        Real.rpow_le_one (abs_nonneg _) (abs_pearson_le_one _ _) (zero_le_one.trans hβ)⟩

/-- For nonconstant profiles on the same `n + 2` observations and real `β ≥ 1`, a powered
edge is positive exactly between distinct vertices with nonzero empirical Pearson coefficient. -/
theorem adjacency_pos_iff (x : V → Profile n) {β : ℝ} (hβ : 1 ≤ β) (i j : V) :
    0 < adjacency x β i j ↔ i ≠ j ∧ (x i).pearson (x j) ≠ 0 := by
  by_cases e : i = j
  · subst j; simp [adjacency]
  rw [adjacency, Matrix.of_apply, ite_eq_right e, and_iff_right e]
  constructor
  · rintro hp hz
    rw [hz, abs_zero, Real.zero_rpow (ne_of_gt (zero_lt_one.trans_le hβ))] at hp
    exact lt_irrefl _ hp
  · exact fun hn => Real.rpow_pos_of_pos (abs_pos.mpr hn) _

/-- For a finite vertex type with nonconstant profiles on the same `n + 2` observations and
real `β ≥ 1`, every empirical topological overlap is in `[0,1]`. For distinct vertices it is
zero exactly when their Pearson coefficient vanishes and no third distinct vertex has nonzero
Pearson coefficients with both endpoints. -/
theorem empirical_overlap_spec [Fintype V] (x : V → Profile n) {β : ℝ} (hβ : 1 ≤ β) (i j : V) :
    overlap (adjacency x β) i j ∈ Set.Icc 0 1 ∧ (i ≠ j →
      (overlap (adjacency x β) i j = 0 ↔ (x i).pearson (x j) = 0 ∧
        ¬ ∃ u, i ≠ u ∧ (x i).pearson (x u) ≠ 0 ∧ u ≠ j ∧ (x u).pearson (x j) ≠ 0)) := by
  have h := adjacency_isWeightMatrix x hβ
  refine ⟨overlap_mem_Icc h i j, fun e => ?_⟩
  rw [overlap_eq_zero_iff h.symm (fun u v => (h.weight u v).1) e]
  have hz : adjacency x β i j = 0 ↔ (x i).pearson (x j) = 0 := by
    have ha := (h.weight i j).1
    simpa [not_lt, le_antisymm_iff, ha, e] using not_congr (adjacency_pos_iff x hβ i j)
  simp only [hz, adjacency_pos_iff x hβ, and_assoc]

/-- For two off-diagonal pairs of nonconstant profiles on the same `n + 2` observations,
with nonzero comparison correlation, the comparison adjacency is strictly positive. The ratio
of the unsigned adjacencies is the ratio of the correlation magnitudes raised to their common
real power. In particular this holds for model powers `β ≥ 1`. -/
theorem adjacency_ratio (x : V → Profile n) (β : ℝ) {i j k l : V} (hij : i ≠ j) (hkl : k ≠ l)
    (hn : (x k).pearson (x l) ≠ 0) :
    0 < adjacency x β k l ∧ adjacency x β i j / adjacency x β k l =
      (|(x i).pearson (x j)| / |(x k).pearson (x l)|) ^ β := by
  simp only [adjacency, Matrix.of_apply, ite_eq_right hij, ite_eq_right hkl]
  exact ⟨Real.rpow_pos_of_pos (abs_pos.mpr hn) β,
    (Real.div_rpow (abs_nonneg _) (abs_nonneg _) β).symm⟩

/-- For two off-diagonal pairs of nonconstant profiles on the same `n + 2` observations,
if their empirical Pearson magnitudes satisfy `0 < |rᵢⱼ| < |rₖₗ|`, the ratio of their unsigned
adjacencies strictly decreases as the real power increases, in particular for powers `β ≥ 1`. -/
theorem strictAnti_adjacency_ratio (x : V → Profile n) {i j k l : V} (hij : i ≠ j) (hkl : k ≠ l)
    (hp : 0 < |(x i).pearson (x j)|) (hlt : |(x i).pearson (x j)| < |(x k).pearson (x l)|) :
    StrictAnti (fun β : ℝ => adjacency x β i j / adjacency x β k l) := by
  have hv := hp.trans hlt
  have ratio := adjacency_ratio x (i := i) (j := j) (k := k) (l := l)
  intro a b hab
  change adjacency x b i j / adjacency x b k l < adjacency x a i j / adjacency x a k l
  rw [(ratio b hij hkl (abs_pos.mp hv)).2, (ratio a hij hkl (abs_pos.mp hv)).2]
  exact Real.strictAnti_rpow_of_base_lt_one (div_pos hp hv) ((div_lt_one hv).2 hlt) hab

end Profiles

end WeightedTopologicalOverlap
