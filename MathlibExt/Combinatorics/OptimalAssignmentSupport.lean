/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SquareAssignment
import Mathlib.Tactic

/-! # The union of optimal assignments and the optimal fractional face -/

@[expose] public section

open Finset Matrix

namespace MathlibExt.Combinatorics.SquareAssignment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Edges used by optimal assignments.**
Index two sides of a finite balanced assignment market by the same type, with decidable
equality. A real matrix $v$ gives the value of each row-column pair. An edge $(i,j)$ belongs
to the optimal edge union if some bijection taking $i$ to $j$ maximizes the total value over
all bijections. The witness can depend on the edge; weights need not be nonnegative.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 17.1, p. 310, defines the union using maximum matchings in the nonnegative square
valuation model of §17.1, p. 299. The predicate here also permits signed values. -/
def optimalEdge (v : Matrix ι ι ℝ) (i j : ι) : Prop :=
  ∃ σ : Equiv.Perm ι, IsMaxOn (permValue v) Set.univ σ ∧ σ i = j

private def obj (v : Matrix ι ι ℝ) : Matrix ι ι ℝ →ₗ[ℝ] ℝ where
  toFun := assignmentValue v
  map_add' X Y := by simp [assignmentValue, mul_add, sum_add_distrib]
  map_smul' c X := by simp [assignmentValue, mul_left_comm, ← mul_sum, smul_eq_mul]

omit [DecidableEq ι] in
private theorem obj_apply (v X : Matrix ι ι ℝ) : obj v X = assignmentValue v X := rfl

omit [Fintype ι] in
private theorem perm_entry (σ : Equiv.Perm ι) (i j : ι) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

-- Each positive Birkhoff coefficient of an optimal fractional point is on an optimal vertex.
private theorem edges_of_optimal {v X : Matrix ι ι ℝ} (ds : X ∈ doublyStochastic ℝ ι)
    (opt : IsMaxOn (assignmentValue v) (doublyStochastic ℝ ι : Set _) X) :
    ∀ i j, 0 < X i j → optimalEdge v i j := by
  classical
  obtain ⟨w, nn, one, dec⟩ := exists_eq_sum_perm_of_mem_doublyStochastic ds
  have val : ∑ σ, w σ * permValue v σ = assignmentValue v X := by
    have := congrArg (obj v) dec
    simpa only [map_sum, map_smul, smul_eq_mul, obj_apply, assignmentValue_permMatrix] using this
  have upper σ : permValue v σ ≤ assignmentValue v X := by
    rw [← assignmentValue_permMatrix]; exact opt permMatrix_mem_doublyStochastic
  have gap : ∑ σ, w σ * (assignmentValue v X - permValue v σ) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, one, val, one_mul, sub_self]
  have tight σ (pos : 0 < w σ) : IsMaxOn (permValue v) Set.univ σ := by
    have e := (sum_eq_zero_iff_of_nonneg (fun τ _ => mul_nonneg (nn τ)
      (sub_nonneg.mpr (upper τ)))).1 gap σ (mem_univ _)
    rw [mul_eq_zero, or_iff_right pos.ne', sub_eq_zero] at e
    exact fun τ _ => (upper τ).trans_eq e
  intro i j pos
  have entry := congrArg (fun B : Matrix ι ι ℝ => B i j) dec
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, perm_entry] at entry
  by_contra no
  have zero σ : w σ * (if σ i = j then 1 else 0) = 0 := by
    split_ifs with edge
    · have wz : w σ = 0 := (le_of_not_gt fun p => no ⟨σ, tight σ p, edge⟩).antisymm (nn σ)
      simp [wz]
    · simp
  simp only [zero, sum_const_zero] at entry
  exact pos.ne' entry.symm

-- The sum of all optimal permutation matrices dominates any feasible matrix on their union.
-- Subtract that matrix; the nonnegative remainder has identical row and column totals.
private theorem optimal_of_edges {v X : Matrix ι ι ℝ} (ds : X ∈ doublyStochastic ℝ ι)
    (supported : ∀ i j, 0 < X i j → optimalEdge v i j) :
    IsMaxOn (assignmentValue v) (doublyStochastic ℝ ι : Set _) X := by
  classical
  obtain ⟨τ, _, opt⟩ := exists_permMatrix_isMaxOn v
  let M := permValue v τ
  have bound {Y : Matrix ι ι ℝ} (hy : Y ∈ doublyStochastic ℝ ι) : assignmentValue v Y ≤ M := by
    exact (opt hy : assignmentValue v Y ≤ assignmentValue v (τ.permMatrix ℝ)).trans_eq
      (assignmentValue_permMatrix v τ)
  let S : Finset (Equiv.Perm ι) := univ.filter (fun σ => IsMaxOn (permValue v) Set.univ σ)
  have top : IsMaxOn (permValue v) Set.univ τ := fun σ _ =>
    (assignmentValue_permMatrix v σ).symm.le.trans (bound (Y := σ.permMatrix ℝ)
      permMatrix_mem_doublyStochastic)
  have has : S.Nonempty := ⟨τ, mem_filter.mpr ⟨mem_univ _, top⟩⟩
  let B := ∑ σ ∈ S, σ.permMatrix ℝ
  have le i j : X i j ≤ B i j := by
    rw [show B i j = ∑ σ ∈ S, σ.permMatrix ℝ i j by simp [B, Matrix.sum_apply]]
    by_cases h : 0 < X i j
    · obtain ⟨σ, hσ, edge⟩ := supported i j h
      have add := single_le_sum (s := S) (f := fun π => π.permMatrix ℝ i j)
        (fun π _ => nonneg_of_mem_doublyStochastic (M := π.permMatrix ℝ)
          permMatrix_mem_doublyStochastic)
        (mem_filter.mpr ⟨mem_univ σ, hσ⟩)
      rw [perm_entry, ite_eq_left edge] at add
      exact (le_one_of_mem_doublyStochastic ds).trans add
    · exact (le_of_not_gt h).trans (sum_nonneg (fun σ _ => by rw [perm_entry]; positivity))
  let c := (S.card : ℝ) - 1
  have hc : 0 ≤ c := sub_nonneg.mpr (by exact_mod_cast card_pos.mpr has)
  have row i : ∑ j, B i j = S.card := by
    simp only [B, Matrix.sum_apply]; rw [sum_comm]
    simp only [fun σ : Equiv.Perm ι => sum_row_of_mem_doublyStochastic
      (permMatrix_mem_doublyStochastic (σ := σ) (R := ℝ)) i, sum_const, nsmul_eq_mul, mul_one]
  have col j : ∑ i, B i j = S.card := by
    simp only [B, Matrix.sum_apply]; rw [sum_comm]
    simp only [fun σ : Equiv.Perm ι => sum_col_of_mem_doublyStochastic
      (permMatrix_mem_doublyStochastic (σ := σ) (R := ℝ)) j, sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨Y, hy, eq⟩ := (exists_mem_doublyStochastic_eq_smul_iff (M := B-X) hc).2
    ⟨fun i j => sub_nonneg.mpr (le i j), fun i => by simp [sum_sub_distrib, row,
      sum_row_of_mem_doublyStochastic ds, c], fun j => by simp [sum_sub_distrib, col,
      sum_col_of_mem_doublyStochastic ds, c]⟩
  have same σ (hσ : σ ∈ S) : permValue v σ = M :=
    (top (Set.mem_univ σ) : permValue v σ ≤ M).antisymm ((mem_filter.mp hσ).2 (Set.mem_univ τ))
  have wb : obj v B = S.card * M := by
    rw [show obj v B = ∑ σ ∈ S, obj v (σ.permMatrix ℝ) by simp only [B, map_sum]]
    change ∑ σ ∈ S, assignmentValue v (σ.permMatrix ℝ) = _
    simp only [assignmentValue_permMatrix]; rw [sum_congr rfl same, sum_const, nsmul_eq_mul]
  have identity := congrArg (obj v) eq
  rw [map_sub, map_smul, wb] at identity
  change S.card * M - assignmentValue v X = c * assignmentValue v Y at identity
  have ineq := mul_le_mul_of_nonneg_left (bound hy) hc
  have lower : M ≤ assignmentValue v X := by
    dsimp [c] at identity ineq; nlinarith only [identity, ineq]
  exact fun Z hz => (bound hz).trans lower

/-- **Support of the optimal fractional assignment face.**
For a real valuation matrix on two copies of a finite index type with decidable equality,
let $X$ be a nonnegative square matrix whose row sums and column sums are all one. Its total
value is $\sum_{ij}v_{ij}X_{ij}$. It maximizes this total among all such matrices exactly when
every positive entry is an edge of some maximizing bijection. Different entries may have
different witnesses. Equivalently the optimal face consists of the doubly stochastic points
vanishing outside the union of optimal integral assignments.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 17.1, p. 310, asks about perfect matchings in the optimal edge union in the setting
of §17.1. The fractional face equivalence for arbitrary real valuations is proved here. -/
theorem fractional_optimal_iff_support (v : Matrix ι ι ℝ) {X : Matrix ι ι ℝ}
    (hX : X ∈ doublyStochastic ℝ ι) :
    IsMaxOn (assignmentValue v) (doublyStochastic ℝ ι : Set _) X ↔
      ∀ i j, 0 < X i j → optimalEdge v i j :=
  ⟨edges_of_optimal hX, optimal_of_edges hX⟩

omit [DecidableEq ι] in
/-- **Every perfect matching in the optimal edge union is optimal.**
For a real valuation matrix on a finite balanced complete bipartite market (the same index
type on both sides), an assignment is a bijection $\sigma$, of value
$\sum_i v_{i,\sigma(i)}$. It has maximum value if and only if each pair $(i,\sigma(i))$
appears in at least one maximum-value bijection. The assertion does not require all its pairs
to have a single common witness in advance.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 17.1, p. 310, asks for sufficiency in the nonnegative square market of §17.1. The
proof, the converse, and the formulation allowing signed entries are supplied here. -/
theorem optimal_perm_iff_edges (v : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    IsMaxOn (permValue v) Set.univ σ ↔ ∀ i, optimalEdge v i (σ i) := by
  classical
  refine ⟨fun h i => ⟨σ, h, rfl⟩, fun h => ?_⟩
  have H := optimal_of_edges (v := v) (X := σ.permMatrix ℝ) permMatrix_mem_doublyStochastic
    (fun i j hp => by
      by_cases e : σ i = j
      · exact e ▸ h i
      · simp [e] at hp)
  intro τ _
  change permValue v τ ≤ permValue v σ
  rw [← assignmentValue_permMatrix, ← assignmentValue_permMatrix]
  exact H permMatrix_mem_doublyStochastic

omit [DecidableEq ι] in
/-- **An optimal edge must extend to a perfect matching of tight edges.**
Consider two copies of a finite index type with real valuations $v_{ij}$ and real potentials
$u_i,p_j$ satisfying $v_{ij}\le u_i+p_j$ everywhere. Assume at least one perfect assignment
attains equality on each of its pairs. Then $(a,b)$ belongs to some maximum-value assignment
if and only if it extends to an entire bijection of tight pairs: some $\sigma$ sends $a$ to
$b$ and $v_{i,\sigma(i)}=u_i+p_{\sigma(i)}$ for every $i$. Testing only the inequality at
$(a,b)$ for equality is not the extension condition.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§17.2, Lemma 17.2.2 and its proof and Corollary 17.2.3, p. 301 (not read; unverified), prove
for nonnegative values and a minimum nonnegative cover that a perfect matching has maximum
weight exactly when all its pairs are tight; §17.1, Theorem 17.1.1 and proof, pp. 299–300,
supply the minimum cover with a tight perfect matching. Exercise 17.1, p. 310, concerns the
union of maximum matchings. The version for signed values and arbitrary real potentials with
a tight witness, and its per-edge form, are derived here. -/
theorem optimalEdge_iff_tight_extension (v : Matrix ι ι ℝ) (u p : ι → ℝ)
    (cover : ∀ i j, v i j ≤ u i + p j) (cert : ∃ τ : Equiv.Perm ι, ∀ i, v i (τ i) = u i + p (τ i))
    (a b : ι) : optimalEdge v a b ↔
      ∃ σ : Equiv.Perm ι, σ a = b ∧ ∀ i, v i (σ i) = u i + p (σ i) := by
  obtain ⟨τ, hτ⟩ := cert
  let total := (∑ i, u i) + ∑ j, p j
  have price (σ : Equiv.Perm ι) : ∑ i, (u i + p (σ i)) = total := by
    rw [sum_add_distrib, Equiv.sum_comp]
  have upper (σ : Equiv.Perm ι) : permValue v σ ≤ total :=
    (sum_le_sum (fun i _ => cover i (σ i))).trans_eq (price σ)
  have eq (σ : Equiv.Perm ι) : permValue v σ = total ↔ ∀ i, v i (σ i) = u i + p (σ i) := by
    rw [← price σ, permValue, sum_eq_sum_iff_of_le (fun i _ => cover i (σ i))]; simp
  constructor
  · rintro ⟨σ, hσ, ab⟩
    refine ⟨σ, ab, (eq σ).1 ((upper σ).antisymm ?_)⟩
    exact ((eq τ).2 hτ).symm.le.trans (hσ (Set.mem_univ τ))
  · rintro ⟨σ, ab, hσ⟩
    exact ⟨σ, fun π _ => (upper π).trans_eq ((eq σ).2 hσ).symm, ab⟩

end MathlibExt.Combinatorics.SquareAssignment
