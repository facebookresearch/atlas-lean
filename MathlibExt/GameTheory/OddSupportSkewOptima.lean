/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SymmetricZeroSumGame
import MathlibExt.Analysis.Convex.LinearProgrammingFiniteIndices
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Support of a unique optimum in a skew-symmetric game -/

public section

open Convexity Matrix Finset

namespace MathlibExt.GameTheory

variable {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ} {p : StdSimplex ℝ ι}

-- Normalizing any nonzero vector in the solution cone must give the unique optimum.
private theorem eq_total_smul_of_unique (hp : IsSymmetricZeroSumSolution P p)
    (hu : ∀ q, IsSymmetricZeroSumSolution P q → q = p) {x : ι → ℝ}
    (hx : 0 ≤ x) (hPx : 0 ≤ P *ᵥ x) : x = (∑ i, x i) • (p.weights : ι → ℝ) := by
  classical
  let s := ∑ i, x i
  have hs : 0 ≤ s := sum_nonneg fun i _ => hx i
  rcases hs.eq_or_lt with he | hs
  · have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => hx i)).1 he.symm
    funext i
    change x i = s * p.weights i
    rw [← he, zero_mul]
    exact hz i (mem_univ i)
  · let w := s⁻¹ • x
    have hsum : ∑ i, w i = 1 := by
      simp only [w, Pi.smul_apply, smul_eq_mul, ← mul_sum]
      exact inv_mul_cancel₀ hs.ne'
    let q : StdSimplex ℝ ι := ⟨Finsupp.equivFunOnFinite.symm w,
      fun i => by simpa [w] using mul_nonneg (inv_nonneg.mpr hs.le) (hx i),
      by simpa [Finsupp.sum_fintype] using hsum⟩
    have hq : (q.weights : ι → ℝ) = w := by simp [q]
    have eq : q = p := hu q ⟨hp.1, by
      rw [hq, show w = s⁻¹ • x from rfl, mulVec_smul]
      exact fun i => mul_nonneg (inv_nonneg.mpr hs.le) (hPx i)⟩
    rw [← eq, hq]
    change x = s • s⁻¹ • x
    simp [smul_smul, hs.ne']

/-- **Strict slack on unused actions.** Let $P$ be a real skew-symmetric payoff matrix on a
finite common action set. The row player pays the column player. A mixed strategy $p$ assigns
nonnegative weights summing to $1$; optimality means $Pp\ge 0$ entrywise, so the column
player receives at least zero against each row. If every optimal strategy equals $p$ and $p$
is itself optimal,
then $(Pp)_i>0$ for every action $i$ with $p_i=0$.

Source: Florian Brandl, [arXiv:1611.06845v3](https://arxiv.org/pdf/1611.06845v3),
10 July 2017, Lemma 1 (p. 5) as applied in Lemma 2 (p. 6). This is the symmetric zero-sum
specialization, with the matrix sign reversed from Brandl's row-payoff convention. -/
theorem IsSymmetricZeroSumSolution.strict_off_support_of_unique
    (hp : IsSymmetricZeroSumSolution P p)
    (hu : ∀ q, IsSymmetricZeroSumSolution P q → q = p) {i : ι} (hi : p.weights i = 0) :
    0 < (P *ᵥ p.weights) i := by
  classical
  let e : ι → ℝ := Pi.single i 1
  have he : 0 ≤ e := by intro j; by_cases h : j = i <;> simp [e, h]
  -- Maximize the unused coordinate on the unnormalized solution cone. Its upper bound is zero.
  obtain ⟨_, y, _, _, hy, hdual, _⟩ :=
    Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype (-P) 0 e
      ⟨0, fun _ => le_rfl, by simp⟩ ⟨0, by
        intro x hx hPx
        have hPx' : 0 ≤ P *ᵥ x := fun j => by simpa [neg_mulVec] using hPx j
        have hxi := congrFun (eq_total_smul_of_unique hp hu hx hPx') i
        simpa [e, hi] using hxi.le⟩
  rw [transpose_neg, hp.1, neg_neg] at hdual
  have hPy : 0 ≤ P *ᵥ y := fun j => (he j).trans (hdual j)
  have hpos : 0 < (P *ᵥ y) i := lt_of_lt_of_le (by simp [e]) (hdual i)
  have eq := congrArg P.mulVec (eq_total_smul_of_unique hp hu hy hPy)
  rw [eq, mulVec_smul] at hpos
  exact pos_of_mul_pos_right hpos (sum_nonneg fun j _ => hy j)

-- On a finite set, increasing the common multiplier absorbs a perturbation at every
-- positive coordinate. At a zero coordinate the perturbation itself must be nonnegative.
private theorem exists_scale {J : Type*} [Finite J] (u v : J → ℝ) (hu : 0 ≤ u)
    (hv : ∀ i, u i = 0 → 0 ≤ v i) :
    ∃ b : ℝ, ∀ c ≥ b, 0 ≤ c • u + v := by
  obtain ⟨b, hb⟩ := (Set.finite_range (fun i => -v i / u i)).bddAbove
  refine ⟨b, fun c hc i => ?_⟩
  change 0 ≤ c * u i + v i
  rcases (hu i).eq_or_lt with h | h
  · simpa [← h] using hv i h.symm
  · have := (div_le_iff₀ h).mp ((hb (Set.mem_range_self i)).trans hc)
    linarith

-- A null vector of the principal submatrix, extended by zero to every action outside T.
private theorem exists_local_null_vector (hP : Pᵀ = -P) (T : Finset ι) (ht : Odd T.card) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ (∀ i ∉ T, v i = 0) ∧ ∀ i ∈ T, (P *ᵥ v) i = 0 := by
  classical
  let K := P.submatrix ((↑) : T → ι) ((↑) : T → ι)
  have hK : Kᵀ = -K := by
    change (P.submatrix _ _)ᵀ = _
    rw [transpose_submatrix, hP]
    rfl
  have hodd : Odd (Fintype.card T) := by simpa using ht
  have hd := K.det_transpose
  rw [hK, det_neg, hodd.neg_one_pow] at hd
  obtain ⟨w, hw, hKw⟩ := (exists_mulVec_eq_zero_iff (M := K)).2 (by linarith)
  let v (i : ι) := if h : i ∈ T then w ⟨i, h⟩ else 0
  have hin (i : T) : v i = w i := by simp [v, i.property]
  have hout (i) (hi : i ∉ T) : v i = 0 := by simp [v, hi]
  refine ⟨v, fun h => hw (funext fun i => (hin i).symm.trans (congrFun h i)), hout, ?_⟩
  intro i hi
  change ∑ j, P i j * v j = 0
  rw [← sum_subset (subset_univ T) (fun j _ hj => by rw [hout j hj, mul_zero]),
    ← sum_coe_sort T]
  simp only [hin]
  exact congrFun hKw ⟨i, hi⟩

/-- **Odd support of a unique optimal strategy.** Consider a finite symmetric zero-sum game
whose real matrix $P$ satisfies $P^T=-P$, with row paying column. A mixed strategy $p$ gives
each common action a nonnegative weight and has total weight $1$. It is optimal when
$Pp\ge 0$ coordinatewise: the column player receives at least zero against every row. If $p$
is the unique optimal mixed strategy, the number of actions with $p_i>0$ is odd. This does
not require positive weight on every action or any distribution on payoff matrices.

Source: Florian Brandl, [arXiv:1611.06845v3](https://arxiv.org/pdf/1611.06845v3),
10 July 2017, §4, Lemma 2, p. 6; published in *Games and Economic Behavior* 104 (2017),
674–680. Here $P$ records payments to the column player rather than to the row player. -/
theorem IsSymmetricZeroSumSolution.odd_support_of_unique (hp : IsSymmetricZeroSumSolution P p)
    (hu : ∀ q, IsSymmetricZeroSumSolution P q → q = p) : Odd p.weights.support.card := by
  classical
  by_contra hn
  have heven : Even p.weights.support.card := Nat.not_odd_iff_even.mp hn
  have hne : p.weights ≠ 0 := by
    intro h
    simpa [h] using p.total_of_fintype
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  let T := p.weights.support.erase i
  have hodd : Odd T.card := by
    rw [show T = p.weights.support.erase i from rfl, card_erase_of_mem hi]
    obtain ⟨k, hk⟩ := heven
    have hpos := card_pos.mpr ⟨i, hi⟩
    exact ⟨k - 1, by omega⟩
  obtain ⟨d, hd, hout, hzero⟩ := exists_local_null_vector hp.1 T hodd
  -- The deleted row is the only supported row whose perturbation payoff might have either sign.
  obtain ⟨v, hv, hvout, hvzero, hvi⟩ : ∃ v : ι → ℝ, v ≠ 0 ∧ (∀ j ∉ T, v j = 0) ∧
      (∀ j ∈ T, (P *ᵥ v) j = 0) ∧ 0 ≤ (P *ᵥ v) i := by
    rcases le_total 0 ((P *ᵥ d) i) with h | h
    · exact ⟨d, hd, hout, hzero, h⟩
    · exact ⟨-d, neg_ne_zero.mpr hd, fun j hj => by simp [hout j hj],
        fun j hj => by simp [mulVec_neg, hzero j hj], by simpa [mulVec_neg] using h⟩
  have hweight (j) (hj : p.weights j = 0) : 0 ≤ v j := by
    rw [hvout j (fun hm => Finsupp.mem_support_iff.mp (mem_of_mem_erase hm) hj)]
  have hpay (j) (hj : (P *ᵥ p.weights) j = 0) : 0 ≤ (P *ᵥ v) j := by
    by_cases hji : j = i
    · exact hji ▸ hvi
    · have hmem : j ∈ p.weights.support := Finsupp.mem_support_iff.mpr fun h =>
        (hp.strict_off_support_of_unique hu h).ne' hj
      exact (hvzero j (mem_erase.mpr ⟨hji, hmem⟩)).ge
  obtain ⟨a, ha⟩ := exists_scale _ _ p.weights_nonneg hweight
  obtain ⟨b, hb⟩ := exists_scale _ _ hp.2 hpay
  let c := max a b
  let x := c • (p.weights : ι → ℝ) + v
  have hx : 0 ≤ x := ha c (le_max_left _ _)
  have hPx : 0 ≤ P *ᵥ x := by simpa [x, mulVec_add, mulVec_smul] using hb c (le_max_right _ _)
  have eq := eq_total_smul_of_unique hp hu hx hPx
  have hpi : p.weights i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hci : c = ∑ j, x j := by
    apply mul_right_cancel₀ hpi
    simpa [x, hvout i (notMem_erase i _)] using congrFun eq i
  apply hv
  funext j
  have hj := congrFun eq j
  rw [← hci] at hj
  change c * p.weights j + v j = c * p.weights j at hj
  exact add_eq_left.mp hj

end MathlibExt.GameTheory
