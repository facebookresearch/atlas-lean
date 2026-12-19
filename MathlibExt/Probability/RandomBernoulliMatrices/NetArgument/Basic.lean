/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Distance
import Mathlib.Algebra.Order.Star.Real

/-!
# Auxiliary lemmas for the net argument

General facts used in the net argument of the proof of Theorem A (Section 5 of the paper):

* the Lévy concentration function is invariant under permutations of the coefficients;
* at a positive threshold `θ = 𝒯_p(x, L)` one has `L θ ≤ levyConc p x θ`;
* moving the center of a small ball costs the distance in the radius;
* the image of a vector under `boolMat w + constMat s`, coordinatewise and in norm;
* the first `m` columns of an `(m + 1) × (m + 1)` Boolean matrix, transposed, are Bernoulli;
* `√n rⁿ → 0` for `0 ≤ r < 1`, in the explicit form used to choose `n₀`.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset Matrix

section Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Permuting the coefficients does not change the random sum in distribution: the sum with
coefficients `x ∘ σ` at `v` is the sum with coefficients `x` at `v ∘ σ⁻¹`. -/
private theorem bsum_comp_perm (x : ι → ℝ) (σ : Equiv.Perm ι) (v : ι → Bool) :
    bsum (x ∘ σ) v = bsum x (v ∘ σ.symm) := by
  unfold bsum
  rw [← Equiv.sum_comp σ (fun i => if (v ∘ σ.symm) i then x i else 0)]
  simp

/-- The Lévy concentration function is invariant under permutations of the coefficients. -/
theorem levyConc_comp_perm (p : ℝ) (x : ι → ℝ) (σ : Equiv.Perm ι) (t : ℝ) :
    levyConc p (x ∘ σ) t = levyConc p x t := by
  unfold levyConc
  congr 1
  ext c
  unfold smallBall
  have hset : {v : ι → Bool | |bsum (x ∘ σ) v - c| ≤ t} =
      {v | v ∘ σ.symm.toEmbedding ∈ {v : ι → Bool | |bsum x v - c| ≤ t}} := by
    ext v
    simp [bsum_comp_perm]
  rw [hset]
  exact wProb_comp_embedding _ _ _

/-- For `p ∈ [0, 1]`, `L ≥ 0` and a positive threshold `θ = 𝒯_p(x, L)`, the concentration at
scale `θ` is at least `L θ`. -/
theorem mul_threshold_le_levyConc {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (hpos : 0 < threshold p x L) :
    L * threshold p x L ≤ levyConc p x (threshold p x L) := by
  set S : Set ℝ := {t : ℝ | t ∈ Set.Ioc 0 1 ∧ L * t < levyConc p x t} with hS
  have hthr : threshold p x L = sSup S := rfl
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [hthr, h, Real.sSup_empty] at hpos
    exact lt_irrefl 0 hpos
  have hbdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  rcases hL.eq_or_lt with hL0 | hL0
  · rw [← hL0, zero_mul]
    exact levyConc_nonneg hp₀ hp₁ x _
  by_contra hcon
  push Not at hcon
  have hlt : levyConc p x (threshold p x L) / L < sSup S := by
    rw [← hthr, div_lt_iff₀ hL0, mul_comm]
    exact hcon
  obtain ⟨t, htS, ht⟩ := exists_lt_of_lt_csSup hne hlt
  have htle : t ≤ threshold p x L := hthr ▸ le_csSup hbdd htS
  have h1 : L * t < levyConc p x (threshold p x L) :=
    lt_of_lt_of_le htS.2 (levyConc_mono hp₀ hp₁ x htle)
  rw [div_lt_iff₀ hL0] at ht
  linarith

/-- For `p ∈ [0, 1]`, moving the center of a small ball by at most `d` costs `d` in the radius:
`|c - c'| ≤ d` gives `smallBall p x c' t ≤ smallBall p x c (t + d)`. -/
theorem smallBall_le_smallBall_add {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → ℝ)
    {c c' t d : ℝ} (h : |c - c'| ≤ d) : smallBall p x c' t ≤ smallBall p x c (t + d) := by
  refine wProb_mono (isCoinVec_const hp₀ hp₁) fun v hv => ?_
  simp only [Set.mem_ofPred_eq] at hv ⊢
  calc |bsum x v - c| = |(bsum x v - c') + (c' - c)| := by ring_nf
    _ ≤ |bsum x v - c'| + |c' - c| := abs_add_le _ _
    _ ≤ t + d := by rw [abs_sub_comm c' c]; linarith

end Concentration

section Matrices

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

omit [Fintype α] in
/-- Coordinate `a` of the image of `u` under `boolMat w + constMat s` is the Bernoulli sum of
row `a` with coefficients `u`, shifted by `s ∑ u`. -/
private theorem shifted_toEuclideanLin_apply (w : α × β → Bool) (s : ℝ) (u : β → ℝ) (a : α) :
    (boolMat w + constMat s).toEuclideanLin (WithLp.toLp 2 u) a =
      bsum u (fun j => w (a, j)) + s * ∑ j, u j := by
  simp only [Matrix.toLpLin_toLp, Matrix.toLin'_apply, Matrix.add_mulVec]
  simp [Matrix.mulVec, dotProduct, boolMat, constMat, bsum, Finset.mul_sum, ite_mul]

/-- The squared norm of the image of `u` under `boolMat w + constMat s` is the sum over the
rows of the squared shifted Bernoulli sums. -/
theorem norm_sq_shifted_toEuclideanLin (w : α × β → Bool) (s : ℝ) (u : β → ℝ) :
    ‖(boolMat w + constMat s).toEuclideanLin (WithLp.toLp 2 u)‖ ^ 2 =
      ∑ a, (bsum u (fun j => w (a, j)) + s * ∑ j, u j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [shifted_toEuclideanLin_apply]

/-- The image of `z` under the constant matrix `c J` has norm `|c| √(card α) |∑ z|`. -/
theorem norm_constMat_toEuclideanLin (c : ℝ) (z : EuclideanSpace ℝ β) :
    ‖(constMat c : Matrix α β ℝ).toEuclideanLin z‖ =
      |c| * Real.sqrt (Fintype.card α) * |∑ j, z j| := by
  have hcoord : ∀ a, (constMat c : Matrix α β ℝ).toEuclideanLin z a = c * ∑ j, z j := by
    intro a
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, constMat, Finset.mul_sum]
  rw [EuclideanSpace.norm_eq]
  simp only [hcoord, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs, abs_mul]
  ring

omit [Fintype α] [Fintype β] [DecidableEq β] in
/-- The shift splits as a centered part and a constant part:
`boolMat w + constMat s = (boolMat w - constMat p) + constMat (s + p)`. -/
theorem shifted_eq_centered_add (w : α × β → Bool) (s p : ℝ) :
    (boolMat w + constMat s : Matrix α β ℝ) = (boolMat w - constMat p) + constMat (s + p) := by
  ext i j
  simp [constMat]

omit [DecidableEq β] in
/-- A vector with coordinates in `[-1, 1]` has Euclidean norm at most `√(card β)`. -/
theorem norm_le_sqrt_card_of_abs_le_one {z : EuclideanSpace ℝ β} (hz : ∀ j, |z j| ≤ 1) :
    ‖z‖ ≤ Real.sqrt (Fintype.card β) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j, ‖z j‖ ^ 2 ≤ ∑ _j : β, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        have h := hz j
        have h0 := abs_nonneg (z j)
        nlinarith [sq_abs (z j)]
    _ = Fintype.card β := by simp

end Matrices

section FirstColumns

/-- The first `m` columns of an `(m + 1) × (m + 1)` matrix, transposed: the entry `(j, i)` of
the `m × (m + 1)` matrix is the entry `(i, j)` of the square one. -/
def firstColsEmb (m : ℕ) : Fin m × Fin (m + 1) ↪ Fin (m + 1) × Fin (m + 1) where
  toFun ji := (ji.2, ji.1.castSucc)
  inj' a b h := by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.castSucc_injective _ h.2) h.1

/-- The entry `(j, i)` of the transposed first columns is the entry `(i, j)`. -/
@[simp]
theorem firstColsEmb_apply (m : ℕ) (ji : Fin m × Fin (m + 1)) :
    firstColsEmb m ji = (ji.2, ji.1.castSucc) :=
  rfl

/-- The transposed first `m` columns of a Bernoulli matrix form a Bernoulli matrix: for every
`p`, the `bernProb p`-probability that `b ∘ firstColsEmb m ∈ S` equals `bernProb p S`. -/
theorem bernProb_firstCols (p : ℝ) (m : ℕ) (S : Set (Fin m × Fin (m + 1) → Bool)) :
    bernProb p {b : Fin (m + 1) × Fin (m + 1) → Bool | b ∘ firstColsEmb m ∈ S} =
      bernProb p S :=
  wProb_comp_embedding _ _ S

/-- The unit normal to the first `m` columns of `B + s J` is killed by the transposed first `m`
columns of `B + s J`. -/
theorem shifted_firstCols_normalExcept {m : ℕ} (s : ℝ) (b : Fin (m + 1) × Fin (m + 1) → Bool) :
    (boolMat (b ∘ firstColsEmb m) + constMat s).toEuclideanLin
      (normalExcept (shiftedMat s b) (Fin.last m)) = 0 := by
  have h := (normalExcept_spec (shiftedMat s b) (Fin.last m)).2
  set Y := normalExcept (shiftedMat s b) (Fin.last m) with hY
  ext j
  have hj := h j.castSucc (Fin.castSucc_lt_last j).ne
  rw [PiLp.inner_apply] at hj
  rw [Matrix.toLpLin_apply]
  simp only [WithLp.ofLp_zero, Pi.zero_apply]
  rw [Matrix.mulVec, dotProduct, ← hj]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [colVec, WithLp.ofLp_toLp, Function.comp_apply, firstColsEmb_apply, shiftedMat,
    Matrix.add_apply, boolMat, constMat, Matrix.of_apply, RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

end FirstColumns

section Asymptotics

/-- For `0 ≤ r < 1` and any `C`, eventually `C √n rⁿ ≤ 1`. -/
theorem exists_mul_sqrt_mul_pow_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → C * Real.sqrt n * r ^ n ≤ 1 := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
    (show |r| < 1 by rw [abs_of_nonneg hr₀]; exact hr₁)
  have h2 : Filter.Tendsto (fun n : ℕ => |C| * ((n : ℝ) ^ 1 * r ^ n)) Filter.atTop
      (nhds 0) := by
    simpa using h.const_mul |C|
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (h2.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨n₀, fun n hn => ?_⟩
  have h3 := (hn₀ n hn).le
  have hsq : Real.sqrt n ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
      calc Real.sqrt n ≤ Real.sqrt n * Real.sqrt n := by
            have := Real.one_le_sqrt.mpr h1
            nlinarith [Real.sqrt_nonneg (n : ℝ)]
        _ = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hrn : 0 ≤ r ^ n := pow_nonneg hr₀ n
  have hC : C * Real.sqrt n ≤ |C| * n :=
    calc C * Real.sqrt n ≤ |C| * Real.sqrt n :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
      _ ≤ |C| * n := mul_le_mul_of_nonneg_left hsq (abs_nonneg C)
  calc C * Real.sqrt n * r ^ n ≤ |C| * n * r ^ n := mul_le_mul_of_nonneg_right hC hrn
    _ = |C| * ((n : ℝ) ^ 1 * r ^ n) := by ring
    _ ≤ 1 := h3

end Asymptotics

end MathlibExt.Probability.RandomBernoulliMatrices
