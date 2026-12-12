/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Transfer
public import MathlibExt.Probability.RandomBernoulliMatrices.Compressible
public import MathlibExt.Probability.RandomBernoulliMatrices.Distance
public import MathlibExt.Probability.RandomBernoulliMatrices.Rounding
public import MathlibExt.Probability.RandomBernoulliMatrices.Lattice
public import MathlibExt.Probability.RandomBernoulliMatrices.Averaging.Theorem
public import MathlibExt.Probability.RandomBernoulliMatrices.NetArgument
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.CompletePartialOrder

/-!
# Theorem A on the finite model

Section 5 of the paper. For `n = m + 1`, the event `∃ unit x, ‖(B + s J) x‖ ≤ t / √n` splits
into compressible and incompressible parts (Proposition 3.6 and formula (3.2)). The random
normal `Y` to the first `m` columns is compressible with small probability
(Proposition 3.6 again); otherwise its threshold is at most `K / √n` (Lemma 5.1) and lies in
one of `O(n)` dyadic levels, each of small probability by the net argument
(`bernProb_threshold_level_le`), or below `(1 - p + ε)^n K / √n`, where the definition of the
threshold and the independence of the last column bound the small-ball probability
(`bernProb_inner_last_le`).

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset

/-- Coordinates of the image of a vector under a matrix. -/
private theorem toEuclideanLin_apply' {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (x : EuclideanSpace ℝ β) (i : α) :
    M.toEuclideanLin x i = ∑ j, M i j * x j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- The inner product of a column with a vector. -/
private theorem inner_colVec {α β : Type*} [Fintype α] (M : Matrix α β ℝ) (k : β)
    (y : EuclideanSpace ℝ α) : inner ℝ (colVec M k) y = ∑ i, M i k * y i := by
  simp [colVec, PiLp.inner_apply, mul_comm]

/-- Deleting the last row does not increase the norm of the image. -/
private theorem norm_firstRows_le {m : ℕ} (s : ℝ) (b : Fin (m + 1) × Fin (m + 1) → Bool)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖(boolMat (fun ij : Fin m × Fin (m + 1) => b (ij.1.castSucc, ij.2)) +
        constMat s).toEuclideanLin x‖ ≤ ‖(shiftedMat s b).toEuclideanLin x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_castSucc (f := fun i => ‖(shiftedMat s b).toEuclideanLin x i‖ ^ 2)]
  refine le_add_of_le_of_nonneg (le_of_eq ?_) (by positivity)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [toEuclideanLin_apply', shiftedMat, boolMat, constMat, Matrix.add_apply,
    Matrix.of_apply]

/-- The entries of an `(m + 1) × (m + 1)` matrix split into the first `m` columns and the last
column. -/
private def lastColEquiv (m : ℕ) :
    (Fin (m + 1) × Fin m) ⊕ Fin (m + 1) ≃ Fin (m + 1) × Fin (m + 1) where
  toFun := Sum.elim (fun ij => (ij.1, ij.2.castSucc)) (fun i => (i, Fin.last m))
  invFun ij := if h : ij.2 = Fin.last m then Sum.inr ij.1 else Sum.inl (ij.1, ij.2.castPred h)
  left_inv x := by
    rcases x with ⟨i, j⟩ | i
    · simp [(Fin.castSucc_lt_last j).ne]
    · simp
  right_inv ij := by
    rcases ij with ⟨i, j⟩
    by_cases h : j = Fin.last m
    · subst h; simp
    · simp [h]

/-- The inverse of `lastColEquiv` on the first `m` columns. -/
private theorem lastColEquiv_symm_castSucc (m : ℕ) (i : Fin (m + 1)) (j : Fin m) :
    (lastColEquiv m).symm (i, j.castSucc) = Sum.inl (i, j) :=
  (lastColEquiv m).symm_apply_eq.mpr rfl

/-- The inverse of `lastColEquiv` on the last column. -/
private theorem lastColEquiv_symm_last (m : ℕ) (i : Fin (m + 1)) :
    (lastColEquiv m).symm (i, Fin.last m) = Sum.inr i :=
  (lastColEquiv m).symm_apply_eq.mpr rfl

/-- Fubini for `bernProb` over the first `m` columns and the last column. -/
private theorem bernProb_eq_wExp_lastCol {p : ℝ} (m : ℕ)
    (S : Set (Fin (m + 1) × Fin (m + 1) → Bool)) :
    bernProb p S = wExp (fun _ => p) (fun u : Fin (m + 1) × Fin m → Bool =>
      wExp (fun _ => p) (fun w : Fin (m + 1) → Bool =>
        S.indicator 1 (Sum.elim u w ∘ (lastColEquiv m).symm))) := by
  change wProb (fun _ => p) S = _
  rw [wProb_eq_wExp]
  have h := wExp_comp_embedding (fun _ : Fin (m + 1) × Fin (m + 1) => p)
    (lastColEquiv m).toEmbedding (fun w => S.indicator 1 (w ∘ (lastColEquiv m).symm))
  have hc : ((fun _ : Fin (m + 1) × Fin (m + 1) => p) ∘ (lastColEquiv m).toEmbedding) =
      Sum.elim (fun _ => p) (fun _ => p) := by
    funext x; rcases x with x | x <;> rfl
  rw [hc, wExp_sumElim] at h
  refine Eq.trans ?_ h
  congr 1
  funext v
  congr 1
  funext ij
  simp

/-- Pulling an indicator back along a map. -/
private theorem indicator_comp_eq {α β : Type*} {A : Set α} {B : Set β} {g : β → α}
    (h : ∀ w, g w ∈ A ↔ w ∈ B) : (fun w => A.indicator (1 : α → ℝ) (g w)) = B.indicator 1 := by
  funext w
  by_cases hw : w ∈ B
  · rw [Set.indicator_of_mem ((h w).mpr hw), Set.indicator_of_mem hw]; rfl
  · rw [Set.indicator_of_notMem (mt (h w).mp hw), Set.indicator_of_notMem hw]

/-- For `r ≤ r'`, the probability that `B + s J` maps some `(δ, ν)`-compressible vector to norm
at most `r` is at most the probability that its first `m` rows do so with `r'`. -/
private theorem bernProb_comp_part_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (m : ℕ) (s δ ν : ℝ)
    {r r' : ℝ} (hr : r ≤ r') :
    bernProb p {b : Fin (m + 1) × Fin (m + 1) → Bool |
        HasSmallImage (shiftedMat s b) (Comp (m + 1) δ ν) r} ≤
      bernProb p {a : Fin m × Fin (m + 1) → Bool |
        HasSmallImage (boolMat a + constMat s) (Comp (m + 1) δ ν) r'} := by
  have hq : IsCoinVec (fun _ : Fin (m + 1) × Fin (m + 1) => p) := isCoinVec_const hp₀ hp₁
  let e : Fin m × Fin (m + 1) ↪ Fin (m + 1) × Fin (m + 1) :=
    Function.Embedding.prodMap Fin.castSuccEmb (Function.Embedding.refl _)
  calc _ ≤ bernProb p {b : Fin (m + 1) × Fin (m + 1) → Bool | b ∘ e ∈
        {a : Fin m × Fin (m + 1) → Bool |
          HasSmallImage (boolMat a + constMat s) (Comp (m + 1) δ ν) r'}} := by
        refine wProb_mono hq fun b ⟨x, hx, hxr⟩ => ⟨x, hx, ?_⟩
        exact (norm_firstRows_le s b x).trans (hxr.trans hr)
    _ = _ := wProb_comp_embedding _ e _

/-- For `r ≥ 0`, the probability that the unit normal to the first `m` columns of `B + s J` is
`(δ, ν)`-compressible is at most the probability that an `m × (m + 1)` Bernoulli matrix plus
`s J` maps some `(δ, ν)`-compressible vector to norm at most `r`. -/
private theorem bernProb_normal_comp_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (m : ℕ) (s δ ν : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    bernProb p {b : Fin (m + 1) × Fin (m + 1) → Bool |
        normalExcept (shiftedMat s b) (Fin.last m) ∈ Comp (m + 1) δ ν} ≤
      bernProb p {a : Fin m × Fin (m + 1) → Bool |
        HasSmallImage (boolMat a + constMat s) (Comp (m + 1) δ ν) r} := by
  have hq : IsCoinVec (fun _ : Fin (m + 1) × Fin (m + 1) => p) := isCoinVec_const hp₀ hp₁
  let e : Fin m × Fin (m + 1) ↪ Fin (m + 1) × Fin (m + 1) :=
    (Function.Embedding.prodMap Fin.castSuccEmb (Function.Embedding.refl _)).trans
      (Equiv.prodComm _ _).toEmbedding
  calc _ ≤ bernProb p {b : Fin (m + 1) × Fin (m + 1) → Bool | b ∘ e ∈
        {a : Fin m × Fin (m + 1) → Bool |
          HasSmallImage (boolMat a + constMat s) (Comp (m + 1) δ ν) r}} := by
        refine wProb_mono hq fun b hb => ⟨_, hb, ?_⟩
        refine le_of_eq_of_le (norm_eq_zero.mpr ?_) hr
        ext i
        have h := (normalExcept_spec (shiftedMat s b) (Fin.last m)).2 i.castSucc
          (Fin.castSucc_lt_last i).ne
        rw [inner_colVec] at h
        rw [toEuclideanLin_apply']
        simpa [e, shiftedMat, boolMat, constMat] using h
    _ = _ := wProb_comp_embedding _ e _

/-- For `L ≥ 1`, `τ > 0` and a set `E` of vectors whose thresholds `𝒯_p(y, L)` are at most `U`,
the probability that the unit normal `Y` to the first `m` columns lies in `E` and has inner
product at most `τ` in absolute value with the last column is at most `L max τ U` times the
probability that `Y ∈ E`. -/
private theorem bernProb_inner_last_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (m : ℕ) (s : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin (m + 1)))) {L τ U : ℝ} (hL : 1 ≤ L) (hτ : 0 < τ)
    (hU : ∀ y ∈ E, threshold p (fun i => y i) L ≤ U) :
    bernProb p {b : Fin (m + 1) × Fin (m + 1) → Bool |
        normalExcept (shiftedMat s b) (Fin.last m) ∈ E ∧
        |inner ℝ (colVec (shiftedMat s b) (Fin.last m))
          (normalExcept (shiftedMat s b) (Fin.last m))| ≤ τ} ≤
      L * max τ U * bernProb p {b | normalExcept (shiftedMat s b) (Fin.last m) ∈ E} := by
  rw [bernProb_eq_wExp_lastCol, bernProb_eq_wExp_lastCol, ← wExp_const_mul]
  set e := lastColEquiv m
  set Y : (Fin (m + 1) × Fin (m + 1) → Bool) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun b => normalExcept (shiftedMat s b) (Fin.last m)
  have hY : ∀ u w w', Y (Sum.elim u w ∘ e.symm) = Y (Sum.elim u w' ∘ e.symm) := by
    intro u w w'
    apply normalExcept_last_eq
    intro i j
    simp [e, lastColEquiv_symm_castSucc]
  have hcol : ∀ (u : Fin (m + 1) × Fin m → Bool) w i,
      (Sum.elim u w ∘ e.symm) (i, Fin.last m) = w i := by
    intro u w i
    simp [e, lastColEquiv_symm_last]
  have hqr : IsCoinVec (fun _ : Fin (m + 1) × Fin m => p) := isCoinVec_const hp₀ hp₁
  refine wExp_mono hqr fun u => ?_
  set w₀ : Fin (m + 1) → Bool := fun _ => false
  set y := Y (Sum.elim u w₀ ∘ e.symm) with hy
  by_cases hE : y ∈ E
  · have h1 : (fun w : Fin (m + 1) → Bool =>
        {b | Y b ∈ E}.indicator (1 : (Fin (m + 1) × Fin (m + 1) → Bool) → ℝ)
          (Sum.elim u w ∘ e.symm)) = fun _ => 1 := by
      funext w
      rw [Set.indicator_of_mem]
      · rfl
      · change Y _ ∈ E
        rw [hY u w w₀]; exact hE
    rw [h1, wExp_const, mul_one]
    have h2 : (fun w : Fin (m + 1) → Bool =>
        {b | Y b ∈ E ∧ |inner ℝ (colVec (shiftedMat s b) (Fin.last m)) (Y b)| ≤ τ}.indicator
          (1 : (Fin (m + 1) × Fin (m + 1) → Bool) → ℝ) (Sum.elim u w ∘ e.symm)) =
        {w | |bsum (fun i => y i) w - (-(s * ∑ i, y i))| ≤ τ}.indicator 1 := by
      refine indicator_comp_eq fun w => ?_
      have hinner : inner ℝ (colVec (shiftedMat s (Sum.elim u w ∘ e.symm)) (Fin.last m)) y =
          bsum (fun i => y i) w - (-(s * ∑ i, y i)) := by
        rw [inner_colVec, sub_neg_eq_add, bsum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [shiftedMat, boolMat, constMat, Matrix.add_apply, Matrix.of_apply, hcol]
        split_ifs <;> ring
      change (Y _ ∈ E ∧ _ ≤ τ) ↔ _ ≤ τ
      rw [hY u w w₀, ← hy, hinner]
      exact and_iff_right hE
    rw [h2, ← wProb_eq_wExp]
    calc _ = smallBall p (fun i => y i) (-(s * ∑ i, y i)) τ := rfl
      _ ≤ levyConc p (fun i => y i) τ := smallBall_le_levyConc hp₀ hp₁ _ _ _
      _ ≤ L * max τ (threshold p (fun i => y i) L) :=
          levyConc_le_mul_max_threshold hp₀ hp₁ _ hL hτ
      _ ≤ L * max τ U := by gcongr; exact hU y hE
  · have hz : ∀ A : Set (Fin (m + 1) × Fin (m + 1) → Bool), A ⊆ {b | Y b ∈ E} →
        (fun w : Fin (m + 1) → Bool => A.indicator (1 : (Fin (m + 1) × Fin (m + 1) → Bool) → ℝ)
          (Sum.elim u w ∘ e.symm)) = fun _ => 0 := by
      intro A hA
      funext w
      refine Set.indicator_of_notMem (fun hb => hE ?_) _
      have h : Y _ ∈ E := hA hb
      rwa [hY u w w₀] at h
    rw [hz _ ?_, hz _ subset_rfl, wExp_const, mul_zero]
    exact fun b hb => hb.1

/-- If `j` is at most `⌊-n log₂ a⌋`, then `a ^ n ≤ 2⁻ʲ`. -/
private theorem pow_le_inv_two_pow {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {n j : ℕ}
    (hj : j ≤ ⌊-((n : ℝ) * Real.logb 2 a)⌋₊) : a ^ n ≤ (2 : ℝ)⁻¹ ^ j := by
  have hl : Real.logb 2 a ≤ 0 := Real.logb_nonpos one_lt_two ha0.le ha1
  have hx : 0 ≤ -((n : ℝ) * Real.logb 2 a) := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  have hj' : (j : ℝ) ≤ -((n : ℝ) * Real.logb 2 a) := (Nat.le_floor_iff hx).mp hj
  have e1 : a ^ n = (2 : ℝ) ^ (Real.logb 2 a * n) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) ha0,
      Real.rpow_natCast]
  have e2 : (2 : ℝ)⁻¹ ^ j = (2 : ℝ) ^ (-(j : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  rw [e1, e2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- If `2 ^ j * a ^ n < 1`, then `j ≤ ⌊-n log₂ a⌋`. -/
private theorem le_floor_of_two_pow_mul_lt {a : ℝ} (ha0 : 0 < a) {n j : ℕ}
    (h : 2 ^ j * a ^ n < 1) : j ≤ ⌊-((n : ℝ) * Real.logb 2 a)⌋₊ := by
  apply Nat.le_floor
  have := Real.logb_neg (b := 2) one_lt_two (by positivity) h
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two] at this
  linarith

/-- The exponentially small error terms of Theorem A are eventually below `(1 - p + 2ε)ⁿ`. -/
private theorem eventually_error_le {p ε δ L K : ℝ} (hp₁ : p ≤ 1 / 2) (hε₀ : 0 < ε)
    (hδ₀ : 0 < δ) (hL : 0 ≤ L) (hK : 0 < K) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n →
      (1 - p + ε) ^ n + 1 / δ * ((1 - p + ε) ^ n + L * ((1 - p + ε) ^ n * K / Real.sqrt n) +
        (n + 1) * ((1 / 2) ^ n * (1 + Real.sqrt n / K))) ≤ (1 - p + 2 * ε) ^ n := by
  set a := 1 - p + ε with ha
  set b := 1 - p + 2 * ε with hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  set C₁ := 1 + 1 / δ + 1 / δ * (L * K) with hC₁
  set C₂ := 2 / δ * (1 + 1 / K) with hC₂
  have hr₁ : |a / b| < 1 := by
    rw [abs_of_pos (div_pos ha0 hb0), div_lt_one hb0]; linarith
  have hr₂ : |(1 / 2) / b| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one hb0]; linarith
  have hlim : Filter.Tendsto
      (fun n : ℕ => C₁ * (a / b) ^ n + C₂ * ((n : ℝ) ^ 2 * ((1 / 2) / b) ^ n))
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr₁).const_mul C₁
    have h2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr₂).const_mul C₂
    simpa using h1.add h2
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (ge_mem_nhds one_pos))
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hg := hn₀ n (le_of_max_le_left hn)
  have hsq1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1
  have hsqn : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have han : 0 ≤ a ^ n := by positivity
  have hA : a ^ n * K / Real.sqrt n ≤ a ^ n * K := div_le_self (by positivity) hsq1
  have hB : (n + 1) * ((1 / 2) ^ n * (1 + Real.sqrt n / K)) ≤
      2 * (1 + 1 / K) * ((n : ℝ) ^ 2 * (1 / 2) ^ n) := by
    have h1 : 1 + Real.sqrt n / K ≤ n * (1 + 1 / K) := by
      have : Real.sqrt n / K ≤ n / K := div_le_div_of_nonneg_right hsqn hK.le
      rw [mul_add, mul_one, mul_one_div]; linarith
    have h2 : (n : ℝ) + 1 ≤ 2 * n := by linarith
    have h3 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    calc (n + 1) * ((1 / 2) ^ n * (1 + Real.sqrt n / K))
        ≤ (2 * n) * ((1 / 2) ^ n * (n * (1 + 1 / K))) := by gcongr
      _ = 2 * (1 + 1 / K) * ((n : ℝ) ^ 2 * (1 / 2) ^ n) := by ring
  calc _ ≤ C₁ * a ^ n + C₂ * ((n : ℝ) ^ 2 * (1 / 2) ^ n) := by
        have h1 : 1 / δ * (L * (a ^ n * K / Real.sqrt n)) ≤ 1 / δ * (L * (a ^ n * K)) := by
          gcongr
        have h2 : 1 / δ * ((n + 1) * ((1 / 2) ^ n * (1 + Real.sqrt n / K))) ≤
            1 / δ * (2 * (1 + 1 / K) * ((n : ℝ) ^ 2 * (1 / 2) ^ n)) := by gcongr
        have e1 : C₁ * a ^ n = a ^ n + 1 / δ * a ^ n + 1 / δ * (L * (a ^ n * K)) := by
          rw [hC₁]; ring
        have e2 : C₂ * ((n : ℝ) ^ 2 * (1 / 2) ^ n) =
            1 / δ * (2 * (1 + 1 / K) * ((n : ℝ) ^ 2 * (1 / 2) ^ n)) := by
          rw [hC₂]; ring
        rw [e1, e2]; nlinarith
    _ = b ^ n * (C₁ * (a / b) ^ n + C₂ * ((n : ℝ) ^ 2 * ((1 / 2) / b) ^ n)) := by
        have k : ∀ c, b ^ n * (c / b) ^ n = c ^ n := fun c => by
          rw [← mul_pow, mul_div_cancel₀ c hb0.ne']
        rw [← k a, ← k (1 / 2)]
        ring
    _ ≤ b ^ n * 1 := by gcongr
    _ = b ^ n := mul_one _

/-- **Theorem A on the finite model**, in the paper's form: `ε ≤ p / 2` and the bound
`(1 - p + 2ε)^n + C t`. -/
private theorem theoremA_core {p ε : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hε₀ : 0 < ε)
    (hε₁ : ε ≤ p / 2) :
    ∃ N : ℕ, 0 < N ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, N ≤ n → ∀ s : ℝ, -1 ≤ s → s ≤ 0 →
      ∀ t : ℝ, 0 < t →
        bernProb p {b : Fin n × Fin n → Bool |
            HasSmallImage (shiftedMat s b) (unitSphere n) (t / Real.sqrt n)} ≤
          (1 - p + 2 * ε) ^ n + C * t := by
  have hp1 : p ≤ 1 := by linarith
  have hε1 : ε ≤ 1 := by linarith
  obtain ⟨m₀, γ, hγ, δ, ν, hδ₀, hδ₁, hν₀, hν₁, hcomp⟩ :=
    bernProb_comp_small_image_le hε₀ hε1 hp₀ hp₁
  obtain ⟨K, hK, L₁, hL₁, hthr⟩ :=
    threshold_le_of_mem_incomp hp₀ hp₁ hδ₀ (by linarith) hν₀ hν₁.le
  obtain ⟨L, hLL₁, hL1, m₁, hlevel⟩ :=
    bernProb_threshold_level_le hp₀ hp₁ hε₀ hε₁ hδ₀ hδ₁ hν₀ hν₁.le hK L₁
  -- The exponentially small terms are absorbed by passing from `ε` to `2ε`.
  have hlarge : ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n →
      (1 - p + ε) ^ n + 1 / δ * ((1 - p + ε) ^ n + L * ((1 - p + ε) ^ n * K / Real.sqrt n) +
        (n + 1) * ((1 / 2) ^ n * (1 + Real.sqrt n / K))) ≤ (1 - p + 2 * ε) ^ n :=
    eventually_error_le hp₁ hε₀ hδ₀ (by linarith) hK
  obtain ⟨n₃, hn₃⟩ := hlarge
  refine ⟨max (max (m₀ + 1) (m₁ + 1)) (max n₃ 2), by positivity,
    max (1 / γ) (L / (δ * ν)), by positivity, ?_⟩
  intro n hn s hs₁ hs₀ t ht
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm₀ : m₀ ≤ m := by omega
  have hm₁ : m₁ ≤ m := by omega
  have hn₃' : n₃ ≤ m + 1 := by omega
  have hq : IsCoinVec (fun _ : Fin (m + 1) × Fin (m + 1) => p) := isCoinVec_const hp₀.le hp1
  have hCt : 0 ≤ max (1 / γ) (L / (δ * ν)) * t := by positivity
  -- Large `t`: the bound exceeds one.
  by_cases htγ : γ * (m + 1) < t
  · have hbig : 1 ≤ max (1 / γ) (L / (δ * ν)) * t := by
      have hm : (1 : ℝ) ≤ m + 1 := by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith
      calc (1 : ℝ) ≤ 1 / γ * t := by
            rw [one_div_mul_eq_div, le_div_iff₀ hγ]; nlinarith
        _ ≤ max (1 / γ) (L / (δ * ν)) * t := by gcongr; exact le_max_left _ _
    have hpow : 0 ≤ (1 - p + 2 * ε) ^ (m + 1) := by
      apply pow_nonneg; linarith
    exact (wProb_le_one hq _).trans (by linarith)
  replace htγ : t ≤ γ * (m + 1) := not_lt.mp htγ
  -- The events.
  set Y : (Fin (m + 1) × Fin (m + 1) → Bool) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun b => normalExcept (shiftedMat s b) (Fin.last m) with hY
  set thr : (Fin (m + 1) × Fin (m + 1) → Bool) → ℝ :=
    fun b => threshold p (fun i => Y b i) L with hthrdef
  set D : Set (Fin (m + 1) × Fin (m + 1) → Bool) :=
    {b | |inner ℝ (colVec (shiftedMat s b) (Fin.last m)) (Y b)| ≤ t / ν} with hD
  set T₀ : ℝ := (1 - p + ε) ^ (m + 1) * K / Real.sqrt (m + 1) with hT₀
  set J : ℕ := ⌊-(((m : ℝ) + 1) * Real.logb 2 (1 - p + ε))⌋₊ with hJ
  set lev : ℕ → Set (Fin (m + 1) × Fin (m + 1) → Bool) := fun j =>
    {b | Y b ∈ Incomp (m + 1) δ ν ∧ (2 : ℝ)⁻¹ ^ j * K / Real.sqrt (m + 1) / 2 < thr b ∧
      thr b ≤ (2 : ℝ)⁻¹ ^ j * K / Real.sqrt (m + 1)} with hlev
  have ha0 : 0 < 1 - p + ε := by linarith
  have ha1 : 1 - p + ε ≤ 1 := by linarith
  have hsq : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by positivity)
  have hT₀pos : 0 < T₀ := by positivity
  have hJ' : J = ⌊-((((m + 1 : ℕ) : ℝ)) * Real.logb 2 (1 - p + ε))⌋₊ := by
    rw [hJ]; push_cast; rfl
  -- Step 1: compressible and incompressible parts.
  have h1 : {b : Fin (m + 1) × Fin (m + 1) → Bool |
        HasSmallImage (shiftedMat s b) (unitSphere (m + 1)) (t / Real.sqrt ↑(m + 1))} ⊆
      {b | HasSmallImage (shiftedMat s b) (Comp (m + 1) δ ν) (t / Real.sqrt (m + 1))} ∪
      {b | HasSmallImage (shiftedMat s b) (Incomp (m + 1) δ ν) (t / Real.sqrt (m + 1))} := by
    rintro b ⟨x, hx, hxr⟩
    push_cast at hxr
    rcases unitSphere_subset_comp_union _ δ ν hx with h | h
    exacts [Or.inl ⟨x, h, hxr⟩, Or.inr ⟨x, h, hxr⟩]
  have hr : t / Real.sqrt (m + 1) ≤ γ * Real.sqrt (m + 1) := by
    have hpos : (0 : ℝ) < m + 1 := by positivity
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos), mul_assoc, Real.mul_self_sqrt hpos.le]
    exact htγ
  have h2 : bernProb p {b : Fin (m + 1) × Fin (m + 1) → Bool |
      HasSmallImage (shiftedMat s b) (Comp (m + 1) δ ν) (t / Real.sqrt (m + 1))} ≤
        (1 - p + ε) ^ (m + 1) :=
    (bernProb_comp_part_le hp₀.le hp1 m s δ ν hr).trans (hcomp m hm₀ s)
  have h3 := bernProb_incomp_small_image_le hp₀.le hp1 m hδ₀ hν₀ s t
  -- Step 2: the normal `Y`.
  have h4 : bernProb p {b | Y b ∈ Comp (m + 1) δ ν} ≤ (1 - p + ε) ^ (m + 1) :=
    (bernProb_normal_comp_le hp₀.le hp1 m s δ ν (by positivity)).trans (hcomp m hm₀ s)
  have h5 : bernProb p {b | Y b ∈ {y | y ∈ Incomp (m + 1) δ ν ∧
        threshold p (fun i => y i) L ≤ T₀} ∧
      |inner ℝ (colVec (shiftedMat s b) (Fin.last m)) (Y b)| ≤ t / ν} ≤
        L * max (t / ν) T₀ * bernProb p {b | Y b ∈ {y | y ∈ Incomp (m + 1) δ ν ∧
          threshold p (fun i => y i) L ≤ T₀}} :=
    bernProb_inner_last_le hp₀.le hp1 m s _ hL1 (by positivity) (fun y hy => hy.2)
  have h6 : ∀ j ∈ range (J + 1), bernProb p (lev j) ≤
      (1 / 2) ^ (m + 1) * (1 + Real.sqrt (m + 1) / K) := by
    intro j hj
    have hlow : T₀ ≤ (2 : ℝ)⁻¹ ^ j * K / Real.sqrt (m + 1) := by
      have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hJ'] at hjJ
      have := pow_le_inv_two_pow ha0 ha1 hjJ
      rw [hT₀]
      gcongr
    have hhigh : (2 : ℝ)⁻¹ ^ j * K / Real.sqrt (m + 1) ≤ K / Real.sqrt (m + 1) := by
      have : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      gcongr
      exact mul_le_of_le_one_left hK.le this
    exact hlevel m hm₁ s hs₁ hs₀ _ hlow hhigh
  -- Step 3: every `b ∈ D` falls in one of the pieces (Lemma 5.1 and a dyadic split).
  have h7 : D ⊆ ({b | Y b ∈ Comp (m + 1) δ ν} ∪
      {b | Y b ∈ {y | y ∈ Incomp (m + 1) δ ν ∧ threshold p (fun i => y i) L ≤ T₀} ∧
        |inner ℝ (colVec (shiftedMat s b) (Fin.last m)) (Y b)| ≤ t / ν}) ∪
      ⋃ j ∈ range (J + 1), lev j := by
    intro b hb
    by_cases hc : Y b ∈ Comp (m + 1) δ ν
    · exact Or.inl (Or.inl hc)
    have hinc : Y b ∈ Incomp (m + 1) δ ν := ⟨(normalExcept_spec _ _).1, hc⟩
    by_cases hT : thr b ≤ T₀
    · exact Or.inl (Or.inr ⟨⟨hinc, hT⟩, hb⟩)
    replace hT := not_le.mp hT
    have hle : thr b ≤ K / Real.sqrt (m + 1) := by
      have := hthr (m + 1) (by omega) L hLL₁ (Y b) hinc
      push_cast at this
      exact this
    set V := K / Real.sqrt (m + 1) with hV
    have hV0 : 0 < V := by positivity
    have hθ : 0 < thr b := hT₀pos.trans hT
    have hR : 1 ≤ V / thr b := (one_le_div hθ).mpr hle
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hR one_lt_two
    rw [le_div_iff₀ hθ] at hj1
    rw [div_lt_iff₀ hθ] at hj2
    have hTV : T₀ = (1 - p + ε) ^ (m + 1) * V := by rw [hT₀, hV, mul_div_assoc]
    refine Or.inr (Set.mem_biUnion (x := j) ?_ ⟨hinc, ?_, ?_⟩)
    · rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff, hJ']
      apply le_floor_of_two_pow_mul_lt ha0
      have h2j : (0 : ℝ) < 2 ^ j := by positivity
      have : (2 : ℝ) ^ j * T₀ < V := lt_of_lt_of_le (by gcongr) hj1
      rw [hTV, ← mul_assoc] at this
      exact (mul_lt_iff_lt_one_left hV0).mp this
    · rw [mul_div_assoc, ← hV, inv_pow, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2),
        inv_mul_lt_iff₀ (by positivity)]
      rw [pow_succ] at hj2
      linarith
    · rw [mul_div_assoc, ← hV, inv_pow, le_inv_mul_iff₀ (by positivity)]
      linarith
  have h8 : bernProb p D ≤ (1 - p + ε) ^ (m + 1) + L * max (t / ν) T₀ +
      (J + 1) * ((1 / 2) ^ (m + 1) * (1 + Real.sqrt (m + 1) / K)) := by
    refine (wProb_mono hq h7).trans ?_
    refine (wProb_union_le hq _ _).trans ?_
    refine add_le_add ((wProb_union_le hq _ _).trans (add_le_add h4 ?_))
      ((wProb_biUnion_le hq _ _).trans ?_)
    · refine h5.trans (mul_le_of_le_one_right ?_ (wProb_le_one hq _))
      exact mul_nonneg (by linarith) (le_max_of_le_right hT₀pos.le)
    · refine (Finset.sum_le_sum h6).trans ?_
      simp
  have hJ1 : (J : ℝ) + 1 ≤ ↑(m + 1) + 1 := by
    have hl : -1 ≤ Real.logb 2 (1 - p + ε) := by
      have h := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith : (1 : ℝ) / 2 ≤ 1 - p + ε)
      rwa [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two] at h
    have hJm : J ≤ m + 1 := by
      rw [hJ']
      apply Nat.floor_le_of_le
      have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast Nat.add_le_add_right hJm 1
  -- Step 4: arithmetic.
  have hfinal := hn₃ (m + 1) hn₃'
  push_cast at hfinal hJ1
  have hX : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) * (1 + Real.sqrt (m + 1) / K) := by positivity
  have hmax : max (t / ν) T₀ ≤ t / ν + T₀ :=
    max_le_add_of_nonneg (by positivity) hT₀pos.le
  have h9 : bernProb p D ≤ (1 - p + ε) ^ (m + 1) + L * T₀ +
      ((m : ℝ) + 1 + 1) * ((1 / 2) ^ (m + 1) * (1 + Real.sqrt (m + 1) / K)) + L * (t / ν) := by
    have h10 : L * max (t / ν) T₀ ≤ L * (t / ν + T₀) := by gcongr
    have h11 : ((J : ℝ) + 1) * ((1 / 2) ^ (m + 1) * (1 + Real.sqrt (m + 1) / K)) ≤
        ((m : ℝ) + 1 + 1) * ((1 / 2) ^ (m + 1) * (1 + Real.sqrt (m + 1) / K)) := by gcongr
    linarith
  have hδinv : 0 < 1 / δ := by positivity
  have hCt' : 1 / δ * (L * (t / ν)) ≤ max (1 / γ) (L / (δ * ν)) * t := by
    calc 1 / δ * (L * (t / ν)) = L / (δ * ν) * t := by field_simp
      _ ≤ max (1 / γ) (L / (δ * ν)) * t := by gcongr; exact le_max_right _ _
  have h12 : 1 / δ * bernProb p D ≤ 1 / δ * ((1 - p + ε) ^ (m + 1) + L * T₀ +
      ((m : ℝ) + 1 + 1) * ((1 / 2) ^ (m + 1) * (1 + Real.sqrt (m + 1) / K))) +
      1 / δ * (L * (t / ν)) := by
    rw [← mul_add]; gcongr
  calc _ ≤ _ := wProb_mono hq h1
    _ ≤ _ := wProb_union_le hq _ _
    _ ≤ (1 - p + ε) ^ (m + 1) + 1 / δ * bernProb p D := add_le_add h2 h3
    _ ≤ (1 - p + 2 * ε) ^ (m + 1) + max (1 / γ) (L / (δ * ν)) * t := by
      rw [hT₀] at h12
      linarith

/-- **Theorem A on the finite model.** For `0 < p ≤ 1/2` and `ε > 0` there are `N > 0` and
`C > 0` such that for `n ≥ N`, `s ∈ [-1, 0]` and `t > 0`, the probability that the shifted
Bernoulli(`p`) matrix `B + s J` maps some unit vector to a vector of norm at most `t / √n` is at
most `(1 - p + ε)^n + C t`. -/
theorem theoremA_finite {p ε : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, N ≤ n → ∀ s : ℝ, -1 ≤ s → s ≤ 0 →
      ∀ t : ℝ, 0 < t →
        bernProb p {b : Fin n × Fin n → Bool |
            HasSmallImage (shiftedMat s b) (unitSphere n) (t / Real.sqrt n)} ≤
          (1 - p + ε) ^ n + C * t := by
  set ε' := min (ε / 2) (p / 2) with hε'
  have hε'₀ : 0 < ε' := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN, C, hC, h⟩ := theoremA_core hp₀ hp₁ hε'₀ (min_le_right _ _)
  refine ⟨N, hN, C, hC, fun n hn s hs₁ hs₀ t ht => (h n hn s hs₁ hs₀ t ht).trans ?_⟩
  gcongr
  · have : ε' ≤ p / 2 := min_le_right _ _
    linarith
  · have : ε' ≤ ε / 2 := min_le_left _ _
    linarith

end MathlibExt.Probability.RandomBernoulliMatrices
