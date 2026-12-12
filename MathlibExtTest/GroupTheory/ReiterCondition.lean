/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.Interval
import MathlibExt.GroupTheory.LeftInvariantMeanFinite
import MathlibExt.GroupTheory.ReiterCondition

/-!
# Tests for Reiter's condition

What these tests cover:
* the forward direction on the finite group `S₃`, at `p = 2` and `p = 1`, from the
  invariant mean of a finite group;
* the backward direction on `S₃` at `p = 1` and at `p = 2`, with the exactly invariant uniform
  functions `1 / 6` and `1 / √6` of norm one, so no approximation is needed there;
* the backward direction at `p = 1` on the infinite group `Multiplicative ℤ`, where a finitely
  supported function of norm one is never exactly invariant: the normalized indicator of
  `[-N, N]` moves by at most `2 |k| / (2N + 1)` in `ℓ¹` under translation by `k`, and `N` is
  chosen from `F` and `ε`.

Not covered: the backward direction at `p ≠ 1` on an infinite group, and the forward direction
on an infinite group, since MathlibExt has no invariant mean on an infinite group to start from.
-/

open MetaMathlibExt MathlibExt.GroupTheory.ReiterConditionWanted
open scoped ENNReal

namespace MathlibExtTest.GroupTheory.ReiterCondition

-- S₃ is nonabelian of order six. A finite group admits a left-invariant mean, so the
-- forward direction yields Reiter's condition `(P_2)` for every finite set and `ε > 0`.
example (h2 : (2:ℝ≥0∞) < ∞) (F : Finset (Equiv.Perm (Fin 3))) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : lp (fun _ : Equiv.Perm (Fin 3) ↦ ℝ) 2,
      (Function.support f).Finite ∧ (∀ x, 0 ≤ f x) ∧ ‖f‖ = 1 ∧
        ∀ g ∈ F, ‖leftTranslate 2 h2 g f - f‖ < ε := by
  exact (nonempty_leftInvariantMean_iff_reiterCondition _ 2 h2).mp
    (nonempty_leftInvariantMean_of_finite _) F ε hε

-- In particular, `(P_2)` holds on the whole group with `ε = 1 / 2`.
example (h2 : (2:ℝ≥0∞) < ∞) :
    ∃ f : lp (fun _ : Equiv.Perm (Fin 3) ↦ ℝ) 2,
      (Function.support f).Finite ∧ (∀ x, 0 ≤ f x) ∧ ‖f‖ = 1 ∧
        ∀ g ∈ Finset.univ, ‖leftTranslate 2 h2 g f - f‖ < 1 / 2 := by
  exact (nonempty_leftInvariantMean_iff_reiterCondition _ 2 h2).mp
    (nonempty_leftInvariantMean_of_finite _) Finset.univ (1 / 2) (by norm_num)

-- The forward direction at `p = 1`: `(P_1)` holds on the whole group with `ε = 1 / 2`.
example (h1 : (1:ℝ≥0∞) < ∞) :
    ∃ f : lp (fun _ : Equiv.Perm (Fin 3) ↦ ℝ) 1,
      (Function.support f).Finite ∧ (∀ x, 0 ≤ f x) ∧ ‖f‖ = 1 ∧
        ∀ g ∈ Finset.univ, ‖leftTranslate 1 h1 g f - f‖ < 1 / 2 := by
  exact (nonempty_leftInvariantMean_iff_reiterCondition _ 1 h1).mp
    (nonempty_leftInvariantMean_of_finite _) Finset.univ (1 / 2) (by norm_num)

-- Backward direction at `p = 1` with an explicit witness: the uniform function `1 / 6`
-- on S₃ is exactly invariant under translation, so `.mpr` yields a left-invariant mean.
example (h1 : (1:ℝ≥0∞) < ∞) :
    Nonempty (LeftInvariantMean (Equiv.Perm (Fin 3))) := by
  apply (nonempty_leftInvariantMean_iff_reiterCondition _ 1 h1).mpr
  intro F ε hε
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  refine ⟨⟨fun _ ↦ (1 / 6 : ℝ), memℓp_gen ((hasSum_fintype _).summable)⟩,
    Set.finite_univ.subset (Set.subset_univ _), ?_, ?_, ?_⟩
  · intro x
    show (0 : ℝ) ≤ 1 / 6
    norm_num
  · have h1pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
    simp only [lp.norm_eq_tsum_rpow h1pos, ENNReal.toReal_one, div_one, Real.rpow_one]
    show (∑' _ : Equiv.Perm (Fin 3), ‖(1 / 6 : ℝ)‖) = 1
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), nsmul_eq_mul]
    norm_num
  · intro g hg
    have hfix : ∀ m : Memℓp (fun _ : Equiv.Perm (Fin 3) ↦ (1 / 6 : ℝ)) 1,
        leftTranslate 1 h1 g (⟨fun _ ↦ (1 / 6 : ℝ), m⟩ : lp _ 1) =
          ⟨fun _ ↦ (1 / 6 : ℝ), m⟩ := by
      intro m
      ext x
      rfl
    rw [hfix, sub_self, norm_zero]
    exact hε

-- Backward direction at `p = 2` with an explicit witness: the uniform function `1 / √6` on S₃
-- has `ℓ²` norm one and is exactly invariant under translation.
example (h2 : (2:ℝ≥0∞) < ∞) :
    Nonempty (LeftInvariantMean (Equiv.Perm (Fin 3))) := by
  apply (nonempty_leftInvariantMean_iff_reiterCondition _ 2 h2).mpr
  intro F ε hε
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  refine ⟨⟨fun _ ↦ (1 / Real.sqrt 6 : ℝ), memℓp_gen ((hasSum_fintype _).summable)⟩,
    Set.finite_univ.subset (Set.subset_univ _), ?_, ?_, ?_⟩
  · intro x
    show (0 : ℝ) ≤ 1 / Real.sqrt 6
    positivity
  · have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h6 : ‖(1 / Real.sqrt 6 : ℝ)‖ ^ (2 : ℝ≥0∞).toReal = 1 / 6 := by
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 6), div_pow, one_pow, hs]
    rw [lp.norm_eq_tsum_rpow h2pos]
    show (∑' _ : Equiv.Perm (Fin 3), ‖(1 / Real.sqrt 6 : ℝ)‖ ^ (2 : ℝ≥0∞).toReal) ^
      (1 / (2 : ℝ≥0∞).toReal) = 1
    rw [h6, tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    norm_num
  · intro g hg
    have hfix : ∀ m : Memℓp (fun _ : Equiv.Perm (Fin 3) ↦ (1 / Real.sqrt 6 : ℝ)) 2,
        leftTranslate 2 h2 g (⟨fun _ ↦ (1 / Real.sqrt 6 : ℝ), m⟩ : lp _ 2) =
          ⟨fun _ ↦ (1 / Real.sqrt 6 : ℝ), m⟩ := by
      intro m
      ext x
      rfl
    rw [hfix, sub_self, norm_zero]
    exact hε

/-! ### The backward direction on the infinite group `ℤ` -/

open Multiplicative

private theorem one_lt_top' : (1 : ℝ≥0∞) < ∞ := ENNReal.one_lt_top

/-- The `ℓ¹` norm is the sum of the absolute values. -/
private theorem norm_eq_tsum_abs {G : Type*} (u : lp (fun _ : G ↦ ℝ) 1) :
    ‖u‖ = ∑' x, |u x| := by
  have h1pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  simp only [lp.norm_eq_tsum_rpow h1pos, ENNReal.toReal_one, div_one, Real.rpow_one,
    Real.norm_eq_abs]

private theorem translate_apply {G : Type*} [Group G] (g : G) (u : lp (fun _ : G ↦ ℝ) 1)
    (x : G) : leftTranslate 1 one_lt_top' g u x = u (g⁻¹ * x) := rfl

private theorem translate_sub {G : Type*} [Group G] (g : G) (u v : lp (fun _ : G ↦ ℝ) 1) :
    leftTranslate 1 one_lt_top' g (u - v) =
      leftTranslate 1 one_lt_top' g u - leftTranslate 1 one_lt_top' g v := by
  ext x
  simp only [lp.coeFn_sub, Pi.sub_apply, translate_apply]

private theorem translate_mul {G : Type*} [Group G] (g h : G) (u : lp (fun _ : G ↦ ℝ) 1) :
    leftTranslate 1 one_lt_top' (g * h) u =
      leftTranslate 1 one_lt_top' g (leftTranslate 1 one_lt_top' h u) := by
  ext x
  simp only [translate_apply, mul_inv_rev, mul_assoc]

private theorem translate_one {G : Type*} [Group G] (u : lp (fun _ : G ↦ ℝ) 1) :
    leftTranslate 1 one_lt_top' 1 u = u := by
  ext x
  simp only [translate_apply, inv_one, one_mul]

/-- Translation is an isometry of `ℓ¹`. -/
private theorem norm_translate {G : Type*} [Group G] (g : G) (u : lp (fun _ : G ↦ ℝ) 1) :
    ‖leftTranslate 1 one_lt_top' g u‖ = ‖u‖ := by
  rw [norm_eq_tsum_abs, norm_eq_tsum_abs]
  exact (Equiv.mulLeft g⁻¹).tsum_eq (fun x ↦ |u x|)

/-- The normalized indicator of `[-N, N]`, as a function in `ℓ¹(ℤ)`. -/
private noncomputable def avg (N : ℕ) : lp (fun _ : Multiplicative ℤ ↦ ℝ) 1 :=
  ⟨fun x ↦ if toAdd x ∈ Finset.Icc (-(N : ℤ)) N then (1 / (2 * N + 1) : ℝ) else 0,
    memℓp_gen (summable_of_ne_finset_zero
      (s := (Finset.Icc (-(N : ℤ)) N).map ofAdd.toEmbedding) (fun x hx ↦ by
        have hx' : toAdd x ∉ Finset.Icc (-(N : ℤ)) N := fun h ↦
          hx (Finset.mem_map.2 ⟨toAdd x, h, rfl⟩)
        simp [hx']))⟩

private theorem avg_apply (N : ℕ) (x : Multiplicative ℤ) :
    avg N x = if toAdd x ∈ Finset.Icc (-(N : ℤ)) N then (1 / (2 * N + 1) : ℝ) else 0 := rfl

private theorem avg_nonneg (N : ℕ) (x : Multiplicative ℤ) : 0 ≤ avg N x := by
  rw [avg_apply]
  split_ifs <;> positivity

private theorem support_avg_finite (N : ℕ) : (Function.support (avg N)).Finite := by
  refine ((Finset.Icc (-(N : ℤ)) N).map ofAdd.toEmbedding).finite_toSet.subset ?_
  intro x hx
  rw [Function.mem_support, avg_apply] at hx
  split_ifs at hx with h
  · exact Finset.mem_coe.2 (Finset.mem_map.2 ⟨toAdd x, h, rfl⟩)
  · exact absurd rfl hx

private theorem norm_avg (N : ℕ) : ‖avg N‖ = 1 := by
  have hz : ∀ x ∉ (Finset.Icc (-(N : ℤ)) N).map ofAdd.toEmbedding, |avg N x| = 0 := by
    intro x hx
    have hx' : toAdd x ∉ Finset.Icc (-(N : ℤ)) N := fun h ↦
      hx (Finset.mem_map.2 ⟨toAdd x, h, rfl⟩)
    simp [avg_apply, hx']
  have hc : ∀ a ∈ Finset.Icc (-(N : ℤ)) N,
      |avg N (ofAdd.toEmbedding a)| = (1 / (2 * N + 1) : ℝ) := by
    intro a ha
    have ha' : toAdd (ofAdd.toEmbedding a) ∈ Finset.Icc (-(N : ℤ)) N := by simpa using ha
    rw [avg_apply]
    split_ifs
    exact abs_of_pos (by positivity)
  have hne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [norm_eq_tsum_abs, tsum_eq_sum hz, Finset.sum_map, Finset.sum_congr rfl hc,
    Finset.sum_const, Int.card_Icc, nsmul_eq_mul, hcard]
  push_cast
  exact mul_one_div_cancel hne

/-- `|a - b| ≤ c` for `a, b ∈ {0, c}`. -/
private theorem abs_sub_ite_le {c : ℝ} (hc : 0 ≤ c) {P Q : Prop} [Decidable P] [Decidable Q] :
    |(if P then c else 0) - (if Q then c else 0)| ≤ c := by
  split_ifs <;> simp [abs_of_nonneg hc, hc]

/-- Translation by one moves the averaging function by at most `2 / (2N + 1)` in `ℓ¹`: the two
functions differ only at `-N` and `N + 1`. -/
private theorem norm_step_le (N : ℕ) :
    ‖leftTranslate 1 one_lt_top' (ofAdd (1 : ℤ)) (avg N) - avg N‖ ≤ 2 / (2 * N + 1) := by
  have hz : ∀ x ∉ ({ofAdd (-(N : ℤ)), ofAdd ((N : ℤ) + 1)} : Finset (Multiplicative ℤ)),
      |(leftTranslate 1 one_lt_top' (ofAdd (1 : ℤ)) (avg N) - avg N) x| = 0 := by
    intro x hx
    have h1 : toAdd x ≠ -(N : ℤ) := fun h ↦ hx (by rw [← ofAdd_toAdd x, h]; simp)
    have h2 : toAdd x ≠ (N : ℤ) + 1 := fun h ↦ hx (by rw [← ofAdd_toAdd x, h]; simp)
    rw [lp.coeFn_sub, Pi.sub_apply, translate_apply, avg_apply, avg_apply, toAdd_mul,
      toAdd_inv, toAdd_ofAdd, abs_eq_zero, sub_eq_zero]
    simp only [Finset.mem_Icc]
    split_ifs with ha hb hb <;> first | rfl | (exfalso; omega)
  rw [norm_eq_tsum_abs, tsum_eq_sum hz]
  calc _ ≤ ({ofAdd (-(N : ℤ)), ofAdd ((N : ℤ) + 1)} : Finset (Multiplicative ℤ)).card •
          (1 / (2 * N + 1) : ℝ) :=
        Finset.sum_le_card_nsmul _ _ _ fun x _ ↦ by
          rw [lp.coeFn_sub, Pi.sub_apply, translate_apply, avg_apply, avg_apply]
          exact abs_sub_ite_le (by positivity)
    _ ≤ 2 * (1 / (2 * N + 1) : ℝ) := by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast Finset.card_le_two
    _ = 2 / (2 * N + 1) := by ring

private theorem norm_translate_natCast_sub_le (u : lp (fun _ : Multiplicative ℤ ↦ ℝ) 1)
    (k : ℕ) :
    ‖leftTranslate 1 one_lt_top' (ofAdd (k : ℤ)) u - u‖ ≤
      k * ‖leftTranslate 1 one_lt_top' (ofAdd (1 : ℤ)) u - u‖ := by
  induction k with
  | zero => simp [translate_one]
  | succ k ih =>
    have hk : (ofAdd ((k + 1 : ℕ) : ℤ) : Multiplicative ℤ) =
        ofAdd (1 : ℤ) * ofAdd (k : ℤ) := by
      rw [← ofAdd_add]
      congr 1
      push_cast
      ring
    have hsplit : leftTranslate 1 one_lt_top' (ofAdd ((k + 1 : ℕ) : ℤ)) u - u =
        leftTranslate 1 one_lt_top' (ofAdd (1 : ℤ))
            (leftTranslate 1 one_lt_top' (ofAdd (k : ℤ)) u - u) +
          (leftTranslate 1 one_lt_top' (ofAdd (1 : ℤ)) u - u) := by
      rw [translate_sub, hk, translate_mul]
      abel
    rw [hsplit]
    calc _ ≤ ‖leftTranslate 1 one_lt_top' (ofAdd (1 : ℤ))
            (leftTranslate 1 one_lt_top' (ofAdd (k : ℤ)) u - u)‖ +
          ‖leftTranslate 1 one_lt_top' (ofAdd (1 : ℤ)) u - u‖ := norm_add_le _ _
      _ = ‖leftTranslate 1 one_lt_top' (ofAdd (k : ℤ)) u - u‖ +
          ‖leftTranslate 1 one_lt_top' (ofAdd (1 : ℤ)) u - u‖ := by rw [norm_translate]
      _ ≤ k * ‖leftTranslate 1 one_lt_top' (ofAdd (1 : ℤ)) u - u‖ +
          ‖leftTranslate 1 one_lt_top' (ofAdd (1 : ℤ)) u - u‖ := add_le_add ih le_rfl
      _ = ((k + 1 : ℕ) : ℝ) * ‖leftTranslate 1 one_lt_top' (ofAdd (1 : ℤ)) u - u‖ := by
          push_cast
          ring

private theorem norm_translate_sub_le (u : lp (fun _ : Multiplicative ℤ ↦ ℝ) 1) (k : ℤ) :
    ‖leftTranslate 1 one_lt_top' (ofAdd k) u - u‖ ≤
      k.natAbs * ‖leftTranslate 1 one_lt_top' (ofAdd (1 : ℤ)) u - u‖ := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using norm_translate_natCast_sub_le u n
  · have hneg : ‖leftTranslate 1 one_lt_top' (ofAdd (-(n : ℤ))) u - u‖ =
        ‖leftTranslate 1 one_lt_top' (ofAdd (n : ℤ)) u - u‖ := by
      rw [← norm_translate (ofAdd (n : ℤ))
          (leftTranslate 1 one_lt_top' (ofAdd (-(n : ℤ))) u - u),
        translate_sub, ← translate_mul,
        show ofAdd (n : ℤ) * ofAdd (-(n : ℤ)) = (1 : Multiplicative ℤ) by simp,
        translate_one, norm_sub_rev]
    rw [hneg, Int.natAbs_neg]
    simpa using norm_translate_natCast_sub_le u n

-- Backward direction at `p = 1` on the infinite group `ℤ`, with genuine approximation: no
-- finitely supported function of norm one is invariant, but the normalized indicator of
-- `[-N, N]` is `ε`-invariant on `F` once `N > 2 K / ε`, where `K` bounds `|k|` on `F`.
example : Nonempty (LeftInvariantMean (Multiplicative ℤ)) := by
  apply (nonempty_leftInvariantMean_iff_reiterCondition _ 1 one_lt_top').mpr
  intro F ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ g ∈ F, (toAdd g).natAbs ≤ K :=
    ⟨F.sup fun g ↦ (toAdd g).natAbs, fun g hg ↦ Finset.le_sup (f := fun g ↦ (toAdd g).natAbs) hg⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (K : ℝ) / ε)
  have hN' : 2 * (K : ℝ) < N * ε := (div_lt_iff₀ hε).1 hN
  refine ⟨avg N, support_avg_finite N, avg_nonneg N, norm_avg N, fun g hg ↦ ?_⟩
  calc ‖leftTranslate 1 one_lt_top' g (avg N) - avg N‖
      ≤ (toAdd g).natAbs * ‖leftTranslate 1 one_lt_top' (ofAdd (1 : ℤ)) (avg N) - avg N‖ :=
        norm_translate_sub_le (avg N) (toAdd g)
    _ ≤ K * (2 / (2 * N + 1)) :=
        mul_le_mul (by exact_mod_cast hK g hg) (norm_step_le N) (norm_nonneg _) (by positivity)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [hN', hε, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

end MathlibExtTest.GroupTheory.ReiterCondition
