/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.CircularRegression
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Circular regression loss for one-dimensional LWE

`Cslib.Crypto.CircularRegression.circularRegression_spec` proves invariance of the discrete
von Mises grid normalizer under integer-grid rotations, equivalence of likelihood and loss
ordering for integer candidates, the real loss bound and its equality characterization, and
attainment at the true secret for noiseless samples, under the stated prime-modulus, secret,
sample-congruence and positive-concentration hypotheses.

## Main results

- `Cslib.Crypto.CircularRegression.circularRegression_spec`

Sources: K. Lauter, C. Yuanchen Li, K. Maughan, R. Newton, and M. Srivastava,
"Machine Learning for Modular Multiplication", Research Directions in Number Theory,
Association for Women in Mathematics Series 39, Springer, 2026,
https://doi.org/10.1007/978-3-032-11183-8_9, Section 2 (Definition 1, Sections 2.1–2.3,
Figure 1); arXiv:2402.19254v1, https://arxiv.org/abs/2402.19254v1, Section 2
(Definition 1, Sections 2.1–2.3, Figure 2.1).
-/

@[expose] public section

namespace Cslib.Crypto.CircularRegression

open scoped BigOperators

private lemma cos_angle_modEq (p : ℕ) (hp : p ≠ 0) (x y : ℤ)
    (h : Int.ModEq (p : ℤ) x y) : Real.cos (angle p x) = Real.cos (angle p y) := by
  rcases Int.modEq_iff_add_fac.mp h with ⟨t, ht⟩
  have hr : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have ha : angle p y = angle p x + (t : ℝ) * (2 * Real.pi) := by
    rw [ht]
    simp only [angle, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
  rw [ha, Real.cos_add_int_mul_two_pi]

private lemma grid_normalizer_eq (p : ℕ) (hp : p ≠ 0) (κ : ℝ) (j : ℤ) :
    gridNormalizer p κ (angle p j) = gridNormalizer p κ 0 := by
  let : NeZero p := ⟨hp⟩
  let e : Fin p ≃ Fin p := (ZMod.finEquiv p).toEquiv.trans
    ((Equiv.subRight (j : ZMod p)).trans (ZMod.finEquiv p).symm.toEquiv)
  have hv (k : Fin p) : ((k.val : ℕ) : ZMod p) = ZMod.finEquiv p k := by
    cases p with
    | zero => exact (hp rfl).elim
    | succ n => exact Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have hc (k : Fin p) : Int.ModEq (p : ℤ) ((k.val : ℤ) - j) ((e k).val : ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simp only [Int.cast_sub, Int.cast_natCast, hv]
    simp [e]
  unfold gridNormalizer
  apply Fintype.sum_equiv e
  intro k
  unfold vonMisesDensity
  rw [sub_zero]
  have ha : angle p (k.val : ℤ) - angle p j = angle p ((k.val : ℤ) - j) := by
    simp only [angle, Int.cast_sub]
    ring
  rw [ha, cos_angle_modEq p hp _ _ (hc k)]

private lemma bessel_pos (κ : ℝ) : 0 < besselI0 κ := by
  apply div_pos _ (mul_pos (by norm_num) Real.pi_pos)
  apply intervalIntegral.intervalIntegral_pos_of_pos
  · exact (Real.continuous_exp.comp
      (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
  · intro x
    exact Real.exp_pos _
  · linarith [Real.pi_pos]

private lemma normalizer_pos (p : ℕ) (hp : 0 < p) (κ : ℝ) :
    0 < gridNormalizer p κ 0 := by
  unfold gridNormalizer
  apply Finset.sum_pos
  · intro k _
    exact div_pos (Real.exp_pos _) (mul_pos (mul_pos (by norm_num) Real.pi_pos) (bessel_pos κ))
  · exact ⟨⟨0, hp⟩, Finset.mem_univ _⟩

private lemma likelihood_eq {m : ℕ} (p : ℕ) (hp : p ≠ 0) (κ : ℝ)
    (a b : Fin m → ℤ) (s : ℤ) :
    gridLikelihood p κ a b s = Real.exp (-κ * loss p a b (s : ℝ)) /
      (2 * Real.pi * besselI0 κ * gridNormalizer p κ 0) ^ m := by
  unfold gridLikelihood gridMass vonMisesDensity
  simp_rw [grid_normalizer_eq p hp, div_div]
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum]
  congr 2
  simp only [loss, mul_neg, neg_mul, neg_neg]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  simp only [angle, Int.cast_mul]
  ring

private lemma loss_bound {m : ℕ} (p : ℕ) (a b : Fin m → ℤ) (s : ℝ) :
    -(m : ℝ) ≤ loss p a b s := by
  unfold loss
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Fin m) _ => Real.cos_le_one
      (angle p (b i) - (2 * Real.pi / (p : ℝ)) * (a i : ℝ) * s))
  simpa using neg_le_neg h

private lemma loss_eq_iff {m : ℕ} (p : ℕ) (a b : Fin m → ℤ) (s : ℝ) :
    loss p a b s = -(m : ℝ) ↔
      ∀ i, Real.cos (angle p (b i) - (2 * Real.pi / (p : ℝ)) * (a i : ℝ) * s) = 1 := by
  have h := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun (i : Fin m) _ => Real.cos_le_one
      (angle p (b i) - (2 * Real.pi / (p : ℝ)) * (a i : ℝ) * s))
  simpa [loss] using h

private lemma noiseless {m : ℕ} (p : ℕ) (hp : p ≠ 0) (a b e : Fin m → ℤ)
    (s₀ : ℤ) (hLWE : ∀ i, Int.ModEq (p : ℤ) (b i) (a i * s₀ + e i))
    (he : ∀ i, e i = 0) : loss p a b (s₀ : ℝ) = -(m : ℝ) := by
  apply (loss_eq_iff p a b _).mpr
  intro i
  have hc : Int.ModEq (p : ℤ) (b i - a i * s₀) 0 := by
    simpa [he i] using (hLWE i).sub (Int.ModEq.refl (a i * s₀))
  have ha : angle p (b i) - (2 * Real.pi / (p : ℝ)) * (a i : ℝ) * (s₀ : ℝ) =
      angle p (b i - a i * s₀) := by
    simp only [angle, Int.cast_sub, Int.cast_mul]
    ring
  rw [ha, cos_angle_modEq p hp _ _ hc]
  simp [angle]

private lemma ordering {m : ℕ} (p : ℕ) (hp : 0 < p) (κ : ℝ) (hκ : 0 < κ)
    (a b : Fin m → ℤ) (s s' : ℤ) :
    gridLikelihood p κ a b s ≤ gridLikelihood p κ a b s' ↔
      loss p a b (s' : ℝ) ≤ loss p a b (s : ℝ) := by
  have hd : 0 < (2 * Real.pi * besselI0 κ * gridNormalizer p κ 0) ^ m :=
    pow_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (bessel_pos κ))
      (normalizer_pos p hp κ)) _
  rw [likelihood_eq p (Nat.ne_of_gt hp), likelihood_eq p (Nat.ne_of_gt hp),
    div_le_div_iff_of_pos_right hd, Real.exp_le_exp]
  constructor <;> intro h <;> nlinarith

/-- **Circular regression loss for one-dimensional LWE.** For prime `p`, a secret `0 ≤ s₀ < p`,
and realized integer samples `bᵢ ≡ aᵢ s₀ + eᵢ (mod p)`, take the real objective
`L(s) = -∑ᵢ cos(yᵢ - (2π/p)aᵢs)` (`loss`), where `yᵢ = 2πbᵢ/p`, and its independent discrete von
Mises grid likelihood (`gridLikelihood`) with common concentration `κ > 0`. Angle
representatives enter only through periodic trigonometric functions.

For integer locations `μ = 2πj/p`, grid rotations permute the support, so the normalizer equals
its value at zero. For integer candidate secrets, a larger grid likelihood is equivalent to a
smaller loss. The loss is at least `-m`, with equality exactly when every cosine equals one. If
every error is zero, the loss at the true secret is `-m`.

Sources: K. Lauter, C. Yuanchen Li, K. Maughan, R. Newton, and M. Srivastava,
"Machine Learning for Modular Multiplication", Research Directions in Number Theory,
Association for Women in Mathematics Series 39, Springer, 2026,
https://doi.org/10.1007/978-3-032-11183-8_9, Section 2 (Definition 1, Sections 2.1–2.3,
Figure 1); arXiv:2402.19254v1, https://arxiv.org/abs/2402.19254v1, Section 2
(Definition 1, Sections 2.1–2.3, Figure 2.1). -/
public theorem circularRegression_spec {m : ℕ} (p : ℕ) (hp : Nat.Prime p)
    (a b e : Fin m → ℤ) (s₀ : ℤ) (hs₀ : 0 ≤ s₀ ∧ s₀ < (p : ℤ))
    (hLWE : ∀ i, Int.ModEq (p : ℤ) (b i) (a i * s₀ + e i))
    (κ : ℝ) (hκ : 0 < κ) :
    (∀ j : ℤ, gridNormalizer p κ (angle p j) = gridNormalizer p κ 0) ∧
    (∀ s s' : ℤ, gridLikelihood p κ a b s ≤ gridLikelihood p κ a b s' ↔
      loss p a b (s' : ℝ) ≤ loss p a b (s : ℝ)) ∧
    (∀ s : ℝ, -(m : ℝ) ≤ loss p a b s) ∧
    (∀ s : ℝ, loss p a b s = -(m : ℝ) ↔
      ∀ i, Real.cos (angle p (b i) - (2 * Real.pi / (p : ℝ)) * (a i : ℝ) * s) = 1) ∧
    ((∀ i, e i = 0) → loss p a b (s₀ : ℝ) = -(m : ℝ))
    := by
  rcases hs₀ with ⟨_, _⟩
  refine ⟨grid_normalizer_eq p hp.ne_zero κ,
    ordering p hp.pos κ hκ a b, loss_bound p a b, loss_eq_iff p a b, ?_⟩
  exact noiseless p hp.ne_zero a b e s₀ hLWE

end Cslib.Crypto.CircularRegression

end
