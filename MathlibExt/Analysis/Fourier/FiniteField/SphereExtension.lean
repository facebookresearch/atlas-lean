/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Finite-field Fourier extension for spheres of primitive radius

For the sphere of quadratic radius `g`, the Fourier extension of `f` is the average of
`χ (m ⬝ᵥ x) * f x` over sphere points `x`. This file proves the uniform extension estimate
from normalized `Lᵖ` on the sphere to counting `L⁴` on the ambient vector space.

Adapted from this repository's formalization of Doowon Koh, Thang Pham and Le Anh Vinh's paper
*Extension theorems and a connection to the Erdős–Falconer distance problem over finite fields*,
arXiv:1809.08699v9, Theorem 1.10, in
`FormalizedPapers/Analysis/KohPhamVinh2018/FiniteFieldExtension/PrimitiveSpheres.lean`.
-/

namespace FiniteField

open scoped BigOperators ComplexConjugate ENNReal
open Finset

universe u

@[expose] public section

/-- The finite set of vectors `x` with quadratic radius `x ⬝ᵥ x = g`. -/
def spherePoints {F : Type*} [Field F] [Fintype F] [DecidableEq F] (d : ℕ) (g : F) :
    Finset (Fin d → F) :=
  univ.filter (fun x => x ⬝ᵥ x = g)

/-- The normalized Fourier extension of `f` from the sphere of quadratic radius `g`,
using the additive character `χ` and the phase `m ⬝ᵥ x`. It is zero for an empty sphere. -/
noncomputable def sphereExtension {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (g : F) (χ : AddChar F ℂ) (f : (Fin d → F) → ℂ) (m : Fin d → F) : ℂ :=
  ((spherePoints d g).card : ℂ)⁻¹ * ∑ x ∈ spherePoints d g, χ (m ⬝ᵥ x) * f x

/-- The `p`-th root of the average of `‖f x‖ ^ p` over the sphere of quadratic radius `g`.
For `1 ≤ p` and a nonempty sphere, this is the `Lᵖ` norm of the restriction of `f` with
respect to normalized counting measure. The formula uses Lean's totalized inverse and powers. -/
noncomputable def sphereLpNorm {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (g : F) (p : ℝ) (f : (Fin d → F) → ℂ) : ℝ :=
  (((spherePoints d g).card : ℝ)⁻¹ * ∑ x ∈ spherePoints d g, ‖f x‖ ^ p) ^ (1 / p)

end

/-- Sphere membership is the corresponding self dot product equation. -/
@[simp]
public theorem mem_spherePoints {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    {g : F} {x : Fin d → F} : x ∈ spherePoints d g ↔ x ⬝ᵥ x = g := by
  simp [spherePoints]

/-- At zero frequency, Fourier extension is the normalized sum of the input over the sphere. -/
public theorem sphereExtension_apply_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (g : F) (χ : AddChar F ℂ) (f : (Fin d → F) → ℂ) :
    sphereExtension g χ f 0 = ((spherePoints d g).card : ℂ)⁻¹ * ∑ x ∈ spherePoints d g, f x := by
  simp [sphereExtension]

/-- The normalized power average depends only on the restriction of the input to the sphere. -/
public theorem sphereLpNorm_congr {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    {g : F} {p : ℝ} {f f' : (Fin d → F) → ℂ}
    (h : ∀ x ∈ spherePoints d g, f x = f' x) : sphereLpNorm g p f = sphereLpNorm g p f' := by
  unfold sphereLpNorm
  congr 2
  exact Finset.sum_congr rfl (fun x hx => by rw [h x hx])

noncomputable section

private def countingFourNorm {α : Type*} [Fintype α] (f : α → ℂ) : ℝ :=
  (∑ x, ‖f x‖ ^ 4) ^ (1 / 4 : ℝ)

private abbrev quadraticValue {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) : F :=
  x ⬝ᵥ x

private theorem quadraticValue_eq_sum_sq {F : Type*} [Field F] {d : ℕ} (x : Fin d → F) :
    quadraticValue x = ∑ i, x i ^ 2 := by
  simp only [quadraticValue, dotProduct, pow_two]

namespace SphereProof

private def eta {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

private lemma eta_apply {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (a : F) :
    eta a = (quadraticChar F a : ℂ) := rfl

private lemma eta_sq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {a : F} (ha : a ≠ 0) : eta a ^ 2 = 1 := by
  rw [eta_apply, ← Int.cast_pow, quadraticChar_sq_one ha, Int.cast_one]

private lemma eta_nonsquare {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {a : F} (ha : ¬ IsSquare a) : eta a = -1 := by
  rw [eta_apply, quadraticChar_neg_one_iff_not_isSquare.mpr ha]
  norm_num

private lemma eta_nontrivial {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) :
    (eta : MulChar F ℂ) ≠ 1 := by
  exact (MulChar.ringHomComp_ne_one_iff (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℂ))).mpr
    (quadraticChar_ne_one hF)

private lemma eta_quadratic {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] : (eta : MulChar F ℂ).IsQuadratic :=
  (quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)

private lemma not_isSquare_of_isPrimitiveRoot {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {g : F}
    (hg : IsPrimitiveRoot g (Fintype.card F - 1)) : ¬ IsSquare g := by
  have : NeZero (Fintype.card F - 1) :=
    ⟨(Nat.sub_pos_of_lt Fintype.one_lt_card).ne'⟩
  intro h
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
  have ha0 : a ≠ 0 := by rintro rfl; exact ha IsSquare.zero
  obtain ⟨n, _, rfl⟩ := hg.eq_pow_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one a ha0)
  exact ha (h.pow n)

private lemma char_sum_indicator {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (χ : AddChar F ℂ) (hχ : χ ≠ 1) (a : F) :
    ∑ t : F, χ (t * a) = (Fintype.card F : ℂ) * if a = 0 then 1 else 0 := by
  classical
  rw [AddChar.sum_mulShift a (AddChar.IsPrimitive.of_ne_one hχ)]
  split_ifs <;> ring

private lemma char_sum_squares {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2)
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) :
    ∑ x : F, χ (x ^ 2) = gaussSum eta χ := by
  have hf : ∑ a : F, ∑ x : F with x ^ 2 = a, χ a = ∑ x : F, χ (x ^ 2) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    simp
  rw [← hf]
  have hc (a : F) : ((univ.filter (fun x : F => x ^ 2 = a)).card : ℂ) = eta a + 1 := by
    have h := quadraticChar_card_sqrts hF a
    have h' : ((univ.filter (fun x : F => x ^ 2 = a)).card : ℤ) =
        quadraticChar F a + 1 := by simpa using h
    rw [eta_apply]
    exact_mod_cast h'
  simp_rw [Finset.sum_const, nsmul_eq_mul, hc, add_mul, one_mul]
  rw [Finset.sum_add_distrib, AddChar.sum_eq_zero_of_ne_one hχ, add_zero]
  rfl

private lemma char_sum_scaled_squares {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2)
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) {a : F} (ha : a ≠ 0) :
    ∑ x : F, χ (a * x ^ 2) = eta a * gaussSum eta χ := by
  have h := char_sum_squares hF (χ.mulShift a) (AddChar.IsPrimitive.of_ne_one hχ ha)
  change (∑ x : F, χ (a * x ^ 2)) = _ at h
  rw [h]
  have h' := gaussSum_mulShift_eq eta χ (Units.mk0 a ha)
  simpa [eta_quadratic.inv] using h'

private lemma char_sum_quadratic {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2)
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) {a : F} (ha : a ≠ 0) (b : F) :
    ∑ x : F, χ (a * x ^ 2 + b * x) =
      χ (-(b ^ 2 / (4 * a))) * eta a * gaussSum eta χ := by
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hfour : (4 : F) ≠ 0 := by simpa only [show (4 : F) = 2 * 2 by ring] using mul_ne_zero htwo htwo
  have hcalc (x : F) : a * x ^ 2 + b * x =
      -(b ^ 2 / (4 * a)) + a * (x + b / (2 * a)) ^ 2 := by
    field_simp
    ring
  simp_rw [hcalc, AddChar.map_add_eq_mul]
  rw [← Finset.mul_sum]
  have ht := Fintype.sum_bijective (fun x : F => x + b / (2 * a))
    (AddGroup.addRight_bijective _) (fun x => χ (a * (x + b / (2 * a)) ^ 2))
    (fun x => χ (a * x ^ 2)) (fun _ => rfl)
  rw [ht, char_sum_scaled_squares hF χ hχ ha, mul_assoc]

private lemma char_sum_fin {F : Type*} [Field F]
    {ι : Type*} (χ : AddChar F ℂ) (s : Finset ι) (f : ι → F) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih => simp [ha, AddChar.map_add_eq_mul, ih]

private lemma char_sum_dot {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℕ} (χ : AddChar F ℂ) (hχ : χ ≠ 1)
    (v : Fin d → F) :
    ∑ x : Fin d → F, χ (dotProduct x v) =
      (Fintype.card F : ℂ) ^ d * if v = 0 then 1 else 0 := by
  simp_rw [dotProduct, char_sum_fin]
  rw [← Fintype.prod_sum (fun i t => χ (t * v i))]
  simp_rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hχ)]
  by_cases hv : v = 0
  · simp [hv]
  · have he : ∃ i, v i ≠ 0 := by simpa [funext_iff] using hv
    obtain ⟨i, hi⟩ := he
    rw [ite_eq_right hv, mul_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

private lemma gauss_fourth {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2)
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) :
    gaussSum eta χ ^ 4 = (Fintype.card F : ℂ) ^ 2 := by
  calc
    gaussSum eta χ ^ 4 = (gaussSum eta χ ^ 2) ^ 2 := by ring
    _ = (eta (-1 : F) * (Fintype.card F : ℂ)) ^ 2 := by
      rw [gaussSum_sq (eta_nontrivial hF) eta_quadratic (AddChar.IsPrimitive.of_ne_one hχ)]
    _ = (Fintype.card F : ℂ) ^ 2 := by rw [mul_pow, eta_sq (neg_ne_zero.mpr one_ne_zero), one_mul]

private lemma char_sum_diagonal {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (hF : ringChar F ≠ 2)
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) (a b : Fin n → F) (ha : ∀ i, a i ≠ 0) :
    ∑ x : Fin n → F, χ (∑ i, (a i * x i ^ 2 + b i * x i)) =
      χ (∑ i, -(b i ^ 2 / (4 * a i))) * (∏ i, eta (a i)) * gaussSum eta χ ^ n := by
  simp_rw [char_sum_fin]
  rw [← Fintype.prod_sum (fun i t => χ (a i * t ^ 2 + b i * t))]
  simp_rw [char_sum_quadratic hF χ hχ (ha _)]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp

private lemma sphere_size_complex {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2)
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) (k : ℕ) {g : F}
    (hg : ¬ IsSquare g) :
    ((spherePoints (4 * k + 1) g).card : ℂ) =
      (Fintype.card F : ℂ) ^ (4 * k) - (Fintype.card F : ℂ) ^ (2 * k) := by
  classical
  have hg0 : g ≠ 0 := by rintro rfl; exact hg IsSquare.zero
  have hq : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hG := gaussSum_sq (eta_nontrivial hF) eta_quadratic (AddChar.IsPrimitive.of_ne_one hχ)
  have he : eta (-g) * eta (-1 : F) = -1 := by
    rw [← map_mul, show (-g) * (-1) = g by ring, eta_nonsquare hg]
  have hsum : (Fintype.card F : ℂ) * ((spherePoints (4 * k + 1) g).card : ℂ) =
      ∑ t : F, χ (-t * g) * ∑ x : Fin (4 * k + 1) → F, χ (t * quadraticValue x) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hind (x : Fin (4 * k + 1) → F) :
        ∑ t : F, χ (-t * g) * χ (t * quadraticValue x) =
          (Fintype.card F : ℂ) * if quadraticValue x = g then 1 else 0 := by
      simp_rw [← AddChar.map_add_eq_mul, show ∀ t : F, -t * g + t * quadraticValue x =
        t * (quadraticValue x - g) by intro t; ring]
      rw [char_sum_indicator χ hχ]
      simp only [sub_eq_zero]
    simp_rw [hind]
    rw [← Finset.mul_sum]
    congr 1
    simp only [sum_boole, Nat.cast_inj]
    congr 1
  have ht (t : F) (ht : t ≠ 0) :
      ∑ x : Fin (4 * k + 1) → F, χ (t * quadraticValue x) =
        eta t * gaussSum eta χ ^ (4 * k + 1) := by
    simp_rw [quadraticValue_eq_sum_sq, Finset.mul_sum, char_sum_fin]
    rw [← Fintype.prod_sum (fun (_ : Fin (4 * k + 1)) x => χ (t * x ^ 2))]
    simp_rw [char_sum_scaled_squares hF χ hχ ht]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    rw [pow_add, pow_mul, show eta t ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by rfl,
      pow_mul, eta_sq ht, one_pow], one_pow, one_mul, pow_one]
  have ht0 : χ (-(0 : F) * g) * (∑ x : Fin (4 * k + 1) → F, χ (0 * quadraticValue x)) =
      (Fintype.card F : ℂ) ^ (4 * k + 1) := by simp
  have hex : ∑ t : F, χ (-t * g) * ∑ x : Fin (4 * k + 1) → F, χ (t * quadraticValue x) =
      (Fintype.card F : ℂ) ^ (4 * k + 1) +
        (∑ t : F, eta t * χ ((-g) * t)) * gaussSum eta χ ^ (4 * k + 1) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)), ht0]
    rw [add_comm]
    congr 1
    rw [Finset.sum_mul]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F))]
    simp only [MulChar.map_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro t ht'
    rw [ht t (Finset.ne_of_mem_erase ht')]
    rw [show -t * g = -g * t by ring]
    ring
  have hs : ∑ t : F, eta t * χ ((-g) * t) = eta (-g) * gaussSum eta χ := by
    have hh := gaussSum_mulShift_eq eta χ (Units.mk0 (-g) (neg_ne_zero.mpr hg0))
    simpa [gaussSum, AddChar.mulShift_apply, eta_quadratic.inv] using hh
  rw [hex, hs] at hsum
  have hpow : gaussSum eta χ ^ (4 * k + 1) =
      (Fintype.card F : ℂ) ^ (2 * k) * gaussSum eta χ := by
    rw [pow_add, pow_mul, gauss_fourth hF χ hχ, ← pow_mul, pow_one]
  rw [hpow] at hsum
  have hh : eta (-g) * gaussSum eta χ *
      ((Fintype.card F : ℂ) ^ (2 * k) * gaussSum eta χ) =
      -(Fintype.card F : ℂ) ^ (2 * k + 1) := by
    calc
      _ = (Fintype.card F : ℂ) ^ (2 * k) * eta (-g) * gaussSum eta χ ^ 2 := by ring
      _ = _ := by rw [hG]; rw [mul_assoc, ← mul_assoc (eta (-g)), he]; ring
  rw [hh] at hsum
  apply mul_left_cancel₀ hq
  rw [hsum]
  ring

section Fourier

private def fourier {G M : Type*} [AddCommGroup G] [Fintype G]
    (K : M → AddChar G ℂ) (f : G → ℂ) (m : M) : ℂ :=
  ∑ x, K m x * f x

private lemma norm_sq_expand {G I : Type*} [AddCommGroup G] [Fintype I]
    [Finite G] (K : AddChar G ℂ) (u : I → G) (w : I → ℂ) :
    (‖∑ i, K (u i) * w i‖ ^ 2 : ℂ) =
      ∑ i, ∑ j, K (u i - u j) * (w i * conj (w j)) := by
  cases nonempty_fintype G
  rw [← Complex.mul_conj']
  simp only [map_sum, map_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  ring

private lemma sum_norm_sq_expand {G M I : Type*} [AddCommGroup G] [Fintype M] [Fintype I]
    [Finite G] [DecidableEq G] (K : M → AddChar G ℂ) (Q : ℝ)
    (hK : ∀ x, ∑ m, K m x = (Q : ℂ) * if x = 0 then 1 else 0)
    (u : I → G) (w : I → ℂ) :
    ((∑ m, ‖∑ i, K m (u i) * w i‖ ^ 2 : ℝ) : ℂ) =
      (Q : ℂ) * ∑ i, ∑ j, if u i = u j then w i * conj (w j) else 0 := by
  cases nonempty_fintype G
  push_cast
  simp_rw [norm_sq_expand]
  rw [Finset.sum_comm]
  apply Eq.trans _ (Finset.mul_sum ..).symm
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_mul, hK]
  simp only [sub_eq_zero]
  split_ifs <;> ring

private lemma parseval_injective {G M I : Type*} [AddCommGroup G] [Fintype M] [Fintype I]
    [Finite G] [DecidableEq G] (K : M → AddChar G ℂ) (Q : ℝ)
    (hK : ∀ x, ∑ m, K m x = (Q : ℂ) * if x = 0 then 1 else 0)
    (u : I → G) (hu : Function.Injective u) (w : I → ℂ) :
    ∑ m, ‖∑ i, K m (u i) * w i‖ ^ 2 = Q * ∑ i, ‖w i‖ ^ 2 := by
  cases nonempty_fintype G
  classical
  apply Complex.ofReal_injective
  rw [sum_norm_sq_expand K Q hK u w]
  simp_rw [hu.eq_iff]
  simp [← Complex.mul_conj', Complex.ofReal_sum]

private lemma inverse_sum {G M : Type*} [AddCommGroup G] [Fintype G] [Fintype M]
    [DecidableEq G] (K : M → AddChar G ℂ) (Q : ℝ)
    (hK : ∀ x, ∑ m, K m x = (Q : ℂ) * if x = 0 then 1 else 0)
    (f : G → ℂ) (x : G) :
    ∑ m, fourier K f m * K m (-x) = (Q : ℂ) * f x := by
  simp_rw [fourier, Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (y : G) (m : M) : K m y * f y * K m (-x) = K m (y - x) * f y := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
  simp_rw [he, ← Finset.sum_mul, hK, sub_eq_zero]
  simp

end Fourier

private def vectorChar {F : Type*} [Field F]
    {d : ℕ} (χ : AddChar F ℂ) (m : Fin d → F) : AddChar (Fin d → F) ℂ where
  toFun x := χ (dotProduct m x)
  map_zero_eq_one' := by simp [dotProduct]
  map_add_eq_mul' x y := by
    simp [dotProduct, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

private lemma vectorChar_orthogonality {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℕ}
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) (x : Fin d → F) :
    ∑ m, vectorChar χ m x = ((Fintype.card F : ℝ) ^ d : ℂ) * if x = 0 then 1 else 0 := by
  change (∑ m, χ (dotProduct m x)) = _
  simpa only [Complex.ofReal_pow, Complex.ofReal_natCast] using char_sum_dot χ hχ x

private def coneValue {F : Type*} [Field F]
    {d : ℕ} (g : F) (x : (Fin d → F) × F) : F :=
  quadraticValue x.1 - g * x.2 ^ 2

private def coneChar {F : Type*} [Field F]
    {d : ℕ} (χ : AddChar F ℂ) (m : (Fin d → F) × F) :
    AddChar ((Fin d → F) × F) ℂ where
  toFun x := χ (dotProduct m.1 x.1 + m.2 * x.2)
  map_zero_eq_one' := by simp [dotProduct]
  map_add_eq_mul' x y := by
    have h : dotProduct m.1 (x + y).1 + m.2 * (x + y).2 =
        (dotProduct m.1 x.1 + m.2 * x.2) + (dotProduct m.1 y.1 + m.2 * y.2) := by
      simp [dotProduct, mul_add, Finset.sum_add_distrib]; ring
    rw [h, AddChar.map_add_eq_mul]

private lemma coneChar_orthogonality {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℕ}
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) (x : (Fin d → F) × F) :
    ∑ m, coneChar χ m x = ((Fintype.card F : ℝ) ^ (d + 1) : ℂ) * if x = 0 then 1 else 0 := by
  simp only [coneChar, AddChar.coe_mk, Fintype.sum_prod_type, AddChar.map_add_eq_mul]
  simp_rw [← Finset.mul_sum, AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hχ)]
  rw [← Finset.sum_mul, char_sum_dot χ hχ]
  by_cases hx : x.1 = 0 <;> by_cases ht : x.2 = 0
  all_goals simp [hx, ht, Prod.ext_iff, pow_succ]

private lemma cone_fourier {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2)
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) (k : ℕ) {g : F} (hg : ¬ IsSquare g)
    (m : (Fin (4 * k + 1) → F) × F) :
    fourier (coneChar χ) (fun x => if coneValue g x = 0 then 1 else 0) m =
      (Fintype.card F : ℂ) ^ (4 * k + 1) * (if m = 0 then 1 else 0) +
      (Fintype.card F : ℂ) ^ (2 * k) -
      (Fintype.card F : ℂ) ^ (2 * k + 1) *
        (if quadraticValue m.1 - m.2 ^ 2 / g = 0 then 1 else 0) := by
  have hg0 : g ≠ 0 := by rintro rfl; exact hg IsSquare.zero
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hfour : (4 : F) ≠ 0 := by simpa [show (4 : F) = 2 * 2 by ring] using mul_ne_zero htwo htwo
  have hq : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcalc (t : F) (ht : t ≠ 0) :
      ∑ x : (Fin (4 * k + 1) → F) × F,
        χ (dotProduct m.1 x.1 + m.2 * x.2 + t * coneValue g x) =
      -(Fintype.card F : ℂ) ^ (2 * k + 1) *
        χ (-(quadraticValue m.1 - m.2 ^ 2 / g) / (4 * t)) := by
    have hs (x : Fin (4 * k + 1) → F) (s : F) :
        dotProduct m.1 x + m.2 * s + t * coneValue g (x,s) =
        (∑ i, (t * x i ^ 2 + m.1 i * x i)) + ((-t * g) * s ^ 2 + m.2 * s) := by
      simp [dotProduct, coneValue, quadraticValue_eq_sum_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    simp only [Fintype.sum_prod_type, hs, AddChar.map_add_eq_mul]
    rw [← Finset.sum_mul_sum]
    rw [char_sum_diagonal hF χ hχ (fun _ => t) m.1 (fun _ => ht)]
    simp_rw [← AddChar.map_add_eq_mul]
    rw [char_sum_quadratic hF χ hχ (mul_ne_zero (neg_ne_zero.mpr ht) hg0)]
    have he : (∏ _i : Fin (4 * k + 1), eta t) * eta (-t * g) = eta (-g) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show -t * g = t * (-g) by ring, map_mul, ← mul_assoc, ← pow_succ]
      rw [show 4 * k + 1 + 1 = 2 * (2 * k + 1) by omega, pow_mul, eta_sq ht, one_pow, one_mul]
    have hphase : (∑ i, -(m.1 i ^ 2 / (4 * t))) + -(m.2 ^ 2 / (4 * (-t * g))) =
        -(quadraticValue m.1 - m.2 ^ 2 / g) / (4 * t) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_div]
      simp only [quadraticValue_eq_sum_sq]
      field_simp
      ring
    have hpower : eta (-g) * gaussSum eta χ ^ (4 * k + 2) =
        -(Fintype.card F : ℂ) ^ (2 * k + 1) := by
      rw [pow_add, pow_mul, gauss_fourth hF χ hχ, ← pow_mul,
        gaussSum_sq (eta_nontrivial hF) eta_quadratic (AddChar.IsPrimitive.of_ne_one hχ)]
      have hh : eta (-g) * eta (-1 : F) = -1 := by
        rw [← map_mul, show (-g) * (-1) = g by ring, eta_nonsquare hg]
      calc
        _ = (eta (-g) * eta (-1 : F)) * (Fintype.card F : ℂ) ^ (2 * k + 1) := by ring
        _ = _ := by rw [hh]; ring
    calc
      _ = (χ (∑ i, -(m.1 i ^ 2 / (4 * t))) * χ (-(m.2 ^ 2 / (4 * (-t * g))))) *
          ((∏ _i : Fin (4 * k + 1), eta t) * eta (-t * g)) *
          gaussSum eta χ ^ (4 * k + 2) := by ring
      _ = _ := by rw [← AddChar.map_add_eq_mul, hphase, he, mul_assoc, hpower]; ring
  have hsum : (Fintype.card F : ℂ) *
      fourier (coneChar χ) (fun x => if coneValue g x = 0 then 1 else 0) m =
      ∑ t : F, ∑ x : (Fin (4 * k + 1) → F) × F,
        χ (dotProduct m.1 x.1 + m.2 * x.2 + t * coneValue g x) := by
    simp_rw [AddChar.map_add_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, char_sum_indicator χ hχ]
    simp [fourier, coneChar, Finset.mul_sum, AddChar.map_add_eq_mul, mul_comm]
  have hz : ∑ x : (Fin (4 * k + 1) → F) × F,
      χ (dotProduct m.1 x.1 + m.2 * x.2 + (0 : F) * coneValue g x) =
      (Fintype.card F : ℂ) ^ (4 * k + 2) * if m = 0 then 1 else 0 := by
    have hc := coneChar_orthogonality χ hχ m
    simpa only [coneChar, AddChar.coe_mk, dotProduct_comm, mul_comm m.2,
      add_zero, zero_mul, Nat.add_assoc, show 1 + 1 = 2 by rfl, Complex.ofReal_pow,
      Complex.ofReal_natCast] using hc
  have hrec : ∑ t : F, χ (-(quadraticValue m.1 - m.2 ^ 2 / g) / (4 * t)) =
      (Fintype.card F : ℂ) * if quadraticValue m.1 - m.2 ^ 2 / g = 0 then 1 else 0 := by
    have he := Fintype.sum_bijective (fun t : F => t⁻¹) inv_involutive.bijective
      (fun t => χ (t⁻¹ * (-(quadraticValue m.1 - m.2 ^ 2 / g) / 4)))
      (fun t => χ (t * (-(quadraticValue m.1 - m.2 ^ 2 / g) / 4))) (fun _ => rfl)
    have hh (t : F) : -(quadraticValue m.1 - m.2 ^ 2 / g) / (4 * t) =
        t⁻¹ * (-(quadraticValue m.1 - m.2 ^ 2 / g) / 4) := by simp [div_eq_mul_inv]; ring
    simp_rw [hh]
    rw [he, char_sum_indicator χ hχ]
    simp only [div_eq_zero_iff, neg_eq_zero, hfour, or_false]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)), hz] at hsum
  have hn := Finset.sum_congr rfl (fun t (ht : t ∈ univ.erase (0 : F)) =>
    hcalc t (Finset.ne_of_mem_erase ht))
  rw [hn, ← Finset.mul_sum] at hsum
  have hrem : ∑ t ∈ univ.erase (0 : F), χ (-(quadraticValue m.1 - m.2 ^ 2 / g) / (4 * t)) =
      (Fintype.card F : ℂ) * (if quadraticValue m.1 - m.2 ^ 2 / g = 0 then 1 else 0) - 1 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : F)), hrec]
    simp
  rw [hrem] at hsum
  apply mul_left_cancel₀ hq
  rw [hsum]
  ring

section Spectral

private lemma spectral_pair_identity {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq G]
    (K : G → AddChar G ℂ) (Q : ℝ)
    (hK : ∀ x, ∑ m, K m x = (Q : ℂ) * if x = 0 then 1 else 0)
    (h : G → ℝ) (H : G → ℝ) (hH : ∀ m, fourier K (fun x => (h x : ℂ)) m = H m)
    (u : I → G) :
    Q * (∑ i, ∑ j, h (u j - u i)) = ∑ m, H m * ‖∑ i, K m (u i)‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [Finset.mul_sum]
  have hinv (i j : I) := inverse_sum K Q hK (fun x => (h x : ℂ)) (u j - u i)
  simp_rw [← hinv]
  simp_rw [neg_sub, hH]
  simp_rw [Finset.sum_comm (s := (univ : Finset I)) (t := (univ : Finset G))]
  apply Finset.sum_congr rfl
  intro m hm
  simp_rw [← Finset.mul_sum]
  congr 1
  simpa only [mul_one, map_one] using (norm_sq_expand (K m) u (fun _ => 1)).symm

private lemma spectral_pair_bound {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq G]
    (K : G → AddChar G ℂ) (Q D L : ℝ) (hQ : 0 < Q)
    (hK : ∀ x, ∑ m, K m x = (Q : ℂ) * if x = 0 then 1 else 0)
    (hzero : ∀ x, K 0 x = 1)
    (h : G → ℝ) (H : G → ℝ) (hH : ∀ m, fourier K (fun x => (h x : ℂ)) m = H m)
    (hbound : ∀ m, H m ≤ D * (if m = 0 then 1 else 0) + L)
    (u : I → G) (hu : Function.Injective u) :
    ∑ i, ∑ j, h (u j - u i) ≤ D / Q * (Fintype.card I : ℝ) ^ 2 + L * Fintype.card I := by
  have hpar := parseval_injective K Q hK u hu (fun _ => 1)
  simp only [mul_one, norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hpar
  apply (mul_le_mul_iff_right₀ hQ).mp
  rw [spectral_pair_identity K Q hK h H hH u]
  calc
    _ ≤ ∑ m, (D * (if m = 0 then 1 else 0) + L) * ‖∑ i, K m (u i)‖ ^ 2 :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hbound m) (sq_nonneg _)
    _ = Q * (D / Q * (Fintype.card I : ℝ) ^ 2 + L * Fintype.card I) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [← Finset.mul_sum (a := L), hpar]
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, hzero, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, Complex.norm_natCast]
      field_simp

end Spectral

private lemma cone_pair_bound {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {I : Type*} [Fintype I]
    (hF : ringChar F ≠ 2) (χ : AddChar F ℂ) (hχ : χ ≠ 1)
    (k : ℕ) {g : F} (hg : ¬ IsSquare g)
    (u : I → (Fin (4 * k + 1) → F) × F) (hu : Function.Injective u) :
    (∑ i, ∑ j, if coneValue g (u j - u i) = 0 then (1 : ℝ) else 0) ≤
      (Fintype.card I : ℝ) ^ 2 / Fintype.card F +
        (Fintype.card F : ℝ) ^ (2 * k) * Fintype.card I := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := by dsimp [q]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  let h : ((Fin (4 * k + 1) → F) × F) → ℝ := fun x => if coneValue g x = 0 then 1 else 0
  let H : ((Fin (4 * k + 1) → F) × F) → ℝ := fun m =>
    q ^ (4 * k + 1) * (if m = 0 then 1 else 0) + q ^ (2 * k) -
      q ^ (2 * k + 1) * if quadraticValue m.1 - m.2 ^ 2 / g = 0 then 1 else 0
  have hspec (m) : fourier (coneChar χ) (fun x => (h x : ℂ)) m = H m := by
    simpa only [h, H, q, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast, apply_ite, Complex.ofReal_one,
      Complex.ofReal_zero] using cone_fourier hF χ hχ k hg m
  have hb (m) : H m ≤ q ^ (4 * k + 1) * (if m = 0 then 1 else 0) + q ^ (2 * k) := by
    dsimp [H]
    exact sub_le_self _ (mul_nonneg (pow_nonneg hq.le _) (by split_ifs <;> positivity))
  have hz (x : (Fin (4 * k + 1) → F) × F) : coneChar χ 0 x = 1 := by
    simp [coneChar, dotProduct]
  have hh := spectral_pair_bound (coneChar χ) (q ^ (4 * k + 2))
    (q ^ (4 * k + 1)) (q ^ (2 * k)) (pow_pos hq _)
    (by intro x; simpa only [q, Nat.add_assoc, show 1 + 1 = 2 by rfl, Complex.ofReal_pow]
          using coneChar_orthogonality χ hχ x)
    hz h H hspec hb u hu
  have hr : q ^ (4 * k + 1) / q ^ (4 * k + 2) = 1 / q := by
    rw [show 4 * k + 2 = (4 * k + 1) + 1 by omega, pow_succ]
    field_simp
    ring
  simpa only [hr, one_div_mul_eq_div, h, q] using hh

private lemma quadratic_smul {F : Type*} [Field F]
    {d : ℕ} (t : F) (x : Fin d → F) :
    quadraticValue (t • x) = t ^ 2 * quadraticValue x := by
  simp only [quadraticValue, dotProduct_smul, smul_dotProduct, smul_eq_mul, pow_two, mul_assoc]

private lemma quadratic_sub {F : Type*} [Field F]
    {d : ℕ} (x y : Fin d → F) :
    quadraticValue (x - y) = quadraticValue x + quadraticValue y - 2 * dotProduct x y := by
  simp only [quadraticValue_eq_sum_sq, dotProduct, Pi.sub_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private lemma sphere_lift_identity {F : Type*} [Field F]
    {d : ℕ} (g t s : F) (a b : Fin d → F)
    (ha : quadraticValue a = g) (hb : quadraticValue b = g) :
    coneValue g ((t • a, t) - (s • b, s)) = t * s * quadraticValue (a - b) := by
  dsimp [coneValue]
  rw [quadratic_sub, quadratic_sub, quadratic_smul, quadratic_smul, ha, hb]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private lemma zero_distance_bound {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {I : Type*} [Fintype I]
    (hF : ringChar F ≠ 2) (χ : AddChar F ℂ) (hχ : χ ≠ 1)
    (k : ℕ) {g : F} (hg : ¬ IsSquare g)
    (u : I → Fin (4 * k + 1) → F) (hu : Function.Injective u)
    (hsphere : ∀ i, quadraticValue (u i) = g) :
    (∑ i, ∑ j, if quadraticValue (u j - u i) = 0 then (1 : ℝ) else 0) ≤
      (Fintype.card I : ℝ) ^ 2 / Fintype.card F +
        (Fintype.card F : ℝ) ^ (2 * k) / (Fintype.card F - 1) * Fintype.card I := by
  let v : I × Fˣ → (Fin (4 * k + 1) → F) × F := fun z => (z.2.val • u z.1, z.2.val)
  have hv : Function.Injective v := by
    rintro ⟨a,t⟩ ⟨b,s⟩ h
    have ht : t = s := Units.ext (congrArg Prod.snd h)
    subst s
    have he : u a = u b := by
      funext i
      exact mul_left_cancel₀ t.ne_zero (congrFun (congrArg Prod.fst h) i)
    exact Prod.ext (hu he) rfl
  have hc := cone_pair_bound hF χ hχ k hg v hv
  have he (a b : I) (t s : Fˣ) :
      coneValue g (v (b,s) - v (a,t)) = 0 ↔ quadraticValue (u b - u a) = 0 := by
    change coneValue g ((s.val • u b, s.val) - (t.val • u a, t.val)) = 0 ↔ _
    rw [sphere_lift_identity g s.val t.val (u b) (u a) (hsphere b) (hsphere a)]
    simp [s.ne_zero, t.ne_zero]
  have hcount : (∑ a : I × Fˣ, ∑ b : I × Fˣ,
      if coneValue g (v b - v a) = 0 then (1 : ℝ) else 0) =
      (Fintype.card Fˣ : ℝ) ^ 2 * ∑ a, ∑ b,
        if quadraticValue (u b - u a) = 0 then (1 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, he]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hcount, Fintype.card_prod, Nat.cast_mul] at hc
  have hcard : (Fintype.card Fˣ : ℝ) = (Fintype.card F : ℝ) - 1 := by
    have hh : (Fintype.card F : ℝ) = (Fintype.card Fˣ : ℝ) + 1 := by
      exact_mod_cast (Fintype.card_eq_card_units_add_one (α := F))
    linarith
  rw [hcard] at hc
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hp : 0 < (Fintype.card F : ℝ) - 1 := sub_pos.mpr hq
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
  convert hc using 1
  field_simp

private lemma sum_injective_le {A B : Type*} [Fintype A] [Fintype B]
    (v : A → B) (hv : Function.Injective v) (f : B → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ a, f (v a) ≤ ∑ b, f b := by
  classical
  rw [← Finset.sum_image (by intro a ha b hb hab; exact hv hab)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hf b)

private lemma sum_norm_bound {I : Type*} [Fintype I] (w : I → ℂ) :
    ‖∑ i, w i‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖w i‖ ^ 2 := by
  calc
    _ ≤ (∑ i, ‖w i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun _ => (1 : ℝ)) (fun i => ‖w i‖)

private lemma units_sum_add_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (w : F → ℂ) :
    (∑ t : Fˣ, w t.val) + w 0 = ∑ t : F, w t := by
  have h : ∑ t : Fˣ, w t.val = ∑ t ∈ univ.erase (0 : F), w t := by
    calc
      _ = ∑ t : {x : F // x ≠ 0}, w t.val :=
        Fintype.sum_equiv unitsEquivNeZero _ _ (fun _ => rfl)
      _ = _ := (Finset.sum_subtype _ (by simp) w).symm
  rw [h, Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F))]

private lemma direction_incidence {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℕ} {I : Type*} [Fintype I]
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) (v : I → Fin d → F)
    (hv : Function.Injective (fun z : I × Fˣ => z.2.val • v z.1)) :
    (∑ i, ∑ j, if dotProduct (v i) (v j) = 0 then (1 : ℝ) else 0) ≤
      (Fintype.card I : ℝ) ^ 2 / Fintype.card F +
        Real.sqrt ((Fintype.card F : ℝ) ^ d) / Fintype.card F * Fintype.card I := by
  classical
  let q : ℝ := Fintype.card F
  let n : ℝ := Fintype.card I
  let r : ℝ := Fintype.card Fˣ
  let P : ℝ := ∑ i, ∑ j, if dotProduct (v i) (v j) = 0 then 1 else 0
  let U : I × Fˣ → Fin d → F := fun z => z.2.val • v z.1
  let S : (Fin d → F) → ℂ := fun x => ∑ z : I × Fˣ, χ (dotProduct x (U z))
  have hq : 0 < q := by dsimp [q]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hpars : ∑ x, ‖S x‖ ^ 2 = q ^ d * (n * r) := by
    have hh := parseval_injective (vectorChar χ) (q ^ d)
      (by intro x; simpa only [q, Complex.ofReal_pow] using vectorChar_orthogonality χ hχ x)
      U hv (fun _ => 1)
    change (∑ x, ‖∑ i, χ (dotProduct x (U i)) * 1‖ ^ 2) = _ at hh
    simpa [S, q, n, r, Fintype.card_prod] using hh
  have hs (x : Fin d → F) :
      S x = (q : ℂ) * (∑ j, if dotProduct x (v j) = 0 then 1 else 0) - n := by
    dsimp [S, U]
    rw [Fintype.sum_prod_type]
    have hh (j : I) : ∑ t : Fˣ, χ (dotProduct x (t.val • v j)) =
        (q : ℂ) * (if dotProduct x (v j) = 0 then 1 else 0) - 1 := by
      simp_rw [dotProduct_smul, smul_eq_mul]
      have hu : (∑ t : Fˣ, χ (t.val * dotProduct x (v j))) + 1 =
          ∑ t : F, χ (t * dotProduct x (v j)) := by
        simpa using (units_sum_add_zero (fun t : F => χ (t * dotProduct x (v j))))
      rw [char_sum_indicator χ hχ] at hu
      dsimp [q]
      linear_combination hu
    simp_rw [hh, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [n]
  have hsum : ∑ z : I × Fˣ, S (U z) = ((q * r * P - n ^ 2 * r : ℝ) : ℂ) := by
    simp_rw [hs]
    rw [Fintype.sum_prod_type]
    have he (a b : I) (t : Fˣ) : dotProduct (U (a,t)) (v b) = 0 ↔
        dotProduct (v a) (v b) = 0 := by
      dsimp [U]
      simp [t.ne_zero, smul_eq_mul]
    simp_rw [he]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast
    dsimp [P, n, r]
    push_cast
    simp only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have hcs := sum_norm_bound (fun z : I × Fˣ => S (U z))
  have hle := sum_injective_le U hv (fun x => ‖S x‖ ^ 2) (fun x => sq_nonneg _)
  rw [hpars] at hle
  have hcs' : ‖∑ z : I × Fˣ, S (U z)‖ ^ 2 ≤ q ^ d * (n * r) ^ 2 := by
    calc
      _ ≤ (n * r) * ∑ z : I × Fˣ, ‖S (U z)‖ ^ 2 := by
        simpa [n, r, Fintype.card_prod] using hcs
      _ ≤ (n * r) * (q ^ d * (n * r)) := mul_le_mul_of_nonneg_left hle (mul_nonneg hn hr.le)
      _ = _ := by ring
  have hreal : (q * r * P - n ^ 2 * r) ^ 2 ≤ q ^ d * (n * r) ^ 2 := by
    simpa only [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hcs'
  have hsqrt := Real.sq_sqrt (pow_nonneg hq.le d)
  have ha : q * r * P - n ^ 2 * r ≤ Real.sqrt (q ^ d) * (n * r) := by
    have hpos : 0 ≤ Real.sqrt (q ^ d) * (n * r) :=
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hn hr.le)
    nlinarith [sq_nonneg (q * r * P - n ^ 2 * r - Real.sqrt (q ^ d) * (n * r))]
  change P ≤ _
  apply (mul_le_mul_iff_right₀ (mul_pos hq hr)).mp
  have hx : q * r * (n ^ 2 / q + Real.sqrt (q ^ d) / q * n) =
      n ^ 2 * r + Real.sqrt (q ^ d) * (n * r) := by field_simp
  change q * r * P ≤ q * r * (n ^ 2 / q + Real.sqrt (q ^ d) / q * n)
  rw [hx]
  linarith

private lemma sphere_direction_injective {F : Type*} [Field F]
    {d : ℕ} {I : Type*}
    (hF : ringChar F ≠ 2) {g : F} (u : I → Fin d → F)
    (hu : Function.Injective u) (hsphere : ∀ i, quadraticValue (u i) = g)
    (c : Fin d → F) (hc : quadraticValue c = g) :
    Function.Injective (fun z : {i : I // quadraticValue (u i - c) ≠ 0} × Fˣ =>
      z.2.val • (u z.1.val - c)) := by
  classical
  rintro ⟨⟨i, hi⟩,t⟩ ⟨⟨j,hj⟩,s⟩ h
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hd (a : I) : quadraticValue (u a - c) = -2 * dotProduct c (u a - c) := by
    rw [quadratic_sub, hsphere a, hc, dotProduct_sub]
    have hcc : c ⬝ᵥ c = g := hc
    rw [hcc, dotProduct_comm]
    ring
  have h1 := congrArg (dotProduct c) h
  change dotProduct c (t.val • (u i - c)) = dotProduct c (s.val • (u j - c)) at h1
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul] at h1
  have h2 := congrArg quadraticValue h
  change quadraticValue (t.val • (u i - c)) = quadraticValue (s.val • (u j - c)) at h2
  rw [quadratic_smul, quadratic_smul, hd i, hd j] at h2
  have hn : dotProduct c (u i - c) ≠ 0 := by intro hh; apply hi; rw [hd i, hh, mul_zero]
  have hts : t = s := by
    apply Units.ext
    have hx : t.val * dotProduct c (u i - c) * (t.val - s.val) = 0 := by
      apply (mul_left_cancel₀ (neg_ne_zero.mpr htwo))
      linear_combination h2 + (2 * s.val) * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (mul_ne_zero t.ne_zero hn))
  subst s
  have he : u i = u j := by
    funext a
    have hh := mul_left_cancel₀ t.ne_zero (congrFun h a)
    exact (sub_left_inj).mp hh
  have hij := hu he
  subst j
  rfl

private lemma subtype_sum {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p]
    (f : I → ℝ) : (∑ i : {i // p i}, f i.val) = ∑ i, if p i then f i else 0 := by
  classical
  rw [← Finset.sum_subtype (univ.filter p) (by simp), Finset.sum_filter]

private lemma pair_split_bound {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p]
    (R : I → I → Prop) [∀ i j, Decidable (R i j)] :
    (∑ i, ∑ j, if R i j then (1 : ℝ) else 0) ≤
      2 * (Fintype.card I : ℝ) * (∑ i, if ¬ p i then (1 : ℝ) else 0) +
        ∑ i : {i // p i}, ∑ j : {j // p j}, if R i.val j.val then (1 : ℝ) else 0 := by
  classical
  have he : (∑ i : {i // p i}, ∑ j : {j // p j}, if R i.val j.val then (1 : ℝ) else 0) =
      ∑ i, ∑ j, if p i ∧ p j then (if R i j then (1 : ℝ) else 0) else 0 := by
    rw [subtype_sum p (fun i => ∑ j : {j // p j}, if R i j.val then (1 : ℝ) else 0)]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hp : p i
    · simp only [hp, ite_true, true_and]
      rw [subtype_sum p (fun j => if R i j then (1 : ℝ) else 0)]
    · simp [hp]
  rw [he]
  have h (i j : I) : (if R i j then (1 : ℝ) else 0) ≤
      (if ¬ p i then 1 else 0) + (if ¬ p j then 1 else 0) +
        if p i ∧ p j then (if R i j then 1 else 0) else 0 := by
    by_cases hi : p i <;> by_cases hj : p j <;> by_cases hr : R i j <;> simp [hi,hj,hr]
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ univ) => h i j))
  convert hh using 1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

private def energy {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I] (u : I → G) : ℝ :=
  ∑ c, ∑ a, ∑ b, ∑ d, if u a + u b = u c + u d then 1 else 0

private lemma fiber_indicator_le_one {G I : Type*} [DecidableEq G] [Fintype I]
    (u : I → G) (hu : Function.Injective u) (z : G) :
    (∑ i, if u i = z then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases h : ∃ i, u i = z
  · obtain ⟨i, rfl⟩ := h
    simp [hu.eq_iff]
  · have hh : ∀ i, u i ≠ z := by simpa using h
    simp [hh]

private lemma energy_trivial {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I]
    (u : I → G) (hu : Function.Injective u) : energy u ≤ (Fintype.card I : ℝ) ^ 3 := by
  have h (c a b : I) : (∑ d, if u a + u b = u c + u d then (1 : ℝ) else 0) ≤ 1 := by
    have hh (d : I) : u a + u b = u c + u d ↔ u d = u a + u b - u c := by
      rw [eq_sub_iff_add_eq, add_comm (u d), eq_comm]
    simp_rw [hh]
    exact fiber_indicator_le_one u hu _
  have hh := Finset.sum_le_sum (fun c (_ : c ∈ univ) => Finset.sum_le_sum
    (fun a (_ : a ∈ univ) => Finset.sum_le_sum (fun b (_ : b ∈ univ) => h c a b)))
  simpa [energy, pow_succ, mul_assoc] using hh

private lemma energy_angle {F : Type*} [Field F]
    {d : ℕ} [DecidableEq F] {I : Type*} [Fintype I]
    (hF : ringChar F ≠ 2) {g : F} (u : I → Fin d → F)
    (hu : Function.Injective u) (hsphere : ∀ i, quadraticValue (u i) = g) :
    energy u ≤ ∑ c, ∑ a, ∑ b,
      if dotProduct (u a - u c) (u b - u c) = 0 then (1 : ℝ) else 0 := by
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have halg (a b c : Fin d → F) : quadraticValue (a + b - c) =
      quadraticValue a + quadraticValue b - quadraticValue c + 2 * dotProduct (a - c) (b - c) := by
    simp only [quadraticValue_eq_sum_sq, dotProduct, Pi.sub_apply, Pi.add_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hang (a b c d : I) (h : u a + u b = u c + u d) :
      dotProduct (u a - u c) (u b - u c) = 0 := by
    have he : u a + u b - u c = u d := by rw [h]; abel
    have hh := halg (u a) (u b) (u c)
    rw [he, hsphere a, hsphere b, hsphere c, hsphere d] at hh
    apply (mul_eq_zero.mp (show (2 : F) * dotProduct (u a - u c) (u b - u c) = 0 by
      linear_combination -hh)).resolve_left htwo
  unfold energy
  apply Finset.sum_le_sum
  intro c hc
  apply Finset.sum_le_sum
  intro a ha
  apply Finset.sum_le_sum
  intro b hb
  by_cases h : dotProduct (u a - u c) (u b - u c) = 0
  · simp only [h, ite_true]
    have he (d : I) : u a + u b = u c + u d ↔ u d = u a + u b - u c := by
      rw [eq_sub_iff_add_eq, add_comm (u d), eq_comm]
    simp_rw [he]
    exact fiber_indicator_le_one u hu _
  · have he (d : I) : u a + u b ≠ u c + u d := fun h' => h (hang a b c d h')
    simp only [he, h, ite_false, Finset.sum_const_zero, le_refl]

private lemma energy_sphere_raw {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {I : Type*} [Fintype I]
    (hF : ringChar F ≠ 2) (χ : AddChar F ℂ) (hχ : χ ≠ 1)
    (k : ℕ) {g : F} (hg : ¬ IsSquare g)
    (u : I → Fin (4 * k + 1) → F) (hu : Function.Injective u)
    (hsphere : ∀ i, quadraticValue (u i) = g) :
    energy u ≤ 3 * (Fintype.card I : ℝ) ^ 3 / Fintype.card F +
      (2 * (Fintype.card F : ℝ) ^ (2 * k) / (Fintype.card F - 1) +
        Real.sqrt ((Fintype.card F : ℝ) ^ (4 * k + 1)) / Fintype.card F) * (Fintype.card I : ℝ) ^ 2 := by
  classical
  let n : ℝ := Fintype.card I
  let q : ℝ := Fintype.card F
  let B : ℝ := Real.sqrt (q ^ (4 * k + 1)) / q
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp (c : I) : (∑ a, ∑ b,
      if dotProduct (u a - u c) (u b - u c) = 0 then (1 : ℝ) else 0) ≤
      2 * n * (∑ a, if quadraticValue (u a - u c) = 0 then (1 : ℝ) else 0) + n ^ 2 / q + B * n := by
    let p : I → Prop := fun a => quadraticValue (u a - u c) ≠ 0
    have hinj := sphere_direction_injective hF u hu hsphere (u c) (hsphere c)
    have hi := direction_incidence χ hχ (fun a : {a // p a} => u a.val - u c) hinj
    have hmn : (Fintype.card {a // p a} : ℝ) ≤ n := by
      dsimp [n]
      exact_mod_cast Fintype.card_le_of_injective (fun a : {a // p a} => a.val) Subtype.val_injective
    have hm : 0 ≤ (Fintype.card {a // p a} : ℝ) := Nat.cast_nonneg _
    have hi' : (∑ a : {a // p a}, ∑ b : {a // p a},
        if dotProduct (u a.val - u c) (u b.val - u c) = 0 then (1 : ℝ) else 0) ≤ n ^ 2 / q + B * n := by
      apply hi.trans
      exact add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ hm hmn 2) hq.le)
        (mul_le_mul_of_nonneg_left hmn hB)
    have hh := pair_split_bound p (fun a b => dotProduct (u a - u c) (u b - u c) = 0)
    simp only [p, not_not] at hh
    exact (hh.trans (add_le_add_right hi' _)).trans_eq (by dsimp [n]; ring)
  have hangle := energy_angle hF u hu hsphere
  have hsum := Finset.sum_le_sum (fun c (_ : c ∈ univ) => hp c)
  have hz := zero_distance_bound hF χ hχ k hg u hu hsphere
  have hbig : energy u ≤
      2 * n * (∑ c, ∑ a, if quadraticValue (u a - u c) = 0 then (1 : ℝ) else 0) + n ^ 3 / q + B * n ^ 2 := by
    apply (hangle.trans hsum).trans_eq
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    dsimp [n]
    ring
  apply hbig.trans
  have hz' := mul_le_mul_of_nonneg_left hz (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn)
  calc
    _ ≤ 2 * n * (n ^ 2 / q + q ^ (2 * k) / (q - 1) * n) + n ^ 3 / q + B * n ^ 2 := by
      exact add_le_add_left (add_le_add_left hz' _) _
    _ = _ := by dsimp [n, q, B]; ring

private lemma energy_sphere {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {I : Type*} [Fintype I]
    (hF : ringChar F ≠ 2) (χ : AddChar F ℂ) (hχ : χ ≠ 1)
    (k : ℕ) {g : F} (hg : ¬ IsSquare g)
    (u : I → Fin (4 * k + 1) → F) (hu : Function.Injective u)
    (hsphere : ∀ i, quadraticValue (u i) = g) :
    energy u ≤ 3 * (Fintype.card I : ℝ) ^ 3 / Fintype.card F +
      5 * ((Fintype.card F : ℝ) ^ ((4 * (k : ℝ) - 1) / 2)) * (Fintype.card I : ℝ) ^ 2 := by
  let q : ℝ := Fintype.card F
  have hq : 2 ≤ q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hq1 : 0 < q - 1 := by linarith
  have hroot : Real.sqrt (q ^ (4 * k + 1)) / q = q ^ ((4 * (k : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le,
      ← Real.rpow_sub_one hq0.ne']
    congr 1
    push_cast
    ring
  have hratio : q ^ (2 * k) / (q - 1) ≤ 2 * q ^ ((4 * (k : ℝ) - 1) / 2) := by
    have hh : q ^ (2 * k) / (q - 1) ≤ 2 * (q ^ (2 * k) / q) := by
      apply (div_le_iff₀ hq1).mpr
      field_simp
      nlinarith [pow_nonneg hq0.le (2 * k)]
    have hp : q ^ (2 * k) / q ≤ q ^ ((4 * (k : ℝ) - 1) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub_one hq0.ne']
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast
      linarith
    exact hh.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hh := energy_sphere_raw hF χ hχ k hg u hu hsphere
  apply hh.trans
  change 3 * (Fintype.card I : ℝ) ^ 3 / q +
    (2 * q ^ (2 * k) / (q - 1) + Real.sqrt (q ^ (4 * k + 1)) / q) * _ ≤ _
  rw [hroot]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change 2 * q ^ (2 * k) / (q - 1) + q ^ ((4 * (k : ℝ) - 1) / 2) ≤
    5 * q ^ ((4 * (k : ℝ) - 1) / 2)
  rw [mul_div_assoc]
  linarith

section FourthMoment

private lemma fourth_identity {G M I : Type*} [AddCommGroup G] [Fintype M] [Fintype I] [DecidableEq G]
    [Finite G] (K : M → AddChar G ℂ) (Q : ℝ)
    (hK : ∀ x, ∑ m, K m x = (Q : ℂ) * if x = 0 then 1 else 0)
    (u : I → G) (w : I → ℂ) :
    ((∑ m, ‖∑ i, K m (u i) * w i‖ ^ 4 : ℝ) : ℂ) =
      (Q : ℂ) * ∑ a, ∑ b, ∑ c, ∑ d,
        if u a + u b = u c + u d then (w a * w b) * conj (w c * w d) else 0 := by
  cases nonempty_fintype G
  have hsq (m : M) : (∑ i, K m (u i) * w i) ^ 2 =
      ∑ z : I × I, K m (u z.1 + u z.2) * (w z.1 * w z.2) := by
    rw [pow_two, Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [AddChar.map_add_eq_mul]
    ring
  have hp (m : M) : ‖∑ i, K m (u i) * w i‖ ^ 4 =
      ‖∑ z : I × I, K m (u z.1 + u z.2) * (w z.1 * w z.2)‖ ^ 2 := by
    rw [← hsq, norm_pow]
    ring
  simp_rw [hp]
  rw [sum_norm_sq_expand K Q hK (fun z : I × I => u z.1 + u z.2) (fun z => w z.1 * w z.2)]
  simp_rw [Fintype.sum_prod_type]

private lemma fourth_bound {G M I : Type*} [AddCommGroup G] [Fintype M] [Fintype I] [DecidableEq G]
    [Finite G] (K : M → AddChar G ℂ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hK : ∀ x, ∑ m, K m x = (Q : ℂ) * if x = 0 then 1 else 0)
    (u : I → G) (w : I → ℂ) (t : ℝ) (ht : 0 ≤ t) (hw : ∀ i, ‖w i‖ ≤ t) :
    ∑ m, ‖∑ i, K m (u i) * w i‖ ^ 4 ≤ Q * t ^ 4 * energy u := by
  cases nonempty_fintype G
  have hnon : 0 ≤ ∑ m, ‖∑ i, K m (u i) * w i‖ ^ 4 :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
  have hh := congrArg norm (fourth_identity K Q hK u w)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQ] at hh
  rw [hh]
  have he (a b c d : I) :
      ‖(if u a + u b = u c + u d then (w a * w b) * conj (w c * w d) else 0 : ℂ)‖ ≤
        t ^ 4 * (if u a + u b = u c + u d then (1 : ℝ) else 0) := by
    split_ifs
    · simp only [norm_mul, Complex.norm_conj, mul_one]
      calc
        _ ≤ (t * t) * (t * t) := mul_le_mul
          (mul_le_mul (hw a) (hw b) (norm_nonneg _) ht)
          (mul_le_mul (hw c) (hw d) (norm_nonneg _) ht)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg ht ht)
        _ = _ := by ring
    · simp
  have hs : ‖∑ a, ∑ b, ∑ c, ∑ d,
        (if u a + u b = u c + u d then (w a * w b) * conj (w c * w d) else 0 : ℂ)‖ ≤
      t ^ 4 * energy u := by
    calc
      _ ≤ ∑ a, ∑ b, ∑ c, ∑ d,
          ‖(if u a + u b = u c + u d then (w a * w b) * conj (w c * w d) else 0 : ℂ)‖ := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro a ha
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro b hb
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro c hc
        exact norm_sum_le _ _
      _ ≤ ∑ a, ∑ b, ∑ c, ∑ d,
          t ^ 4 * (if u a + u b = u c + u d then (1 : ℝ) else 0) := by
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => he a b c d
      _ = _ := by
        simp_rw [← Finset.mul_sum]
        congr 1
        unfold energy
        conv_lhs =>
          enter [2, a]
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
  exact (mul_le_mul_of_nonneg_left hs hQ).trans_eq (by ring)

end FourthMoment

local instance four_ge_one : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem four_norm_eq_pi {I : Type*} [Fintype I] (f : I → ℂ) :
    countingFourNorm f = ‖WithLp.toLp (4 : ℝ≥0∞) f‖ := by
  simpa only [countingFourNorm, Nat.cast_ofNat] using
    (PiLp.norm_eq_of_nat (p := (4 : ℝ≥0∞)) (β := fun _ : I => ℂ) 4 (by norm_num)
      (WithLp.toLp _ f)).symm

private lemma four_norm_sum {I J : Type*} [Fintype I] (s : Finset J) (f : J → I → ℂ) :
    countingFourNorm (fun x => ∑ j ∈ s, f j x) ≤ ∑ j ∈ s, countingFourNorm (f j) := by
  simp_rw [four_norm_eq_pi]
  have he : (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := by ext x; simp
  rw [he]
  rw [WithLp.toLp_sum]
  exact norm_sum_le _ _

private lemma four_norm_smul {I : Type*} [Fintype I] (t : ℂ) (f : I → ℂ) :
    countingFourNorm (fun x => t * f x) = ‖t‖ * countingFourNorm f := by
  simp_rw [four_norm_eq_pi]
  change ‖WithLp.toLp (4 : ℝ≥0∞) (t • f)‖ = _
  rw [WithLp.toLp_smul, norm_smul]

private lemma four_norm_bound {I : Type*} [Fintype I] (f : I → ℂ) {X : ℝ}
    (h : ∑ i, ‖f i‖ ^ 4 ≤ X) : countingFourNorm f ≤ X ^ (1 / 4 : ℝ) :=
  Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) h (by norm_num)

private lemma fourth_root_mul_pow {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (x * t ^ 4) ^ (1 / 4 : ℝ) = x ^ (1 / 4 : ℝ) * t := by
  rw [Real.mul_rpow hx (pow_nonneg ht _)]
  congr 1
  simpa only [one_div, Nat.cast_ofNat] using Real.pow_rpow_inv_natCast ht (by norm_num : (4 : ℕ) ≠ 0)

private lemma fourier_piece_bounds {F : Type*} [Field F] [Fintype F]
    {I : Type*} [Fintype I]
    (hF : ringChar F ≠ 2) (χ : AddChar F ℂ) (hχ : χ ≠ 1)
    (k : ℕ) {g : F} (hg : ¬ IsSquare g)
    (u : I → Fin (4 * k + 1) → F) (hu : Function.Injective u)
    (hsphere : ∀ i, quadraticValue (u i) = g) (w : I → ℂ) (t : ℝ) (ht : 0 ≤ t)
    (hw : ∀ i, ‖w i‖ ≤ t) :
    let q : ℝ := Fintype.card F
    let n : ℝ := Fintype.card I
    let D : ℝ := 4 * (k : ℝ) + 1
    let N := countingFourNorm (fun m => ∑ i, χ (dotProduct m (u i)) * w i)
    N ≤ q ^ (D / 4) * t * n ^ (3 / 4 : ℝ) ∧
    N ≤ 2 * q ^ ((D - 1) / 4) * t * n ^ (3 / 4 : ℝ) +
      2 * q ^ ((3 * D - 2) / 8) * t * n ^ (1 / 2 : ℝ) := by
  classical
  dsimp only
  let q : ℝ := Fintype.card F
  let n : ℝ := Fintype.card I
  let D : ℝ := 4 * (k : ℝ) + 1
  let N := countingFourNorm (fun m => ∑ i, χ (dotProduct m (u i)) * w i)
  have hq : 0 < q := by dsimp [q]; positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hmoment := fourth_bound (vectorChar χ) (q ^ (4 * k + 1)) (pow_nonneg hq.le _)
    (by intro x; simpa only [q, Complex.ofReal_pow] using vectorChar_orthogonality χ hχ x)
    u w t ht hw
  change (∑ m, ‖∑ i, χ (dotProduct m (u i)) * w i‖ ^ 4) ≤ _ at hmoment
  have hnroot (a : ℕ) : (n ^ a) ^ (1 / 4 : ℝ) = n ^ ((a : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]; congr 1; ring
  have hqroot (a : ℕ) : (q ^ a) ^ (1 / 4 : ℝ) = q ^ ((a : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; congr 1; ring
  constructor
  · have hb := (four_norm_bound _ (hmoment.trans (mul_le_mul_of_nonneg_left (energy_trivial u hu)
        (mul_nonneg (pow_nonneg hq.le _) (pow_nonneg ht _)))))
    calc
      N ≤ (q ^ (4 * k + 1) * t ^ 4 * n ^ 3) ^ (1 / 4 : ℝ) := hb
      _ = _ := by
        rw [Real.mul_rpow (mul_nonneg (pow_nonneg hq.le _) (pow_nonneg ht _)) (pow_nonneg hn _),
          fourth_root_mul_pow (pow_nonneg hq.le _) ht, hqroot, hnroot]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rfl
  · have hb := four_norm_bound _ (hmoment.trans (mul_le_mul_of_nonneg_left
        (energy_sphere hF χ hχ k hg u hu hsphere)
        (mul_nonneg (pow_nonneg hq.le _) (pow_nonneg ht _))))
    have hexp : (4 * (k : ℝ) - 1) / 2 = (D - 2) / 2 := by dsimp [D]; ring
    have he : q ^ (4 * k + 1) * t ^ 4 * (3 * n ^ 3 / q + 5 * q ^ ((D - 2) / 2) * n ^ 2) =
        (3 : ℝ) * q ^ (D - 1) * t ^ 4 * n ^ 3 + 5 * q ^ ((3 * D - 2) / 2) * t ^ 4 * n ^ 2 := by
      have hD : q ^ (4 * k + 1) = q ^ D := by rw [← Real.rpow_natCast]; congr 1; dsimp [D]; push_cast; ring
      have hD1 := Real.rpow_sub_one hq.ne' D
      have hD2 := Real.rpow_add hq D ((D - 2) / 2)
      rw [show D + (D - 2) / 2 = (3 * D - 2) / 2 by ring] at hD2
      rw [hD, hD1, hD2]
      ring
    change N ≤ _
    change N ≤ (q ^ (4 * k + 1) * t ^ 4 *
      (3 * n ^ 3 / q + 5 * q ^ ((4 * (k : ℝ) - 1) / 2) * n ^ 2)) ^ (1 / 4 : ℝ) at hb
    rw [hexp, he] at hb
    have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num : (0 : ℝ) < 4)).mp
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have h5 : (5 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num : (0 : ℝ) < 4)).mp
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    have hroot (c A : ℝ) (a : ℕ) (hc : 0 ≤ c) :
        (c * q ^ A * t ^ 4 * n ^ a) ^ (1 / 4 : ℝ) =
          c ^ (1 / 4 : ℝ) * q ^ (A / 4) * t * n ^ ((a : ℝ) / 4) := by
      rw [Real.mul_rpow (by positivity) (pow_nonneg hn _),
        fourth_root_mul_pow (by positivity) ht, Real.mul_rpow hc (Real.rpow_nonneg hq.le _),
        ← Real.rpow_mul hq.le, hnroot]
      rw [show A * (1 / 4 : ℝ) = A / 4 by ring]
    calc
      N ≤ _ := hb
      _ ≤ (3 * q ^ (D - 1) * t ^ 4 * n ^ 3) ^ (1 / 4 : ℝ) +
          (5 * q ^ ((3 * D - 2) / 2) * t ^ 4 * n ^ 2) ^ (1 / 4 : ℝ) :=
        Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)
      _ = 3 ^ (1 / 4 : ℝ) * q ^ ((D - 1) / 4) * t * n ^ (3 / 4 : ℝ) +
          5 ^ (1 / 4 : ℝ) * q ^ ((3 * D - 2) / 8) * t * n ^ (1 / 2 : ℝ) := by
        rw [hroot 3 (D - 1) 3 (by norm_num), hroot 5 ((3 * D - 2) / 2) 2 (by norm_num)]
        norm_num only [Nat.cast_ofNat]
        rw [show ((3 * D - 2) / 2) / 4 = (3 * D - 2) / 8 by ring]
      _ ≤ _ := add_le_add
        (by gcongr)
        (by gcongr)

private lemma geometric_cap_up (s : Finset ℕ) {r B : ℝ} (hr : 1 < r) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, r ^ i ≤ B) : ∑ i ∈ s, r ^ i ≤ r / (r - 1) * B := by
  classical
  by_cases hs : s.Nonempty
  · let n := s.max' hs
    have hn : n ∈ s := Finset.max'_mem s hs
    have hsub : s ⊆ Finset.range (n + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s i hi))
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), r ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => pow_nonneg (le_trans zero_le_one hr.le) _)
      _ = (r ^ (n + 1) - 1) / (r - 1) := geom_sum_eq hr.ne' _
      _ ≤ r ^ (n + 1) / (r - 1) := div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hr.le)
      _ = r / (r - 1) * r ^ n := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h n hn) (by positivity)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    positivity

private lemma geometric_cap_down (s : Finset ℕ) {r B : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, r ^ i ≤ B) : ∑ i ∈ s, r ^ i ≤ (1 - r)⁻¹ * B := by
  classical
  by_cases hs : s.Nonempty
  · let n := s.min' hs
    have hn : n ∈ s := Finset.min'_mem s hs
    have hmin (i : ℕ) (hi : i ∈ s) : n ≤ i := Finset.min'_le s i hi
    let t := s.image (fun i => i - n)
    have he : ∑ i ∈ s, r ^ i = r ^ n * ∑ j ∈ t, r ^ j := by
      rw [Finset.mul_sum, Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [← pow_add, Nat.add_sub_of_le (hmin i hi)]
      · intro i hi j hj hh
        have hni := hmin i hi
        have hnj := hmin j hj
        dsimp only at hh
        omega
    rw [he]
    have hg : ∑ j ∈ t, r ^ j ≤ (1 - r)⁻¹ := by
      have hh := (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum t
        (fun i _ => pow_nonneg hr0.le i)
      simpa only [tsum_geometric_of_lt_one hr0.le hr1] using hh
    calc
      _ ≤ r ^ n * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hg (pow_nonneg hr0.le _)
      _ ≤ B * (1 - r)⁻¹ := mul_le_mul_of_nonneg_right (h n hn) (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))
      _ = _ := mul_comm _ _
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    positivity

private def endpointP (D : ℝ) : ℝ := 4 * D / (3 * D - 2)

private def endpointPower (D : ℝ) : ℝ := (D - 1) * (D + 2) / (4 * D)

private def dyadicBound (D : ℝ) : ℝ :=
  6 * ((2 : ℝ) ^ (3 * endpointP D / 4 - 1) / ((2 : ℝ) ^ (3 * endpointP D / 4 - 1) - 1)) +
    4 * (1 - (2 : ℝ) ^ (endpointP D / 2 - 1))⁻¹ + 8

private lemma endpoint_properties {D : ℝ} (hD : 5 ≤ D) :
    0 < endpointP D ∧ endpointP D < 2 ∧ 0 < 3 * endpointP D / 4 - 1 := by
  have hd : 0 < 3 * D - 2 := by linarith
  unfold endpointP
  refine ⟨div_pos (by linarith) hd, (div_lt_iff₀ hd).mpr (by linarith), ?_⟩
  have h : 3 * (4 * D / (3 * D - 2)) / 4 - 1 = 2 / (3 * D - 2) := by field_simp; ring
  rw [h]
  positivity

private lemma endpoint_identities {D : ℝ} (hD : 5 ≤ D) :
    (D - 2) / (2 * endpointP D) * (3 * endpointP D / 4 - 1) + D / 4 = endpointPower D ∧
    (D - 2) / (2 * endpointP D) * (endpointP D / 2 - 1) + (3 * D - 2) / 8 = endpointPower D ∧
    (D - 1) / endpointP D * (3 * endpointP D / 4 - 1) + (D - 1) / 4 = endpointPower D ∧
    -(D - 1) / endpointP D + (D - 1) * (3 / 4 : ℝ) + (D - 1) / 4 = endpointPower D ∧
    (D - 1) * (1 - 1 / endpointP D) = endpointPower D := by
  have hd : D ≠ 0 := by linarith
  have he : 3 * D - 2 ≠ 0 := by linarith
  have he' : -2 + D * 3 ≠ 0 := by linarith
  unfold endpointP endpointPower
  repeat' constructor
  all_goals field_simp [hd, he]
  all_goals ring_nf
  all_goals field_simp [he']
  all_goals ring

private lemma dyadicBound_pos {D : ℝ} (hD : 5 ≤ D) : 0 < dyadicBound D := by
  obtain ⟨hp, hp2, he⟩ := endpoint_properties hD
  have h1 : 1 < (2 : ℝ) ^ (3 * endpointP D / 4 - 1) := Real.one_lt_rpow (by norm_num) he
  have h2 : (2 : ℝ) ^ (endpointP D / 2 - 1) < 1 := by
    rw [← Real.rpow_zero 2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  unfold dyadicBound
  positivity

private def dyadicWeight (i : ℕ) : ℝ := (2 : ℝ) ^ (-(i : ℝ))

private lemma dyadic_weight_card {p a n : ℝ} (i : ℕ) (hn : 0 ≤ n) (ha : 0 ≤ a)
    (h : n ≤ (2 : ℝ) ^ (p * i)) :
    dyadicWeight i * n ^ a ≤ ((2 : ℝ) ^ (p * a - 1)) ^ i := by
  have hh := Real.rpow_le_rpow hn h ha
  calc
    _ ≤ dyadicWeight i * ((2 : ℝ) ^ (p * i)) ^ a :=
      mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by
      rw [dyadicWeight, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

private lemma rpow_threshold_up {q p b e : ℝ} (hq : 0 < q) (hp : 0 < p) (he : 0 ≤ e)
    (i : ℕ) (hi : (2 : ℝ) ^ (p * i) ≤ q ^ b) :
    ((2 : ℝ) ^ e) ^ i ≤ q ^ (b / p * e) := by
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (p * i)) hi
    (div_nonneg he hp.le)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hq.le] at h
  have hleft : p * (i : ℝ) * (e / p) = e * i := by field_simp
  rw [hleft] at h
  simpa only [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show b * (e / p) = b / p * e by ring] using h

private lemma rpow_threshold_down {q p b e : ℝ} (hq : 0 < q) (hp : 0 < p) (he : e ≤ 0)
    (i : ℕ) (hi : q ^ b ≤ (2 : ℝ) ^ (p * i)) :
    ((2 : ℝ) ^ e) ^ i ≤ q ^ (b / p * e) := by
  have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hq _) hi
    (div_nonpos_of_nonpos_of_nonneg he hp.le)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hq.le] at h
  have hleft : p * (i : ℝ) * (e / p) = e * i := by field_simp
  rw [hleft] at h
  simpa only [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show b * (e / p) = b / p * e by ring] using h

private lemma dyadic_sum_estimate {D q : ℝ} (hD : 5 ≤ D) (hq : 1 ≤ q)
    (s : Finset ℕ) (n N : ℕ → ℝ) (hn : ∀ i ∈ s, 0 ≤ n i)
    (hcard : ∀ i ∈ s, n i ≤ (2 : ℝ) ^ (endpointP D * i))
    (hsize : ∀ i ∈ s, n i ≤ q ^ (D - 1))
    (hsmall : ∀ i ∈ s, N i ≤ 2 * q ^ (D / 4) * dyadicWeight i * (n i) ^ (3 / 4 : ℝ))
    (hlarge : ∀ i ∈ s, N i ≤
      4 * q ^ ((D - 1) / 4) * dyadicWeight i * (n i) ^ (3 / 4 : ℝ) +
      4 * q ^ ((3 * D - 2) / 8) * dyadicWeight i * (n i) ^ (1 / 2 : ℝ)) :
    ∑ i ∈ s, N i ≤ dyadicBound D * q ^ endpointPower D := by
  classical
  let p := endpointP D
  let a := 3 * p / 4 - 1
  let b := p / 2 - 1
  let C := (2 : ℝ) ^ a / ((2 : ℝ) ^ a - 1)
  let E := (1 - (2 : ℝ) ^ b)⁻¹
  have hp := (endpoint_properties hD).1
  have hp2 := (endpoint_properties hD).2.1
  have ha : 0 < a := (endpoint_properties hD).2.2
  have hb : b < 0 := by dsimp [b, p]; linarith
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hC : 0 ≤ C := by dsimp [C]; have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) ha; positivity
  have hE : 0 ≤ E := by
    dsimp [E]
    have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hb
    positivity
  let s₀ := s.filter (fun i : ℕ => (2 : ℝ) ^ (p * i) ≤ q ^ ((D - 2) / 2))
  let s₁ := s.filter (fun i : ℕ => ¬ (2 : ℝ) ^ (p * i) ≤ q ^ ((D - 2) / 2))
  have hw3 (i : ℕ) (hi : i ∈ s) : dyadicWeight i * n i ^ (3 / 4 : ℝ) ≤ ((2 : ℝ) ^ a) ^ i := by
    have hh := dyadic_weight_card i (hn i hi) (by norm_num : (0 : ℝ) ≤ 3 / 4) (hcard i hi)
    have he : endpointP D * (3 / 4 : ℝ) - 1 = a := by dsimp [a, p]; ring
    rwa [he] at hh
  have hw2 (i : ℕ) (hi : i ∈ s) : dyadicWeight i * n i ^ (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ b) ^ i := by
    have hh := dyadic_weight_card i (hn i hi) (by norm_num : (0 : ℝ) ≤ 1 / 2) (hcard i hi)
    have he : endpointP D * (1 / 2 : ℝ) - 1 = b := by dsimp [b, p]; ring
    rwa [he] at hh
  have haid : q ^ (D / 4) * q ^ (((D - 2) / 2) / p * a) = q ^ endpointPower D := by
    rw [← Real.rpow_add hq0]
    congr 1
    have hh := (endpoint_identities hD).1
    change (D - 2) / (2 * p) * a + D / 4 = endpointPower D at hh
    convert hh using 1
    ring
  have hbid : q ^ ((3 * D - 2) / 8) * q ^ (((D - 2) / 2) / p * b) = q ^ endpointPower D := by
    rw [← Real.rpow_add hq0]
    congr 1
    have hh := (endpoint_identities hD).2.1
    change (D - 2) / (2 * p) * b + (3 * D - 2) / 8 = endpointPower D at hh
    convert hh using 1
    ring
  have hmainid : q ^ ((D - 1) / 4) * q ^ ((D - 1) / p * a) = q ^ endpointPower D := by
    rw [← Real.rpow_add hq0]
    congr 1
    simpa only [p, a, add_comm] using (endpoint_identities hD).2.2.1
  have htailid : q ^ ((D - 1) / 4) * (q ^ (D - 1)) ^ (3 / 4 : ℝ) *
      q ^ ((D - 1) / p * (-1)) = q ^ endpointPower D := by
    rw [← Real.rpow_mul hq0.le, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
    congr 1
    have hh := (endpoint_identities hD).2.2.2.1
    convert hh using 1
    dsimp [p]
    ring
  have hc₀ : ∑ i ∈ s₀, ((2 : ℝ) ^ a) ^ i ≤ C * q ^ (((D - 2) / 2) / p * a) := by
    apply geometric_cap_up s₀ (Real.one_lt_rpow (by norm_num) ha) (by positivity)
    intro i hi
    exact rpow_threshold_up hq0 hp ha.le i (Finset.mem_filter.mp hi).2
  have hs₀ : ∑ i ∈ s₀, N i ≤ 2 * C * q ^ endpointPower D := by
    calc
      _ ≤ ∑ i ∈ s₀, 2 * q ^ (D / 4) * ((2 : ℝ) ^ a) ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        have his := (Finset.mem_filter.mp hi).1
        apply (hsmall i his).trans
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hw3 i his
      _ = 2 * q ^ (D / 4) * ∑ i ∈ s₀, ((2 : ℝ) ^ a) ^ i := (Finset.mul_sum ..).symm
      _ ≤ 2 * q ^ (D / 4) * (C * q ^ (((D - 2) / 2) / p * a)) :=
        mul_le_mul_of_nonneg_left hc₀ (by positivity)
      _ = _ := by rw [show 2 * q ^ (D / 4) * (C * q ^ (((D - 2) / 2) / p * a)) =
        2 * C * (q ^ (D / 4) * q ^ (((D - 2) / 2) / p * a)) by ring, haid]
  have hc₁ : ∑ i ∈ s₁, ((2 : ℝ) ^ b) ^ i ≤ E * q ^ (((D - 2) / 2) / p * b) := by
    apply geometric_cap_down s₁ (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hb) (by positivity)
    intro i hi
    exact rpow_threshold_down hq0 hp hb.le i (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2))
  have herr : ∑ i ∈ s₁, 4 * q ^ ((3 * D - 2) / 8) * dyadicWeight i * (n i) ^ (1 / 2 : ℝ) ≤
      4 * E * q ^ endpointPower D := by
    calc
      _ ≤ ∑ i ∈ s₁, 4 * q ^ ((3 * D - 2) / 8) * ((2 : ℝ) ^ b) ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        have his := (Finset.mem_filter.mp hi).1
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hw2 i his
      _ = 4 * q ^ ((3 * D - 2) / 8) * ∑ i ∈ s₁, ((2 : ℝ) ^ b) ^ i := (Finset.mul_sum ..).symm
      _ ≤ 4 * q ^ ((3 * D - 2) / 8) * (E * q ^ (((D - 2) / 2) / p * b)) :=
        mul_le_mul_of_nonneg_left hc₁ (by positivity)
      _ = _ := by rw [show 4 * q ^ ((3 * D - 2) / 8) * (E * q ^ (((D - 2) / 2) / p * b)) =
        4 * E * (q ^ ((3 * D - 2) / 8) * q ^ (((D - 2) / 2) / p * b)) by ring, hbid]
  let t₀ := s₁.filter (fun i : ℕ => (2 : ℝ) ^ (p * i) ≤ q ^ (D - 1))
  let t₁ := s₁.filter (fun i : ℕ => ¬ (2 : ℝ) ^ (p * i) ≤ q ^ (D - 1))
  have hmain₀ : ∑ i ∈ t₀, dyadicWeight i * (n i) ^ (3 / 4 : ℝ) ≤ C * q ^ ((D - 1) / p * a) := by
    calc
      _ ≤ ∑ i ∈ t₀, ((2 : ℝ) ^ a) ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        have his := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
        exact hw3 i his
      _ ≤ _ := geometric_cap_up t₀ (Real.one_lt_rpow (by norm_num) ha) (by positivity)
        (fun i hi => rpow_threshold_up hq0 hp ha.le i (Finset.mem_filter.mp hi).2)
  have hmain₁ : ∑ i ∈ t₁, dyadicWeight i * (n i) ^ (3 / 4 : ℝ) ≤
      2 * (q ^ (D - 1)) ^ (3 / 4 : ℝ) * q ^ ((D - 1) / p * (-1)) := by
    have hdec : ∑ i ∈ t₁, ((2 : ℝ) ^ (-1 : ℝ)) ^ i ≤
        2 * q ^ ((D - 1) / p * (-1)) := by
      have hh := geometric_cap_down t₁ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-1))
        (by norm_num) (by positivity : (0 : ℝ) ≤ q ^ ((D - 1) / p * (-1)))
        (fun i hi => rpow_threshold_down hq0 hp (by norm_num : (-1 : ℝ) ≤ 0) i
          (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)))
      norm_num at hh
      simpa only [Real.rpow_neg_one, inv_pow, one_div, mul_neg_one] using hh
    calc
      _ ≤ ∑ i ∈ t₁, (q ^ (D - 1)) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (-1 : ℝ)) ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        have his := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
        have hh := Real.rpow_le_rpow (hn i his) (hsize i his) (by norm_num : (0 : ℝ) ≤ 3 / 4)
        have hd : dyadicWeight i = ((2 : ℝ) ^ (-1 : ℝ)) ^ i := by
          rw [dyadicWeight, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        rw [hd, mul_comm]
        exact mul_le_mul_of_nonneg_right hh (by positivity)
      _ = (q ^ (D - 1)) ^ (3 / 4 : ℝ) * ∑ i ∈ t₁, ((2 : ℝ) ^ (-1 : ℝ)) ^ i := (Finset.mul_sum ..).symm
      _ ≤ (q ^ (D - 1)) ^ (3 / 4 : ℝ) * (2 * q ^ ((D - 1) / p * (-1))) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = _ := by ring
  have hmain : ∑ i ∈ s₁, 4 * q ^ ((D - 1) / 4) * dyadicWeight i * (n i) ^ (3 / 4 : ℝ) ≤
      (4 * C + 8) * q ^ endpointPower D := by
    have hsplit := Finset.sum_filter_add_sum_filter_not s₁
      (fun i : ℕ => (2 : ℝ) ^ (p * i) ≤ q ^ (D - 1))
      (fun i => dyadicWeight i * (n i) ^ (3 / 4 : ℝ))
    have hs := add_le_add hmain₀ hmain₁
    rw [hsplit] at hs
    calc
      _ = 4 * q ^ ((D - 1) / 4) * ∑ i ∈ s₁, dyadicWeight i * (n i) ^ (3 / 4 : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
      _ ≤ 4 * q ^ ((D - 1) / 4) * (C * q ^ ((D - 1) / p * a) +
          2 * (q ^ (D - 1)) ^ (3 / 4 : ℝ) * q ^ ((D - 1) / p * (-1))) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by
        calc
          _ = 4 * C * (q ^ ((D - 1) / 4) * q ^ ((D - 1) / p * a)) +
              8 * (q ^ ((D - 1) / 4) * (q ^ (D - 1)) ^ (3 / 4 : ℝ) * q ^ ((D - 1) / p * (-1))) := by ring
          _ = _ := by rw [hmainid, htailid]; ring
  have hs₁ : ∑ i ∈ s₁, N i ≤ (4 * C + 8 + 4 * E) * q ^ endpointPower D := by
    have hh := Finset.sum_le_sum (fun i (hi : i ∈ s₁) => hlarge i (Finset.mem_filter.mp hi).1)
    rw [Finset.sum_add_distrib] at hh
    exact (hh.trans (add_le_add hmain herr)).trans_eq (by ring)
  have hs := add_le_add hs₀ hs₁
  have hsplit := Finset.sum_filter_add_sum_filter_not s
    (fun i : ℕ => (2 : ℝ) ^ (p * i) ≤ q ^ ((D - 2) / 2)) N
  change (∑ i ∈ s₀, N i) + (∑ i ∈ s₁, N i) = ∑ i ∈ s, N i at hsplit
  rw [hsplit] at hs
  exact hs.trans_eq (by dsimp [dyadicBound, C, E, a, b, p]; ring)

private lemma dyadic_partition {I : Type*} [Fintype I] {p : ℝ} (hp : 0 < p)
    (w : I → ℂ) (hw : ∑ i, ‖w i‖ ^ p = 1) :
    ∃ j : I → ℕ, ∀ i, w i ≠ 0 →
      dyadicWeight (j i) < ‖w i‖ ∧ ‖w i‖ ≤ 2 * dyadicWeight (j i) := by
  have hone (i : I) : ‖w i‖ ≤ 1 := by
    have hi : ‖w i‖ ^ p ≤ 1 := by
      rw [← hw]
      exact Finset.single_le_sum (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)
    rw [← Real.one_rpow p] at hi
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) zero_le_one hp).mp hi
  have hidx (i : I) : ∃ j : ℕ, w i ≠ 0 →
      dyadicWeight j < ‖w i‖ ∧ ‖w i‖ ≤ 2 * dyadicWeight j := by
    by_cases hi : w i = 0
    · exact ⟨0, fun h => (h hi).elim⟩
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one (norm_pos_iff.mpr hi) (hone i)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hd (r : ℕ) : dyadicWeight r = (1 / 2 : ℝ) ^ r := by
      rw [dyadicWeight, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      simp only [one_div, inv_pow]
    refine ⟨n + 1, fun _ => ⟨by simpa only [hd] using hn, ?_⟩⟩
    rw [hd, pow_succ]
    nlinarith
  choose j hj using hidx
  exact ⟨j, hj⟩

private lemma subtype_sum_complex {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p]
    (f : I → ℂ) : (∑ i : {i // p i}, f i.val) = ∑ i, if p i then f i else 0 := by
  classical
  rw [← Finset.sum_subtype (univ.filter p) (by simp), Finset.sum_filter]

private lemma dyadic_card_bound {I : Type*} [Fintype I] {p : ℝ} (hp : 0 < p)
    (w : I → ℂ) (hw : ∑ x, ‖w x‖ ^ p = 1) (j : I → ℕ)
    (hj : ∀ x, w x ≠ 0 → dyadicWeight (j x) < ‖w x‖) (i : ℕ) :
    (Nat.card {x : I // j x = i ∧ w x ≠ 0} : ℝ) ≤ (2 : ℝ) ^ (p * i) := by
  classical
  let A := {x : I // j x = i ∧ w x ≠ 0}
  have ht : 0 < dyadicWeight i := Real.rpow_pos_of_pos (by norm_num) _
  have hsum : (Fintype.card A : ℝ) * (dyadicWeight i) ^ p ≤ 1 := by
    calc
      _ = ∑ _x : A, dyadicWeight i ^ p := by simp
      _ ≤ ∑ x : A, ‖w x.val‖ ^ p := by
        apply Finset.sum_le_sum
        intro x hx
        apply Real.rpow_le_rpow ht.le _ hp.le
        simpa only [x.property.1] using (hj x.val x.property.2).le
      _ ≤ ∑ x, ‖w x‖ ^ p := sum_injective_le (fun x : A => x.val) Subtype.val_injective
        (fun x => ‖w x‖ ^ p) (fun x => Real.rpow_nonneg (norm_nonneg _) _)
      _ = 1 := hw
  have hprod : (dyadicWeight i) ^ p * (2 : ℝ) ^ (p * i) = 1 := by
    rw [dyadicWeight, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show -(i : ℝ) * p + p * i = 0 by ring, Real.rpow_zero]
  rw [Nat.card_eq_fintype_card]
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos ht p)).mp
  rw [hprod, mul_comm]
  exact hsum

private lemma dyadic_reassemble {I M : Type*} [Fintype I] (w : I → ℂ) (j : I → ℕ) (K : M → I → ℂ) :
    let s := (univ.filter (fun x => w x ≠ 0)).image j
    ∀ m, (∑ i ∈ s, ∑ x : {x : I // j x = i ∧ w x ≠ 0}, K m x.val * w x.val) =
      ∑ x, K m x * w x := by
  classical
  dsimp only
  intro m
  have hs (i : ℕ) : (∑ x : {x : I // j x = i ∧ w x ≠ 0}, K m x.val * w x.val) =
      ∑ x : I, if j x = i ∧ w x ≠ 0 then K m x * w x else 0 :=
    subtype_sum_complex (fun x : I => j x = i ∧ w x ≠ 0) (fun x => K m x * w x)
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hw : w x = 0
  · simp [hw]
  · have hj : j x ∈ (univ.filter (fun x => w x ≠ 0)).image j := by
      exact Finset.mem_image.mpr ⟨x, by simp [hw], rfl⟩
    simp [hw, hj]

private lemma sphere_size_bounds {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2)
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) (k : ℕ) (hk : 1 ≤ k) {g : F} (hg : ¬ IsSquare g) :
    (Fintype.card F : ℝ) ^ (4 * k) / 2 ≤ (spherePoints (4 * k + 1) g).card ∧
      ((spherePoints (4 * k + 1) g).card : ℝ) ≤ (Fintype.card F : ℝ) ^ (4 * k) := by
  classical
  have hs : ((spherePoints (4 * k + 1) g).card : ℝ) =
      (Fintype.card F : ℝ) ^ (4 * k) - (Fintype.card F : ℝ) ^ (2 * k) := by
    exact_mod_cast sphere_size_complex hF χ hχ k hg
  let q : ℝ := Fintype.card F
  have hq : 2 ≤ q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hn : 2 ≤ q ^ (2 * k) := by
    calc
      2 ≤ q := hq
      _ = q ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ q) (by omega)
  have he : q ^ (4 * k) = (q ^ (2 * k)) ^ 2 := by rw [← pow_mul]; congr 1; omega
  rw [hs]
  change q ^ (4 * k) / 2 ≤ q ^ (4 * k) - q ^ (2 * k) ∧ q ^ (4 * k) - q ^ (2 * k) ≤ q ^ (4 * k)
  rw [he]
  constructor <;> nlinarith

private lemma sphere_subset_size {F : Type*} [Field F] [Fintype F]
    {I : Type*} [Fintype I]
    (hF : ringChar F ≠ 2) (χ : AddChar F ℂ) (hχ : χ ≠ 1)
    (k : ℕ) {g : F} (hg : ¬ IsSquare g)
    (u : I → Fin (4 * k + 1) → F) (hu : Function.Injective u)
    (hsphere : ∀ i, quadraticValue (u i) = g) :
    (Fintype.card I : ℝ) ≤ (Fintype.card F : ℝ) ^ (4 * (k : ℝ)) := by
  classical
  let v : I → ↥(spherePoints (4 * k + 1) g) := fun i => ⟨u i, mem_spherePoints.mpr (hsphere i)⟩
  have hv : Function.Injective v := fun a b h => hu (congrArg Subtype.val h)
  have hc : Fintype.card I ≤ (spherePoints (4 * k + 1) g).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective v hv
  have hs : ((spherePoints (4 * k + 1) g).card : ℝ) =
      (Fintype.card F : ℝ) ^ (4 * k) - (Fintype.card F : ℝ) ^ (2 * k) := by
    exact_mod_cast sphere_size_complex hF χ hχ k hg
  calc
    _ ≤ ((spherePoints (4 * k + 1) g).card : ℝ) := by exact_mod_cast hc
    _ ≤ (Fintype.card F : ℝ) ^ (4 * k) := by rw [hs]; exact sub_le_self _ (by positivity)
    _ = _ := by rw [← Real.rpow_natCast]; push_cast; rfl

private lemma fourier_normalized {F : Type*} [Field F] [Fintype F]
    {I : Type*} [Fintype I]
    (hF : ringChar F ≠ 2) (χ : AddChar F ℂ) (hχ : χ ≠ 1)
    (k : ℕ) (hk : 1 ≤ k) {g : F} (hg : ¬ IsSquare g)
    (u : I → Fin (4 * k + 1) → F) (hu : Function.Injective u)
    (hsphere : ∀ i, quadraticValue (u i) = g) (w : I → ℂ)
    (hw : ∑ i, ‖w i‖ ^ endpointP (4 * (k : ℝ) + 1) = 1) :
    countingFourNorm (fun m => ∑ i, χ (dotProduct m (u i)) * w i) ≤
      dyadicBound (4 * (k : ℝ) + 1) *
        (Fintype.card F : ℝ) ^ endpointPower (4 * (k : ℝ) + 1) := by
  classical
  let D : ℝ := 4 * (k : ℝ) + 1
  have hD : 5 ≤ D := by
    dsimp [D]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hp := (endpoint_properties hD).1
  obtain ⟨j,hj⟩ := dyadic_partition hp w hw
  let s : Finset ℕ := (univ.filter (fun x => w x ≠ 0)).image j
  let A (i : ℕ) := {x : I // j x = i ∧ w x ≠ 0}
  let n : ℕ → ℝ := fun i => Fintype.card (A i)
  let N : ℕ → ℝ := fun i => countingFourNorm (fun m => ∑ x : A i,
    χ (dotProduct m (u x.val)) * w x.val)
  have hcard (i : ℕ) (_ : i ∈ s) : n i ≤ (2 : ℝ) ^ (endpointP D * i) := by
    simpa only [Nat.card_eq_fintype_card] using dyadic_card_bound hp w hw j
      (fun x hx => (hj x hx).1) i
  have hsize (i : ℕ) (_ : i ∈ s) : n i ≤ (Fintype.card F : ℝ) ^ (D - 1) := by
    have hh := sphere_subset_size hF χ hχ k hg (fun x : A i => u x.val)
      (hu.comp Subtype.val_injective) (fun x => hsphere x.val)
    simpa only [D, add_sub_cancel_right] using hh
  have hnorm (i : ℕ) (x : A i) : ‖w x.val‖ ≤ 2 * dyadicWeight i := by
    simpa only [x.property.1] using (hj x.val x.property.2).2
  have hpieces (i : ℕ) := fourier_piece_bounds hF χ hχ k hg (fun x : A i => u x.val)
    (hu.comp Subtype.val_injective) (fun x => hsphere x.val) (fun x => w x.val)
    (2 * dyadicWeight i) (by unfold dyadicWeight; positivity) (hnorm i)
  have hsmall (i : ℕ) (_ : i ∈ s) : N i ≤
      2 * (Fintype.card F : ℝ) ^ (D / 4) * dyadicWeight i * n i ^ (3 / 4 : ℝ) := by
    exact (hpieces i).1.trans_eq (by dsimp [D, n]; ring)
  have hlarge (i : ℕ) (_ : i ∈ s) : N i ≤
      4 * (Fintype.card F : ℝ) ^ ((D - 1) / 4) * dyadicWeight i * n i ^ (3 / 4 : ℝ) +
        4 * (Fintype.card F : ℝ) ^ ((3 * D - 2) / 8) * dyadicWeight i * n i ^ (1 / 2 : ℝ) := by
    exact (hpieces i).2.trans_eq (by dsimp [D, n]; ring)
  have hsum := dyadic_sum_estimate hD (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F))
    s n N (fun i _ => Nat.cast_nonneg _) hcard hsize hsmall hlarge
  have he := dyadic_reassemble w j (fun m x => χ (dotProduct m (u x)))
  have hfun : (fun m => ∑ i, χ (dotProduct m (u i)) * w i) =
      (fun m => ∑ i ∈ s, ∑ x : A i, χ (dotProduct m (u x.val)) * w x.val) := by
    funext m
    exact (he m).symm
  rw [hfun]
  exact (four_norm_sum s _).trans hsum

private lemma fourier_unnormalized {F : Type*} [Field F] [Fintype F]
    {I : Type*} [Fintype I]
    (hF : ringChar F ≠ 2) (χ : AddChar F ℂ) (hχ : χ ≠ 1)
    (k : ℕ) (hk : 1 ≤ k) {g : F} (hg : ¬ IsSquare g)
    (u : I → Fin (4 * k + 1) → F) (hu : Function.Injective u)
    (hsphere : ∀ i, quadraticValue (u i) = g) (w : I → ℂ) :
    countingFourNorm (fun m => ∑ i, χ (dotProduct m (u i)) * w i) ≤
      dyadicBound (4 * (k : ℝ) + 1) *
        (Fintype.card F : ℝ) ^ endpointPower (4 * (k : ℝ) + 1) *
          (∑ i, ‖w i‖ ^ endpointP (4 * (k : ℝ) + 1)) ^
            (1 / endpointP (4 * (k : ℝ) + 1)) := by
  classical
  let D : ℝ := 4 * (k : ℝ) + 1
  let p : ℝ := endpointP D
  have hD : 5 ≤ D := by
    dsimp [D]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hp : 0 < p := (endpoint_properties hD).1
  let S : ℝ := ∑ i, ‖w i‖ ^ p
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  by_cases hS0 : S = 0
  · have hw0 (i : I) : w i = 0 := by
      have hh : ‖w i‖ ^ p = 0 := by
        have hi := Finset.single_le_sum (s := (univ : Finset I))
          (f := fun i => ‖w i‖ ^ p) (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.mem_univ i)
        change ‖w i‖ ^ p ≤ S at hi
        rw [hS0] at hi
        exact le_antisymm hi (Real.rpow_nonneg (norm_nonneg _) _)
      exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp.ne').mp hh)
    change countingFourNorm (fun m => ∑ i, χ (dotProduct m (u i)) * w i) ≤
      dyadicBound D * (Fintype.card F : ℝ) ^ endpointPower D * S ^ (1 / p)
    rw [hS0]
    simp [hw0, countingFourNorm, Real.zero_rpow (inv_ne_zero hp.ne')]
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
    let L : ℝ := S ^ (1 / p)
    have hL : 0 < L := Real.rpow_pos_of_pos hSpos _
    have hLp : L ^ p = S := by
      dsimp [L]
      simpa only [one_div] using Real.rpow_inv_rpow hS hp.ne'
    let w' : I → ℂ := fun i => w i / (L : ℂ)
    have hnorm (i : I) : ‖w' i‖ = ‖w i‖ / L := by
      simp only [w', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    have hnormalized : ∑ i, ‖w' i‖ ^ p = 1 := by
      simp_rw [hnorm, Real.div_rpow (norm_nonneg _) hL.le]
      rw [← Finset.sum_div, hLp]
      exact div_self hS0
    have hh := fourier_normalized hF χ hχ k hk hg u hu hsphere w' hnormalized
    have hfun : (fun m => ∑ i, χ (dotProduct m (u i)) * w i) =
        (fun m => (L : ℂ) * (∑ i, χ (dotProduct m (u i)) * w' i)) := by
      funext m
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [w']
      have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp
    rw [hfun, four_norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    exact (mul_le_mul_of_nonneg_left hh hL.le).trans_eq (by dsimp [L, S, p, D]; ring)

private lemma extension_endpoint {F : Type*} [Field F] [Fintype F]
    [DecidableEq F]
    (hF : ringChar F ≠ 2) (χ : AddChar F ℂ) (hχ : χ ≠ 1)
    (k : ℕ) (hk : 1 ≤ k) {g : F} (hg : ¬ IsSquare g)
    (f : (Fin (4 * k + 1) → F) → ℂ) :
    countingFourNorm (sphereExtension g χ f) ≤
      (2 * dyadicBound (4 * (k : ℝ) + 1)) *
        sphereLpNorm g (endpointP (4 * (k : ℝ) + 1)) f := by
  classical
  let d : ℕ := 4 * k + 1
  let D : ℝ := 4 * (k : ℝ) + 1
  let p : ℝ := endpointP D
  let q : ℝ := Fintype.card F
  let S := spherePoints d g
  let n : ℝ := S.card
  let T : ℝ := ∑ x ∈ S, ‖f x‖ ^ p
  have hD : 5 ≤ D := by
    dsimp [D]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hp : 0 < p := (endpoint_properties hD).1
  have hp1 : 1 ≤ p := by
    dsimp [p, endpointP]
    apply (le_div_iff₀ (show 0 < 3 * D - 2 by linarith)).mpr
    linarith
  have hq : 0 < q := by dsimp [q]; positivity
  have hs := sphere_size_bounds hF χ hχ k hk hg
  have hqD : q ^ (D - 1) = q ^ (4 * k) := by
    rw [← Real.rpow_natCast]
    congr 1
    dsimp [D]
    push_cast
    ring
  have hn : q ^ (D - 1) / 2 ≤ n := by simpa only [hqD] using hs.1
  have hn0 : 0 < n := lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hq _) (by norm_num)) hn
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hsub (x : S) : quadraticValue x.val = g := by
    have hx := x.property
    change x.val ∈ spherePoints d g at hx
    exact mem_spherePoints.mp hx
  have hh := fourier_unnormalized hF χ hχ k hk hg (fun x : S => x.val)
    Subtype.val_injective hsub (fun x => f x.val)
  have hsum : (∑ x : S, ‖f x.val‖ ^ p) = T := by
    exact (Finset.sum_coe_sort S (fun x => ‖f x‖ ^ p))
  have hfouri : (fun m => ∑ x : S, χ (dotProduct m x.val) * f x.val) =
      (fun m => ∑ x ∈ S, χ (dotProduct m x) * f x) := by
    funext m
    exact Finset.sum_coe_sort S (fun x : Fin d → F => χ (dotProduct m x) * f x)
  rw [hfouri] at hh
  change countingFourNorm (fun m => ∑ x ∈ S, χ (dotProduct m x) * f x) ≤
    dyadicBound D * q ^ endpointPower D * (∑ x : S, ‖f x.val‖ ^ p) ^ (1 / p) at hh
  rw [hsum] at hh
  have hext : sphereExtension g χ f =
      (fun m => (n : ℂ)⁻¹ * ∑ x ∈ S, χ (dotProduct m x) * f x) := by
    ext m
    simp only [sphereExtension, n, Complex.ofReal_natCast]
    rfl
  have hcoef : n⁻¹ * q ^ endpointPower D ≤ 2 * (n⁻¹) ^ (1 / p) := by
    have he : endpointPower D = (D - 1) * (1 - 1 / p) := (endpoint_identities hD).2.2.2.2.symm
    have hbeta : 0 ≤ 1 - 1 / p := by
      have hx : 1 / p ≤ 1 := (div_le_one hp).mpr hp1
      linarith
    have hbeta1 : 1 - 1 / p ≤ 1 := by have := div_nonneg zero_le_one hp.le; linarith
    have hn' : q ^ (D - 1) ≤ 2 * n := by linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hq.le _) hn' hbeta
    rw [← Real.rpow_mul hq.le, ← he, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn0.le] at hpow
    have htwo : (2 : ℝ) ^ (1 - 1 / p) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hbeta1
    have hpow' : q ^ endpointPower D ≤ 2 * n ^ (1 - 1 / p) :=
      hpow.trans (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hn0.le _))
    calc
      _ ≤ n⁻¹ * (2 * n ^ (1 - 1 / p)) := mul_le_mul_of_nonneg_left hpow' (inv_nonneg.mpr hn0.le)
      _ = _ := by
        rw [← Real.rpow_neg_eq_inv_rpow]
        nth_rw 1 [← Real.rpow_neg_one n]
        calc
          _ = 2 * (n ^ (-1 : ℝ) * n ^ (1 - 1 / p)) := by ring
          _ = _ := by rw [← Real.rpow_add hn0]; congr 1; congr 1; ring
  rw [hext, four_norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn0]
  have hbound := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hn0.le)
  change _ ≤ (2 * dyadicBound D) * (n⁻¹ * T) ^ (1 / p)
  calc
    _ ≤ n⁻¹ * (dyadicBound D * q ^ endpointPower D * T ^ (1 / p)) := hbound
    _ = dyadicBound D * (n⁻¹ * q ^ endpointPower D) * T ^ (1 / p) := by ring
    _ ≤ dyadicBound D * (2 * (n⁻¹) ^ (1 / p)) * T ^ (1 / p) := by
      gcongr
      exact (dyadicBound_pos hD).le
    _ = _ := by rw [Real.mul_rpow (inv_nonneg.mpr hn0.le) hT]; ring

end SphereProof

/-- Theorem 1.10 of Koh–Pham–Vinh. For dimension `d = 4k + 1` with `1 ≤ k`, there is a
positive constant depending only on `k` that bounds the Fourier extension from normalized
`L^{4d/(3d-2)}` on the sphere to counting `L⁴` on the ambient vector space. The estimate
holds over any finite field of characteristic other than two, for a radius of multiplicative
order `Fintype.card F - 1`, every nontrivial additive character, and every complex input. -/
public theorem sphere_extension_estimate (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
        ∀ (g : F), IsPrimitiveRoot g (Fintype.card F - 1) →
          ∀ (χ : AddChar F ℂ), χ ≠ 1 →
            ∀ (f : (Fin (4 * k + 1) → F) → ℂ),
              ‖WithLp.toLp (4 : ℝ≥0∞) (sphereExtension g χ f)‖ ≤
                C * sphereLpNorm g
                  (4 * ((4 * k + 1 : ℕ) : ℝ) / (3 * ((4 * k + 1 : ℕ) : ℝ) - 2)) f := by
  have hD : (5 : ℝ) ≤ 4 * (k : ℝ) + 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine ⟨2 * SphereProof.dyadicBound (4 * (k : ℝ) + 1),
    mul_pos (by norm_num) (SphereProof.dyadicBound_pos hD), ?_⟩
  intro F _ _ _ hF g hg χ hχ f
  rw [← SphereProof.four_norm_eq_pi]
  have hh := SphereProof.extension_endpoint hF χ hχ k hk
    (SphereProof.not_isSquare_of_isPrimitiveRoot hF hg) f
  simpa only [SphereProof.endpointP, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hh

end

end FiniteField
