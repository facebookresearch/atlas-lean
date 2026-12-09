/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotients
import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsFrobenius
import MathlibExt.NumberTheory.LaurentSeriesCloseApproximations

/-!
# Partial quotients for the cubic of Ayadi et al.

For ℓ ≥ 2, a polynomial A over the field with two elements of degree 2ℓ and with
constant and linear coefficients equal to one, and a positive-degree Laurent root of
x^ℓ α^3 + A α^2 + 1 = 0, this module proves that α has bounded partial quotients.
The proof uses square rational approximations and descent on the denominator degree.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Corollary 1 (`integers-2026-A57-cor-1`).
-/

namespace MetaMathlibExt

@[expose] public noncomputable section

open HahnSeries

private theorem ayadi_root_order (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (A : Polynomial (ZMod 2)) (hA : A.natDegree = 2 * ℓ)
    (α : LaurentSeries (ZMod 2)) (hdeg : α.order < 0)
    (hroot : laurentInvVar (ZMod 2) ^ ℓ * α ^ 3 + polyToLaurentInv A * α ^ 2 + 1 = 0) :
    α.order = -(ℓ : ℤ) := by
  have ha : α ≠ 0 := by rintro rfl; simp at hroot
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA; omega
  have hx : laurentInvVar (ZMod 2) ≠ 0 := by simp [laurentInvVar]
  have hxe : (laurentInvVar (ZMod 2)).order = -1 := by
    simp [laurentInvVar, order_single]
  have heA := polyToLaurentInv_ne_zero A hA0
  have h1 := order_mul (pow_ne_zero ℓ hx) (pow_ne_zero 3 ha)
  have h2 := order_mul heA (pow_ne_zero 2 ha)
  rw [order_pow, order_pow, hxe] at h1
  rw [order_pow, order_polyToLaurentInv, hA] at h2
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at h1 h2
  have ht1 := order_eq_orderTop_of_ne_zero (mul_ne_zero (pow_ne_zero ℓ hx) (pow_ne_zero 3 ha))
  have ht2 := order_eq_orderTop_of_ne_zero (mul_ne_zero heA (pow_ne_zero 2 ha))
  have heq : laurentInvVar (ZMod 2) ^ ℓ * α ^ 3 + polyToLaurentInv A * α ^ 2 = -1 :=
    eq_neg_of_add_eq_zero_left hroot
  by_contra h
  have hne : (laurentInvVar (ZMod 2) ^ ℓ * α ^ 3).order ≠
      (polyToLaurentInv A * α ^ 2).order := by omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hadd := orderTop_add_eq_left (show
        (laurentInvVar (ZMod 2) ^ ℓ * α ^ 3).orderTop <
          (polyToLaurentInv A * α ^ 2).orderTop by
        rw [← ht1, ← ht2, WithTop.coe_lt_coe]; exact hlt)
    rw [heq, orderTop_neg, orderTop_one, ← ht1] at hadd
    have hz : (laurentInvVar (ZMod 2) ^ ℓ * α ^ 3).order = 0 := by
      exact_mod_cast hadd.symm
    omega
  · have hadd := orderTop_add_eq_right (show
        (polyToLaurentInv A * α ^ 2).orderTop <
          (laurentInvVar (ZMod 2) ^ ℓ * α ^ 3).orderTop by
        rw [← ht1, ← ht2, WithTop.coe_lt_coe]; exact hlt)
    rw [heq, orderTop_neg, orderTop_one, ← ht2] at hadd
    have hz : (polyToLaurentInv A * α ^ 2).order = 0 := by
      exact_mod_cast hadd.symm
    omega

private theorem ayadi_irrational (ℓ : ℕ) (A : Polynomial (ZMod 2))
    (α : LaurentSeries (ZMod 2)) (hdeg : α.order < 0)
    (hroot : laurentInvVar (ZMod 2) ^ ℓ * α ^ 3 + polyToLaurentInv A * α ^ 2 + 1 = 0) :
    LaurentIsIrrational α := by
  classical
  have ha : α ≠ 0 := by rintro rfl; simp at hroot
  intro P Q hQ hrel
  let G := gcd P Q
  let U := P / G
  let V := Q / G
  have hG : G ≠ 0 := gcd_ne_zero_of_right hQ
  have hPfac : G * U = P := EuclideanDomain.mul_div_cancel' hG (gcd_dvd_left P Q)
  have hQfac : G * V = Q := EuclideanDomain.mul_div_cancel' hG (gcd_dvd_right P Q)
  have hV : V ≠ 0 := right_div_gcd_ne_zero hQ
  have hUV : IsCoprime U V := isCoprime_div_gcd_div_gcd hQ
  have hGe : polyToLaurentInv G ≠ 0 := polyToLaurentInv_ne_zero G hG
  have hVe : polyToLaurentInv V ≠ 0 := polyToLaurentInv_ne_zero V hV
  have hred : polyToLaurentInv V * α = polyToLaurentInv U := by
    apply mul_left_cancel₀ hGe
    rw [← mul_assoc, ← polyToLaurentInv_mul, hQfac, ← polyToLaurentInv_mul, hPfac]
    exact hrel
  have hpoly : Polynomial.X ^ ℓ * U ^ 3 + A * U ^ 2 * V + V ^ 3 = 0 := by
    apply polyToLaurentInv_injective
    simp only [polyToLaurentInv, map_add, map_mul, map_pow, map_zero,
      Polynomial.aeval_X]
    change laurentInvVar (ZMod 2) ^ ℓ * polyToLaurentInv U ^ 3 +
      polyToLaurentInv A * polyToLaurentInv U ^ 2 * polyToLaurentInv V +
        polyToLaurentInv V ^ 3 = 0
    rw [← hred]
    linear_combination polyToLaurentInv V ^ 3 * hroot
  have hdiv : U ∣ V ^ 3 := by
    refine ⟨-(Polynomial.X ^ ℓ * U ^ 2 + A * U * V), ?_⟩
    linear_combination hpoly
  have hunit : IsUnit U := hUV.pow_right.isUnit_of_dvd hdiv
  have hu : U.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have ho := order_mul hVe ha
  rw [hred, order_polyToLaurentInv, order_polyToLaurentInv, hu] at ho
  omega

private theorem ayadi_square_irrational (ℓ : ℕ) (A : Polynomial (ZMod 2))
    (α : LaurentSeries (ZMod 2)) (hα : LaurentIsIrrational α)
    (hroot : laurentInvVar (ZMod 2) ^ ℓ * α ^ 3 + polyToLaurentInv A * α ^ 2 + 1 = 0) :
    LaurentIsIrrational (α ^ 2) := by
  have ha : α ≠ 0 := by rintro rfl; simp at hroot
  intro P Q hQ hrel
  have hPe : polyToLaurentInv P ≠ 0 := by
    rw [← hrel]
    exact mul_ne_zero (polyToLaurentInv_ne_zero Q hQ) (pow_ne_zero 2 ha)
  have hP : P ≠ 0 := by intro hz; exact hPe (by rw [hz, polyToLaurentInv_zero])
  apply hα (-A * P - Q) (Polynomial.X ^ ℓ * P)
    (mul_ne_zero (pow_ne_zero ℓ Polynomial.X_ne_zero) hP)
  have hX : polyToLaurentInv (Polynomial.X ^ ℓ : Polynomial (ZMod 2)) =
      laurentInvVar (ZMod 2) ^ ℓ := by simp [polyToLaurentInv]
  simp only [polyToLaurentInv_mul, polyToLaurentInv_sub, hX]
  have hneg : polyToLaurentInv (-A) = -polyToLaurentInv A := by
    simp [polyToLaurentInv]
  rw [hneg]
  linear_combination polyToLaurentInv Q * hroot -
    (laurentInvVar (ZMod 2) ^ ℓ * α + polyToLaurentInv A) * hrel

private theorem ayadi_square_approximation (α : LaurentSeries (ZMod 2))
    (hα : LaurentIsIrrational (α ^ 2)) (P Q : Polynomial (ZMod 2))
    (hPQ : IsCoprime P Q) (hQ : Q ≠ 0)
    (hclose : (Q.natDegree : ℤ) ≤ (polyToLaurentInv Q * α ^ 2 - polyToLaurentInv P).order) :
    ∃ U V : Polynomial (ZMod 2), P = U ^ 2 ∧ Q = V ^ 2 := by
  have hconst (c : ZMod 2) (hc : c ≠ 0) : c = 1 := by
    simpa using ZMod.pow_card_sub_one_eq_one hc
  have hF (n : ℕ) : laurentConvNum (α ^ 2) n = laurentConvNum α n ^ 2 ∧
      laurentConvDen (α ^ 2) n = laurentConvDen α n ^ 2 := by
    simpa only [ZMod.card] using (laurentPartialQuotient_pow_card α n).2
  have hpow (T : Polynomial (ZMod 2)) :
      polyToLaurentInv (T ^ 2) = polyToLaurentInv T ^ 2 := by
    simp [polyToLaurentInv]
  have hadd (x y : LaurentSeries (ZMod 2)) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
    have h := map_add (FiniteField.frobeniusAlgHom (ZMod 2) (LaurentSeries (ZMod 2))) x y
    change (x + y) ^ Fintype.card (ZMod 2) =
      x ^ Fintype.card (ZMod 2) + y ^ Fintype.card (ZMod 2) at h
    simpa only [ZMod.card] using h
  rcases lt_or_eq_of_le hclose with hstrict | heq
  · let s := ((polyToLaurentInv Q * α ^ 2 - polyToLaurentInv P).order - Q.natDegree).toNat
    have hs : 1 ≤ s := by
      dsimp [s]
      omega
    have horder : (polyToLaurentInv Q * α ^ 2 - polyToLaurentInv P).order = s + Q.natDegree := by
      dsimp [s]
      omega
    obtain ⟨n, c, hc, hP, hQ', _⟩ :=
      (laurent_eq_convergent_of_order (α ^ 2) hα P Q hPQ hQ).1 s hs horder
    rw [hconst c hc, map_one, one_mul, (hF (n + 1)).1] at hP
    rw [hconst c hc, map_one, one_mul, (hF (n + 1)).2] at hQ'
    obtain ⟨U, hU⟩ := exists_polyToLaurentInv_eq_laurentConvNum α (n + 1)
    obtain ⟨V, hV⟩ := exists_polyToLaurentInv_eq_laurentConvDen α (n + 1)
    refine ⟨U, V, polyToLaurentInv_injective ?_, polyToLaurentInv_injective ?_⟩
    · rw [hpow, hU, hP]
    · rw [hpow, hV, hQ']
  · obtain ⟨n, c, d, hc, hd, hP, hQ'⟩ :=
      (laurent_eq_convergent_of_order (α ^ 2) hα P Q hPQ hQ).2 heq.symm
    rw [hconst c hc, hconst d hd, map_one, one_mul, one_mul,
      (hF (n + 1)).1, (hF n).1] at hP
    rw [hconst c hc, hconst d hd, map_one, one_mul, one_mul,
      (hF (n + 1)).2, (hF n).2] at hQ'
    obtain ⟨U, hU⟩ := exists_polyToLaurentInv_eq_laurentConvNum α (n + 1)
    obtain ⟨U₀, hU₀⟩ := exists_polyToLaurentInv_eq_laurentConvNum α n
    obtain ⟨V, hV⟩ := exists_polyToLaurentInv_eq_laurentConvDen α (n + 1)
    obtain ⟨V₀, hV₀⟩ := exists_polyToLaurentInv_eq_laurentConvDen α n
    refine ⟨U + U₀, V + V₀, polyToLaurentInv_injective ?_, polyToLaurentInv_injective ?_⟩
    · rw [hpow, polyToLaurentInv_add, hadd, hU, hU₀, hP]
    · rw [hpow, polyToLaurentInv_add, hadd, hV, hV₀, hQ']

private theorem ayadi_square_coeff_one (P : Polynomial (ZMod 2)) : (P ^ 2).coeff 1 = 0 := by
  rw [pow_two, Polynomial.mul_coeff_one]
  calc
    _ = (2 : ZMod 2) * (P.coeff 0 * P.coeff 1) := by ring
    _ = 0 := by rw [show (2 : ZMod 2) = 0 by rfl, zero_mul]

private theorem ayadi_coprime_X (A : Polynomial (ZMod 2)) (hA : A.coeff 0 = 1) :
    IsCoprime Polynomial.X A := by
  refine ⟨-A.divX, 1, ?_⟩
  have h := Polynomial.X_mul_divX_add A
  rw [hA, map_one] at h
  linear_combination -h

private theorem ayadi_approximation_bound (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (A : Polynomial (ZMod 2)) (hA₁ : A.coeff 1 = 1) (hA₀ : A.coeff 0 = 1)
    (α : LaurentSeries (ZMod 2)) (hα : LaurentIsIrrational α)
    (hαorder : α.order = -(ℓ : ℤ))
    (hroot : laurentInvVar (ZMod 2) ^ ℓ * α ^ 3 + polyToLaurentInv A * α ^ 2 + 1 = 0)
    (P Q : Polynomial (ZMod 2)) (hPQ : IsCoprime P Q) (hQ : Q ≠ 0) :
    (polyToLaurentInv Q * α - polyToLaurentInv P).order ≤
      Q.natDegree + (ℓ : ℤ) - (if Q.coeff 0 = 0 then 0 else 1) := by
  have ha : α ≠ 0 := by rintro rfl; simp at hroot
  have hx : laurentInvVar (ZMod 2) ≠ 0 := by simp [laurentInvVar]
  have hxorder : (laurentInvVar (ZMod 2) ^ ℓ).order = -(ℓ : ℤ) := by
    rw [order_pow]
    simp [laurentInvVar, order_single]
  have haorder : (α ^ 2).order = -2 * (ℓ : ℤ) := by
    rw [order_pow, hαorder, nsmul_eq_mul]
    ring
  let β := α⁻¹ ^ 2
  have hβ : β ≠ 0 := pow_ne_zero 2 (inv_ne_zero ha)
  have hβmul : β * α ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha, one_pow]
  have hβorder : β.order = 2 * (ℓ : ℤ) := by
    have h := order_mul hβ (pow_ne_zero 2 ha)
    rw [hβmul, order_one, haorder] at h
    omega
  have hquad : laurentInvVar (ZMod 2) ^ ℓ * α + polyToLaurentInv A = -β := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha)
    rw [neg_mul, hβmul]
    linear_combination hroot
  have hαsq := ayadi_square_irrational ℓ A α hα hroot
  have hAX : IsCoprime (Polynomial.X ^ ℓ) A := (ayadi_coprime_X A hA₀).pow_left
  have hXpow (n : ℕ) : polyToLaurentInv (Polynomial.X ^ n : Polynomial (ZMod 2)) =
      laurentInvVar (ZMod 2) ^ n := by simp [polyToLaurentInv]
  generalize hqdegree : Q.natDegree = q
  induction q using Nat.strong_induction_on generalizing P Q with
  | ind q ih =>
    by_contra! hbad
    let E := polyToLaurentInv Q * α - polyToLaurentInv P
    let S := Polynomial.X ^ ℓ * P + A * Q
    change q + (ℓ : ℤ) - (if Q.coeff 0 = 0 then 0 else 1) < E.order at hbad
    have hE : E ≠ 0 := sub_ne_zero.mpr (hα P Q hQ)
    have hQe : polyToLaurentInv Q ≠ 0 := polyToLaurentInv_ne_zero Q hQ
    have hEorder : (laurentInvVar (ZMod 2) ^ ℓ * E).order = E.order - ℓ := by
      rw [order_mul (pow_ne_zero ℓ hx) hE, hxorder]
      ring
    have hβQorder : (-polyToLaurentInv Q * β).order = 2 * (ℓ : ℤ) - q := by
      rw [order_mul (neg_ne_zero.mpr hQe) hβ, order_neg, order_polyToLaurentInv,
        hqdegree, hβorder]
      ring
    have hSidentity : polyToLaurentInv S =
        -polyToLaurentInv Q * β - laurentInvVar (ZMod 2) ^ ℓ * E := by
      simp only [S, polyToLaurentInv_add, polyToLaurentInv_mul, hXpow]
      dsimp [E]
      linear_combination polyToLaurentInv Q * hquad
    have hlarge : q + (ℓ : ℤ) ≤ E.order := by
      change q + (ℓ : ℤ) - (if Q.coeff 0 = 0 then 0 else 1) < E.order at hbad
      split_ifs at hbad <;> omega
    have hS : S ≠ 0 := by
      intro hz
      have hXP : Polynomial.X ^ ℓ ∣ A * Q := by
        refine ⟨-P, ?_⟩
        dsimp [S] at hz
        linear_combination hz
      have hXQ : Polynomial.X ^ ℓ ∣ Q := hAX.dvd_of_dvd_mul_left hXP
      have hqge : ℓ ≤ q := by
        have h := Polynomial.natDegree_le_of_dvd hXQ hQ
        simpa [hqdegree] using h
      have hXQ' : Polynomial.X ∣ Q :=
        dvd_trans (show Polynomial.X ∣ Polynomial.X ^ ℓ from
          ⟨Polynomial.X ^ (ℓ - 1), by rw [← pow_succ']; congr 1; omega⟩) hXQ
      have hQzero := Polynomial.X_dvd_iff.mp hXQ'
      rw [hQzero, ite_eq_left rfl, sub_zero] at hbad
      have heq : laurentInvVar (ZMod 2) ^ ℓ * E = -polyToLaurentInv Q * β := by
        rw [hz, polyToLaurentInv_zero] at hSidentity
        linear_combination hSidentity
      have ho := congrArg HahnSeries.order heq
      rw [hEorder, hβQorder] at ho
      omega
    have hSe : polyToLaurentInv S ≠ 0 := polyToLaurentInv_ne_zero S hS
    have hstop : polyToLaurentInv S =
        -polyToLaurentInv Q * β + -(laurentInvVar (ZMod 2) ^ ℓ * E) := by
      rw [← sub_eq_add_neg]
      exact hSidentity
    have hleft := order_eq_orderTop_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hQe) hβ)
    have hright := order_eq_orderTop_of_ne_zero
      (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero ℓ hx) hE))
    have htop := order_eq_orderTop_of_ne_zero hSe
    have hmin := min_orderTop_le_orderTop_sub
      (x := -polyToLaurentInv Q * β) (y := laurentInvVar (ZMod 2) ^ ℓ * E)
    rw [← hSidentity, ← htop, order_polyToLaurentInv] at hmin
    by_cases hq : q = 0
    · have hnonneg : (0 : WithTop ℤ) ≤ ((-(S.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
        apply le_trans (le_min ?_ ?_) hmin
        · rw [← hleft, ← WithTop.coe_zero, WithTop.coe_le_coe, hβQorder, hq]
          omega
        · rw [← order_eq_orderTop_of_ne_zero (mul_ne_zero (pow_ne_zero ℓ hx) hE),
            ← WithTop.coe_zero, WithTop.coe_le_coe, hEorder]
          omega
      have hSdegree : S.natDegree < 1 := by
        rw [← WithTop.coe_zero, WithTop.coe_le_coe] at hnonneg
        omega
      have hQdegree : Q.natDegree = 0 := by omega
      have hQzero : Q.coeff 0 ≠ 0 := by
        intro hz
        apply hQ
        rw [Polynomial.eq_C_of_natDegree_eq_zero hQdegree, hz, map_zero]
      have hQone := Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < 1 by omega)
      have hSone : S.coeff 1 = Q.coeff 0 := by
        simp [S, Polynomial.mul_coeff_one, hA₁, hA₀, hQone,
          show 0 ≠ ℓ by omega, show 1 ≠ ℓ by omega]
      exact hQzero (hSone.symm.trans (Polynomial.coeff_eq_zero_of_natDegree_lt hSdegree))
    have hqge : 2 * ℓ ≤ q := by
      by_contra! hlt
      have hpositive : (0 : WithTop ℤ) < ((-(S.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
        apply lt_of_lt_of_le (lt_min ?_ ?_) hmin
        · rw [← hleft, ← WithTop.coe_zero, WithTop.coe_lt_coe, hβQorder]
          omega
        · rw [← order_eq_orderTop_of_ne_zero (mul_ne_zero (pow_ne_zero ℓ hx) hE),
            ← WithTop.coe_zero, WithTop.coe_lt_coe, hEorder]
          omega
      rw [← WithTop.coe_zero, WithTop.coe_lt_coe] at hpositive
      omega
    have hlt : (-polyToLaurentInv Q * β).orderTop <
        (-(laurentInvVar (ZMod 2) ^ ℓ * E)).orderTop := by
      rw [← hleft, ← hright, WithTop.coe_lt_coe, order_neg, hβQorder, hEorder]
      omega
    have hSdegree : (S.natDegree : ℤ) = q - 2 * (ℓ : ℤ) := by
      have h := orderTop_add_eq_left hlt
      rw [← hstop, ← htop, ← hleft, order_polyToLaurentInv, hβQorder] at h
      have := WithTop.coe_eq_coe.mp h
      omega
    let G := gcd Q S
    let R := Q / G
    let T := S / G
    have hG : G ≠ 0 := gcd_ne_zero_of_left hQ
    have hGQ : G ∣ Q := gcd_dvd_left Q S
    have hGS : G ∣ S := gcd_dvd_right Q S
    have hGXP : G ∣ Polynomial.X ^ ℓ * P := by
      have h := dvd_sub hGS (dvd_mul_of_dvd_right hGQ A)
      simpa [S] using h
    have hGX : G ∣ Polynomial.X ^ ℓ :=
      (hPQ.symm.of_isCoprime_of_dvd_left hGQ).dvd_of_dvd_mul_right hGXP
    obtain ⟨k, hk, hGk⟩ := (dvd_prime_pow Polynomial.prime_X ℓ).mp hGX
    have hGpow : G = Polynomial.X ^ k := hGk.eq_of_normalized
      (normalize_gcd Q S) (Polynomial.monic_X_pow k).normalize_eq_self
    have hGdegree : G.natDegree = k := by simp [hGpow]
    have hGe : polyToLaurentInv G ≠ 0 := polyToLaurentInv_ne_zero G hG
    have hT : T ≠ 0 := right_div_gcd_ne_zero hS
    have hRT : IsCoprime R T := isCoprime_div_gcd_div_gcd hS
    have hQfac : G * R = Q := EuclideanDomain.mul_div_cancel' hG hGQ
    have hSfac : G * T = S := EuclideanDomain.mul_div_cancel' hG hGS
    have hTdegree : (T.natDegree : ℤ) = q - 2 * (ℓ : ℤ) - k := by
      have h := Polynomial.natDegree_mul hG hT
      rw [hSfac, hGdegree] at h
      omega
    let F := polyToLaurentInv T * α ^ 2 - polyToLaurentInv R
    have hF : F ≠ 0 := sub_ne_zero.mpr (hαsq R T hT)
    have hFidentity : polyToLaurentInv G * F =
        -(laurentInvVar (ZMod 2) ^ ℓ * E * α ^ 2) := by
      simp only [F, mul_sub, ← mul_assoc, ← polyToLaurentInv_mul, hSfac, hQfac]
      simp only [S, polyToLaurentInv_add, polyToLaurentInv_mul, hXpow]
      dsimp [E]
      have htwo : (2 : LaurentSeries (ZMod 2)) = 0 := by
        have h := congrArg (algebraMap (ZMod 2) (LaurentSeries (ZMod 2)))
          (show (2 : ZMod 2) = 0 by rfl)
        simpa only [map_ofNat, map_zero] using h
      linear_combination polyToLaurentInv Q * hroot - polyToLaurentInv Q * htwo
    have hForder : F.order = E.order - 3 * (ℓ : ℤ) + k := by
      have h := congrArg HahnSeries.order hFidentity
      rw [order_mul hGe hF, order_polyToLaurentInv, hGdegree, order_neg,
        order_mul (mul_ne_zero (pow_ne_zero ℓ hx) hE) (pow_ne_zero 2 ha),
        hEorder, haorder] at h
      omega
    obtain ⟨U, V, hRsq, hTsq⟩ := ayadi_square_approximation α hαsq R T hRT hT (by
      change (T.natDegree : ℤ) ≤ F.order
      omega)
    have hV : V ≠ 0 := by intro hz; rw [hz, zero_pow (by decide)] at hTsq; exact hT hTsq
    have hUV : IsCoprime U V :=
      (hRT.of_isCoprime_of_dvd_left
        (show U ∣ R from ⟨U, by rw [hRsq]; ring⟩)).of_isCoprime_of_dvd_right
        (show V ∣ T from ⟨V, by rw [hTsq]; ring⟩)
    have hVdegree : 2 * (V.natDegree : ℤ) = q - 2 * (ℓ : ℤ) - k := by
      rw [hTsq, Polynomial.natDegree_pow] at hTdegree
      exact_mod_cast hTdegree
    have hSV : V ^ 2 = Polynomial.X ^ (ℓ - k) * P + A * U ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero k Polynomial.X_ne_zero)
      have hXp : (Polynomial.X : Polynomial (ZMod 2)) ^ ℓ =
          Polynomial.X ^ k * Polynomial.X ^ (ℓ - k) := by rw [← pow_add]; congr 1; omega
      rw [hGpow, hTsq] at hSfac
      rw [hGpow, hRsq] at hQfac
      dsimp [S] at hSfac
      rw [hXp, ← hQfac] at hSfac
      linear_combination hSfac
    have hconstant (hkle : k < ℓ) : V.coeff 0 ≠ 0 := by
      intro hVz
      have hzero := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) hSV
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega : ¬ℓ - k ≤ 0),
        zero_add, Polynomial.mul_coeff_zero, hA₀, one_mul] at hzero
      simp only [pow_two, Polynomial.mul_coeff_zero, hVz, zero_mul] at hzero
      have hUz : U.coeff 0 = 0 := by
        simpa only [← pow_two, sq_eq_zero_iff] using hzero.symm
      have huunit := hUV.isUnit_of_dvd'
        (Polynomial.X_dvd_iff.mpr hUz) (Polynomial.X_dvd_iff.mpr hVz)
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit huunit
      simp at hdeg
    have hkle : ℓ - 1 ≤ k := by
      by_contra! hsmall
      have hconst := hconstant (by omega)
      have hzero := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) hSV
      rw [ayadi_square_coeff_one, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
        ite_eq_right (by omega : ¬ℓ - k ≤ 1), zero_add, Polynomial.mul_coeff_one,
        hA₀, hA₁, ayadi_square_coeff_one, mul_zero, zero_add, one_mul] at hzero
      rw [pow_two, Polynomial.mul_coeff_zero] at hzero
      have hUzero : U.coeff 0 = 0 := by
        simpa only [← pow_two, sq_eq_zero_iff] using hzero.symm
      have hz := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) hSV
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega : ¬ℓ - k ≤ 0),
        zero_add, Polynomial.mul_coeff_zero, hA₀, one_mul] at hz
      simp only [pow_two, Polynomial.mul_coeff_zero, hUzero, zero_mul] at hz
      exact hconst (by simpa only [← pow_two, sq_eq_zero_iff] using hz)
    have hQzero : Q.coeff 0 = 0 := by
      rw [← hQfac, hGpow, hRsq]
      simp [show 0 ≠ k by omega]
    rw [hQzero, ite_eq_left rfl, sub_zero] at hbad
    let E' := polyToLaurentInv V * α - polyToLaurentInv U
    have hE' : E' ≠ 0 := sub_ne_zero.mpr (hα U V hV)
    have hpow : E' ^ 2 = F := by
      have h := map_sub (FiniteField.frobeniusAlgHom (ZMod 2) (LaurentSeries (ZMod 2)))
        (polyToLaurentInv V * α) (polyToLaurentInv U)
      change E' ^ Fintype.card (ZMod 2) =
        (polyToLaurentInv V * α) ^ Fintype.card (ZMod 2) -
          polyToLaurentInv U ^ Fintype.card (ZMod 2) at h
      simpa [ZMod.card, F, hRsq, hTsq, polyToLaurentInv, mul_pow] using h
    have hE'order : 2 * E'.order = E.order - 3 * (ℓ : ℤ) + k := by
      have h := congrArg HahnSeries.order hpow
      rw [order_pow, hForder, nsmul_eq_mul] at h
      exact h
    have hvlt : V.natDegree < q := by omega
    have hbound := ih V.natDegree hvlt U V hUV hV rfl
    change E'.order ≤ V.natDegree + (ℓ : ℤ) - (if V.coeff 0 = 0 then 0 else 1) at hbound
    by_cases hkell : k = ℓ
    · split_ifs at hbound <;> omega
    · have hVzero := hconstant (by omega)
      rw [ite_eq_right hVzero] at hbound
      omega

/-- **Bounded partial quotients for a cubic of Ayadi et al.** Let $\ell \ge 2$ and let
$A \in \mathbb{F}_2[x]$ be a polynomial of degree $2\ell$ whose constant and linear coefficients
are both $1$, that is, $A = x^{2\ell} + \sum_{i=2}^{2\ell-1} e_i x^i + x + 1$ with
$e_i \in \mathbb{F}_2$. If $\alpha \in \mathbb{F}_2((x^{-1}))$ has positive degree in $x$ (the
largest exponent of $x$ occurring in $\alpha$ is positive) and satisfies
$x^\ell \alpha^3 + A \alpha^2 + 1 = 0$, then $\alpha$ has bounded partial quotients.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Corollary 1 (`integers-2026-A57-cor-1`). -/
public theorem ayadi_cubic_boundedPartialQuotients (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (A : Polynomial (ZMod 2)) (hA : A.natDegree = 2 * ℓ) (hA₁ : A.coeff 1 = 1)
    (hA₀ : A.coeff 0 = 1) (α : LaurentSeries (ZMod 2)) (hdeg : α.order < 0)
    (hroot : laurentInvVar (ZMod 2) ^ ℓ * α ^ 3 + polyToLaurentInv A * α ^ 2 + 1 = 0) :
    LaurentHasBoundedPartialQuotients α := by
  have horder := ayadi_root_order ℓ hℓ A hA α hdeg hroot
  have hα := ayadi_irrational ℓ A α hdeg hroot
  refine ⟨(ℓ : ℤ), ?_⟩
  intro n m hm
  cases n with
  | zero =>
    change (laurentPolyPart α).coeff m = 0
    rw [laurentPolyPart_coeff]
    split_ifs
    · apply coeff_eq_zero_of_lt_order
      omega
    · rfl
  | succ n =>
    obtain ⟨P, hP⟩ := exists_polyToLaurentInv_eq_laurentConvNum α (n + 1)
    obtain ⟨Q, hQ⟩ := exists_polyToLaurentInv_eq_laurentConvDen α (n + 1)
    have hQne : Q ≠ 0 := by
      intro hz
      have h := (LaurentConvergent.denominator_step α hα n).1
      rw [← hQ, hz, polyToLaurentInv_zero] at h
      exact h rfl
    let G := gcd P Q
    let U := P / G
    let V := Q / G
    have hG : G ≠ 0 := gcd_ne_zero_of_right hQne
    have hV : V ≠ 0 := right_div_gcd_ne_zero hQne
    have hUV : IsCoprime U V := isCoprime_div_gcd_div_gcd hQne
    have hPfac : G * U = P := EuclideanDomain.mul_div_cancel' hG (gcd_dvd_left P Q)
    have hQfac : G * V = Q := EuclideanDomain.mul_div_cancel' hG (gcd_dvd_right P Q)
    have hGe : polyToLaurentInv G ≠ 0 := polyToLaurentInv_ne_zero G hG
    have hE : polyToLaurentInv V * α - polyToLaurentInv U ≠ 0 :=
      sub_ne_zero.mpr (hα U V hV)
    have hidentity : polyToLaurentInv G * (polyToLaurentInv V * α - polyToLaurentInv U) =
        polyToLaurentInv Q * α - polyToLaurentInv P := by
      rw [mul_sub, ← mul_assoc, ← polyToLaurentInv_mul, ← polyToLaurentInv_mul, hQfac, hPfac]
    have hmul := order_mul hGe hE
    rw [hidentity, order_polyToLaurentInv] at hmul
    have hbound := ayadi_approximation_bound ℓ hℓ A hA₁ hA₀ α hα horder hroot U V hUV hV
    have hQdegree : (Q.natDegree : ℤ) = G.natDegree + V.natDegree := by
      exact_mod_cast (hQfac ▸ Polynomial.natDegree_mul hG hV)
    have hres : (polyToLaurentInv Q * α - polyToLaurentInv P).order =
        -(laurentPartialQuotient α (n + 1)).order + Q.natDegree := by
      rw [hQ, hP, (LaurentConvergent.residual_order α hα (n + 1)).2,
        (LaurentConvergent.denominator_step α hα n).2.2.2,
        ← hQ, order_polyToLaurentInv]
      ring
    apply coeff_eq_zero_of_lt_order
    split_ifs at hbound <;> omega

end

end MetaMathlibExt
