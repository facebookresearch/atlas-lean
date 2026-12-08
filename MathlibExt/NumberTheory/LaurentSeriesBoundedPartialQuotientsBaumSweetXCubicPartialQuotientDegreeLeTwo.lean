/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotients
import Mathlib.Algebra.CharP.Two
import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLaurentSubConvergentOrder
import MathlibExt.NumberTheory.LaurentSeriesCloseApproximations
import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLasjauniasPartialQuotientBound

/-!
# Baum–Sweet cubic partial quotient degrees

We derive irrationality from the cubic equation and apply Lasjaunias's bound. In the square
case, we descend on an approximating denominator's degree, using a stronger bound when
the denominator is divisible by the polynomial variable.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Corollary 2.
-/

namespace MetaMathlibExt

@[expose] public noncomputable section

private theorem root_orders (α : LaurentSeries (ZMod 2))
    (hroot : laurentInvVar (ZMod 2) * α ^ 3 + α + laurentInvVar (ZMod 2) = 0) :
    α ≠ 0 ∧ α.order = 0 ∧ α - 1 ≠ 0 ∧ (α - 1).order = 1 := by
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  let x := laurentInvVar (ZMod 2)
  have hx : x ≠ 0 := by simp [x, laurentInvVar]
  have hxo : x.order = -1 := by simp [x, laurentInvVar, HahnSeries.order_single]
  have ha : α ≠ 0 := by
    intro h
    exact hx (by simpa [h, x] using hroot)
  have he : x * α ^ 3 = -(α + x) := by
    change x * α ^ 3 + α + x = 0 at hroot
    linear_combination hroot
  have has : α + x ≠ 0 := by
    intro h
    have := mul_ne_zero hx (pow_ne_zero 3 ha)
    apply this
    simpa [h] using he
  have hoe : -1 + 3 * α.order = (α + x).order := by
    have h := congrArg HahnSeries.order he
    rw [HahnSeries.order_mul hx (pow_ne_zero 3 ha), hxo,
      HahnSeries.order_pow, nsmul_eq_mul, HahnSeries.order_neg] at h
    exact h
  have hao : α.order = 0 := by
    have hmin := HahnSeries.min_order_le_order_add has
    rw [hxo, ← hoe] at hmin
    have hlo : 0 ≤ α.order := by omega
    have hsum : (α + x).orderTop = x.orderTop :=
      HahnSeries.orderTop_add_eq_right (by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx,
          ← HahnSeries.order_eq_orderTop_of_ne_zero ha, hxo, WithTop.coe_lt_coe]
        omega)
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero has,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hx, WithTop.coe_inj, hxo, ← hoe] at hsum
    omega
  have hy : α - 1 ≠ 0 := by
    intro h
    have hα := sub_eq_zero.mp h
    rw [hα] at hroot
    have htwo := CharTwo.two_eq_zero (R := LaurentSeries (ZMod 2))
    have : (1 : LaurentSeries (ZMod 2)) = 0 := by
      linear_combination hroot - laurentInvVar (ZMod 2) * htwo
    exact one_ne_zero this
  have hf : x * (α - 1) * ((α - 1) ^ 2 + α) = α := by
    have htwo := CharTwo.two_eq_zero (R := LaurentSeries (ZMod 2))
    change x * α ^ 3 + α + x = 0 at hroot
    linear_combination hroot + (-x * α ^ 2 + x * α - x - α) * htwo
  have hfp : (((α - 1) ^ 2) + α).orderTop = α.orderTop :=
    HahnSeries.orderTop_add_eq_right (by
      have h := (HahnSeries.orderTop_self_sub_one_pos_iff α).mpr
        ⟨by simpa [hao] using (HahnSeries.order_eq_orderTop_of_ne_zero ha).symm,
          (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _
            (HahnSeries.leadingCoeff_ne_zero.mpr ha)⟩
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy] at h
      norm_cast at h
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero ha,
        ← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero 2 hy),
        HahnSeries.order_pow, nsmul_eq_mul, WithTop.coe_lt_coe, hao]
      omega)
  have hfn : (α - 1) ^ 2 + α ≠ 0 := by
    intro h
    rw [h, HahnSeries.orderTop_zero] at hfp
    exact ha (HahnSeries.orderTop_eq_top.mp hfp.symm)
  have hfo : ((α - 1) ^ 2 + α).order = 0 := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hfn,
      ← HahnSeries.order_eq_orderTop_of_ne_zero ha, WithTop.coe_inj, hao] at hfp
    exact hfp
  have hyorder := congrArg HahnSeries.order hf
  rw [HahnSeries.order_mul (mul_ne_zero hx hy) hfn,
    HahnSeries.order_mul hx hy, hxo, hfo, hao] at hyorder
  exact ⟨ha, hao, hy, by omega⟩

private theorem monic_two (P : Polynomial (ZMod 2)) (hP : P ≠ 0) : P.Monic := by
  exact (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _
    (Polynomial.leadingCoeff_ne_zero.mpr hP)

private theorem divisor_X (P : Polynomial (ZMod 2)) (hP : P ≠ 0)
    (h : P ∣ Polynomial.X) : P = 1 ∨ P = Polynomial.X := by
  rcases (Polynomial.irreducible_X.dvd_iff.mp h) with hu | ha
  · exact Or.inl ((monic_two P hP).eq_one_of_isUnit hu)
  · exact Or.inr (Polynomial.eq_of_monic_of_associated (monic_two P hP)
      Polynomial.monic_X ha.symm)

private theorem no_rational_root (P Q : Polynomial (ZMod 2))
    (hPQ : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : Polynomial.X * P ^ 3 + P * Q ^ 2 + Polynomial.X * Q ^ 3 = 0) : False := by
  have hq : Q ∣ Polynomial.X * P ^ 3 := by
    refine ⟨-(P * Q + Polynomial.X * Q ^ 2), ?_⟩
    linear_combination h
  have hp : P ∣ Polynomial.X * Q ^ 3 := by
    refine ⟨-(Polynomial.X * P ^ 2 + Q ^ 2), ?_⟩
    linear_combination h
  have hqx : Q ∣ Polynomial.X := hPQ.symm.pow_right.dvd_of_dvd_mul_right hq
  have hpx : P ∣ Polynomial.X := hPQ.pow_right.dvd_of_dvd_mul_right hp
  rcases divisor_X P hP hpx with rfl | rfl <;>
    rcases divisor_X Q hQ hqx with rfl | rfl
  · have hc := congrArg (fun f : Polynomial (ZMod 2) => f.coeff 0) h
    norm_num at hc
  · have hc := congrArg (fun f : Polynomial (ZMod 2) => f.coeff 4) h
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X] at hc
  · have hc := congrArg (fun f : Polynomial (ZMod 2) => f.coeff 4) h
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X] at hc
  · have hc := congrArg (fun f : Polynomial (ZMod 2) => f.coeff 3) h
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X] at hc

private theorem root_irrational (α : LaurentSeries (ZMod 2))
    (hroot : laurentInvVar (ZMod 2) * α ^ 3 + α + laurentInvVar (ZMod 2) = 0) :
    LaurentIsIrrational α := by
  intro P Q hQ he
  have ha := (root_orders α hroot).1
  have hP : P ≠ 0 := by
    intro h
    rw [h, polyToLaurentInv_zero] at he
    exact mul_ne_zero (polyToLaurentInv_ne_zero Q hQ) ha he
  have hp : Polynomial.X * P ^ 3 + P * Q ^ 2 + Polynomial.X * Q ^ 3 = 0 := by
    apply polyToLaurentInv_injective
    simp only [polyToLaurentInv, map_add, map_mul, map_pow, map_zero,
      Polynomial.aeval_X]
    change laurentInvVar (ZMod 2) * (polyToLaurentInv P) ^ 3 +
      polyToLaurentInv P * (polyToLaurentInv Q) ^ 2 +
      laurentInvVar (ZMod 2) * (polyToLaurentInv Q) ^ 3 = 0
    rw [← he]
    linear_combination (polyToLaurentInv Q) ^ 3 * hroot
  let g := gcd P Q
  have hg : g ≠ 0 := by
    intro h
    have hd := gcd_dvd_right P Q
    change g ∣ Q at hd
    rw [h, zero_dvd_iff] at hd
    exact hQ hd
  have hgp : g * (P / g) = P := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left P Q)
  have hgq : g * (Q / g) = Q := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right P Q)
  have hP' : P / g ≠ 0 := by
    intro h
    rw [h, mul_zero] at hgp
    exact hP hgp.symm
  have hQ' : Q / g ≠ 0 := by
    intro h
    rw [h, mul_zero] at hgq
    exact hQ hgq.symm
  apply no_rational_root (P / g) (Q / g)
    (isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg) hP' hQ'
  apply (mul_left_cancel₀ (pow_ne_zero 3 hg))
  calc
    g ^ 3 * (Polynomial.X * (P / g) ^ 3 + P / g * (Q / g) ^ 2 +
        Polynomial.X * (Q / g) ^ 3) =
        Polynomial.X * (g * (P / g)) ^ 3 +
          (g * (P / g)) * (g * (Q / g)) ^ 2 + Polynomial.X * (g * (Q / g)) ^ 3 := by ring
    _ = g ^ 3 * 0 := by rw [hgp, hgq, hp, mul_zero]

private theorem gcd_forms_dvd (P Q : Polynomial (ZMod 2)) (hPQ : IsCoprime P Q) :
    gcd (P + Polynomial.X * Q) (Polynomial.X * P) ∣ Polynomial.X ^ 2 := by
  let g := gcd (P + Polynomial.X * Q) (Polynomial.X * P)
  have hp : g ∣ Polynomial.X ^ 2 * P := by
    convert (gcd_dvd_right (P + Polynomial.X * Q) (Polynomial.X * P)).mul_left
      Polynomial.X using 1; ring
  have hq : g ∣ Polynomial.X ^ 2 * Q := by
    have h := dvd_sub
      ((gcd_dvd_left (P + Polynomial.X * Q) (Polynomial.X * P)).mul_left Polynomial.X)
      (gcd_dvd_right (P + Polynomial.X * Q) (Polynomial.X * P))
    convert h using 1; ring
  obtain ⟨a, b, hab⟩ := hPQ
  have h := dvd_add (hp.mul_left a) (hq.mul_left b)
  convert h using 1
  calc
    Polynomial.X ^ 2 = Polynomial.X ^ 2 * (a * P + b * Q) := by rw [hab, mul_one]
    _ = a * (Polynomial.X ^ 2 * P) + b * (Polynomial.X ^ 2 * Q) := by ring

private theorem square_gcd (P Q U V : Polynomial (ZMod 2))
    (hPQ : IsCoprime P Q) (hP : P ≠ 0)
    (hUV : IsCoprime U V)
    (hR : P + Polynomial.X * Q = gcd (P + Polynomial.X * Q) (Polynomial.X * P) * U ^ 2)
    (hS : Polynomial.X * P = gcd (P + Polynomial.X * Q) (Polynomial.X * P) * V ^ 2) :
    (gcd (P + Polynomial.X * Q) (Polynomial.X * P) = Polynomial.X ∧ Polynomial.X ∣ V) ∨
      gcd (P + Polynomial.X * Q) (Polynomial.X * P) = Polynomial.X ^ 2 := by
  let g := gcd (P + Polynomial.X * Q) (Polynomial.X * P)
  have hg : g ≠ 0 := by
    intro hz
    change Polynomial.X * P = g * V ^ 2 at hS
    rw [hz, zero_mul] at hS
    exact mul_ne_zero Polynomial.X_ne_zero hP hS
  obtain ⟨i, hi, ha⟩ := (dvd_prime_pow Polynomial.prime_X 2).mp (gcd_forms_dvd P Q hPQ)
  have hgi : g = Polynomial.X ^ i := Polynomial.eq_of_monic_of_associated
    (monic_two g hg) (Polynomial.monic_X.pow i) ha
  have hii : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hii with rfl | rfl | rfl
  · simp only [pow_zero] at hgi
    change P + Polynomial.X * Q = g * U ^ 2 at hR
    change Polynomial.X * P = g * V ^ 2 at hS
    rw [hgi, one_mul] at hR hS
    have hv : Polynomial.X ∣ V := Polynomial.prime_X.dvd_of_dvd_pow
      (by rw [← hS]; exact dvd_mul_right _ _)
    obtain ⟨W, hW⟩ := hv
    have hp : P = Polynomial.X * W ^ 2 := by
      apply mul_left_cancel₀ Polynomial.X_ne_zero
      rw [hS, hW]
      ring
    have hu : Polynomial.X ∣ U := Polynomial.prime_X.dvd_of_dvd_pow (by
      rw [← hR, hp]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _))
    exact False.elim (Polynomial.irreducible_X.not_isUnit
      (hUV.isUnit_of_dvd' hu ⟨W, hW⟩))
  · simp only [pow_one] at hgi
    change P + Polynomial.X * Q = g * U ^ 2 at hR
    change Polynomial.X * P = g * V ^ 2 at hS
    rw [hgi] at hR hS
    have hp : P = V ^ 2 := mul_left_cancel₀ Polynomial.X_ne_zero hS
    refine Or.inl ⟨hgi, Polynomial.prime_X.dvd_of_dvd_pow (n := 2) ?_⟩
    rw [← hp]
    have hd : Polynomial.X ∣ P + Polynomial.X * Q := by rw [hR]; exact dvd_mul_right _ _
    exact (dvd_add_left (dvd_mul_right Polynomial.X Q)).mp hd
  · exact Or.inr hgi

private theorem not_square_X_mul (P : Polynomial (ZMod 2))
    (hP : ¬ Polynomial.X ∣ P) : ¬ ∃ T : Polynomial (ZMod 2), Polynomial.X * P = T ^ 2 := by
  rintro ⟨T, hT⟩
  have ht : Polynomial.X ∣ T := Polynomial.prime_X.dvd_of_dvd_pow
    (by rw [← hT]; exact dvd_mul_right _ _)
  obtain ⟨W, hW⟩ := ht
  apply hP
  refine ⟨W ^ 2, ?_⟩
  apply mul_left_cancel₀ Polynomial.X_ne_zero
  rw [hT, hW]
  ring

private theorem gcd_forms_one (P Q : Polynomial (ZMod 2)) (hPQ : IsCoprime P Q)
    (hP : P ≠ 0) (hQ : Polynomial.X ∣ Q) :
    gcd (P + Polynomial.X * Q) (Polynomial.X * P) = 1 := by
  let g := gcd (P + Polynomial.X * Q) (Polynomial.X * P)
  have hg : g ≠ 0 := by
    intro hz
    have hd := gcd_dvd_right (P + Polynomial.X * Q) (Polynomial.X * P)
    change g ∣ Polynomial.X * P at hd
    rw [hz, zero_dvd_iff] at hd
    exact mul_ne_zero Polynomial.X_ne_zero hP hd
  have hpx : ¬ Polynomial.X ∣ P := by
    intro hp
    exact Polynomial.irreducible_X.not_isUnit (hPQ.isUnit_of_dvd' hp hQ)
  obtain ⟨i, hi, ha⟩ := (dvd_prime_pow Polynomial.prime_X 2).mp (gcd_forms_dvd P Q hPQ)
  have hgi : g = Polynomial.X ^ i := Polynomial.eq_of_monic_of_associated
    (monic_two g hg) (Polynomial.monic_X.pow i) ha
  have hi0 : i = 0 := by
    by_contra hn
    have hxg : Polynomial.X ∣ g := by
      rw [hgi]
      exact dvd_pow_self _ hn
    have hxR := hxg.trans (gcd_dvd_left (P + Polynomial.X * Q) (Polynomial.X * P))
    exact hpx ((dvd_add_left (dvd_mul_right Polynomial.X Q)).mp hxR)
  simpa [hi0] using hgi

private theorem approximation_degree (α : LaurentSeries (ZMod 2))
    (hα : LaurentIsIrrational α) (ha : α.order = 0)
    (P Q : Polynomial (ZMod 2)) (hQ : Q ≠ 0)
    (hclose : (polyToLaurentInv Q * α - polyToLaurentInv P).order > Q.natDegree) :
    P ≠ 0 ∧ P.natDegree = Q.natDegree := by
  have han : α ≠ 0 := by
    intro hz
    exact hα 0 1 one_ne_zero (by simp [hz, polyToLaurentInv])
  have hqn := polyToLaurentInv_ne_zero Q hQ
  have hen : polyToLaurentInv Q * α - polyToLaurentInv P ≠ 0 :=
    sub_ne_zero.mpr (hα P Q hQ)
  have he : polyToLaurentInv P = polyToLaurentInv Q * α -
      (polyToLaurentInv Q * α - polyToLaurentInv P) := by ring
  have hpord : (polyToLaurentInv P).orderTop = (polyToLaurentInv Q * α).orderTop := by
    rw [he]
    apply HahnSeries.orderTop_sub
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero hqn han),
      ← HahnSeries.order_eq_orderTop_of_ne_zero hen, HahnSeries.order_mul hqn han,
      order_polyToLaurentInv, ha, WithTop.coe_lt_coe]
    omega
  have hpn : polyToLaurentInv P ≠ 0 := by
    intro hz
    rw [hz, HahnSeries.orderTop_zero] at hpord
    exact mul_ne_zero hqn han (HahnSeries.orderTop_eq_top.mp hpord.symm)
  have hp : P ≠ 0 := by intro hz; exact hpn (by simp [hz, polyToLaurentInv_zero])
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hpn,
    ← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero hqn han),
    HahnSeries.order_mul hqn han, order_polyToLaurentInv, order_polyToLaurentInv,
    ha, WithTop.coe_inj] at hpord
  exact ⟨hp, by omega⟩

private theorem approximation_convergent (α : LaurentSeries (ZMod 2))
    (hα : LaurentIsIrrational α) (ha : α.order = 0)
    (P Q : Polynomial (ZMod 2)) (hPQ : IsCoprime P Q) (hQ : Q ≠ 0)
    (hclose : (polyToLaurentInv Q * α - polyToLaurentInv P).order > Q.natDegree) :
    ∃ n : ℕ,
      polyToLaurentInv P * laurentConvDen α (n + 1) =
        polyToLaurentInv Q * laurentConvNum α (n + 1) ∧
      (laurentPartialQuotient α (n + 1)).order =
        (Q.natDegree : ℤ) - (polyToLaurentInv Q * α - polyToLaurentInv P).order ∧
      0 < (α - polyToLaurentInv P / polyToLaurentInv Q).order := by
  let s := ((polyToLaurentInv Q * α - polyToLaurentInv P).order - Q.natDegree).toNat
  have hs : 1 ≤ s := by dsimp [s]; omega
  have he : (polyToLaurentInv Q * α - polyToLaurentInv P).order = s + Q.natDegree := by
    dsimp [s]
    omega
  obtain ⟨n, c, hc, hp, hq, hb⟩ :=
    (laurent_eq_convergent_of_order α hα P Q hPQ hQ).1 s hs he
  have hc1 : c = 1 := (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hc
  simp only [hc1, map_one, one_mul] at hp hq
  refine ⟨n, ?_, by omega, ?_⟩
  · rw [hp, hq]
    exact mul_comm _ _
  · rw [hp, hq]
    simpa [ha] using (laurent_sub_convergent_order α hα).1 (by omega) n

private theorem root_mobius (α : LaurentSeries (ZMod 2))
    (hroot : laurentInvVar (ZMod 2) * α ^ 3 + α + laurentInvVar (ZMod 2) = 0) :
    α = laurentInvVar (ZMod 2) / (laurentInvVar (ZMod 2) * α ^ 2 + 1) := by
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have htwo := CharTwo.two_eq_zero (R := LaurentSeries (ZMod 2))
  have hm : α * (laurentInvVar (ZMod 2) * α ^ 2 + 1) = laurentInvVar (ZMod 2) := by
    linear_combination hroot - laurentInvVar (ZMod 2) * htwo
  have hd : laurentInvVar (ZMod 2) * α ^ 2 + 1 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hm
    exact (by simp [laurentInvVar] : laurentInvVar (ZMod 2) ≠ 0) hm.symm
  exact (eq_div_iff hd).mpr hm

private theorem approximation_bound (α : LaurentSeries (ZMod 2))
    (hroot : laurentInvVar (ZMod 2) * α ^ 3 + α + laurentInvVar (ZMod 2) = 0) :
    ∀ d : ℕ, ∀ P Q : Polynomial (ZMod 2), Q.natDegree = d → IsCoprime P Q → Q ≠ 0 →
      d < (polyToLaurentInv Q * α - polyToLaurentInv P).order →
      (polyToLaurentInv Q * α - polyToLaurentInv P).order ≤ d + 2 ∧
        (Polynomial.X ∣ Q → (polyToLaurentInv Q * α - polyToLaurentInv P).order ≤ d + 1) := by
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have hα := root_irrational α hroot
  obtain ⟨han, hao, _, hfirst⟩ := root_orders α hroot
  let x := laurentInvVar (ZMod 2)
  let e : Polynomial (ZMod 2) →ₐ[ZMod 2] LaurentSeries (ZMod 2) := Polynomial.aeval x
  have hx : x ≠ 0 := by simp [x, laurentInvVar]
  have hxo : x.order = -1 := by simp [x, laurentInvVar, HahnSeries.order_single]
  have hfix := root_mobius α hroot
  have hfix' : α = (polyToLaurentInv (0 : Polynomial (ZMod 2)) * α ^ Fintype.card (ZMod 2) +
      polyToLaurentInv Polynomial.X) /
      (polyToLaurentInv Polynomial.X * α ^ Fintype.card (ZMod 2) + polyToLaurentInv 1) := by
    simpa [polyToLaurentInv_zero, polyToLaurentInv_one, polyToLaurentInv_X] using hfix
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P Q hd hPQ hQ hclose
    have hclose' : Q.natDegree < (polyToLaurentInv Q * α - polyToLaurentInv P).order := by omega
    obtain ⟨hP, hdeg⟩ := approximation_degree α hα hao P Q hQ hclose'
    obtain ⟨n, hconv, hb, hfrac⟩ := approximation_convergent α hα hao P Q hPQ hQ hclose'
    let R := P + Polynomial.X * Q
    let S := Polynomial.X * P
    let g := gcd R S
    have hSn : S ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hP
    have hg : g ≠ 0 := by
      intro hz
      have hs := gcd_dvd_right R S
      change g ∣ S at hs
      rw [hz, zero_dvd_iff] at hs
      exact hSn hs
    have hLas : (¬ ∃ U : Polynomial (ZMod 2), R / g = U ^ 2) ∨
        (¬ ∃ V : Polynomial (ZMod 2), S / g = V ^ 2) →
        (polyToLaurentInv Q * α - polyToLaurentInv P).order - d < 2 - 2 * (g.natDegree : ℤ) := by
      intro hpow
      have h := lasjaunias_partialQuotient_bound
        (0 : Polynomial (ZMod 2)) Polynomial.X Polynomial.X 1
        (by simp) Polynomial.X_ne_zero α hα hfix' n P Q hPQ hQ hconv
        (by simpa [polyToLaurentInv_zero, div_zero, zero_div, sub_zero, hao] using hfrac)
        (by simpa [R, S, g, CharTwo.sub_eq_add, CharTwo.neg_eq] using hpow)
      simpa [hb, hd, R, S, g, CharTwo.sub_eq_add, CharTwo.neg_eq, ← pow_two] using h
    have hXbound : Polynomial.X ∣ Q →
        (polyToLaurentInv Q * α - polyToLaurentInv P).order ≤ d + 1 := by
      intro hxq
      have hg1 : g = 1 := gcd_forms_one P Q hPQ hP hxq
      have hpx : ¬ Polynomial.X ∣ P := by
        intro hxp
        exact Polynomial.irreducible_X.not_isUnit (hPQ.isUnit_of_dvd' hxp hxq)
      have hns : ¬ ∃ V : Polynomial (ZMod 2), S / g = V ^ 2 := by
        simpa [S, hg1] using not_square_X_mul P hpx
      have h := hLas (Or.inr hns)
      simp only [hg1, Polynomial.natDegree_one, Nat.cast_zero, mul_zero, sub_zero] at h
      omega
    refine ⟨?_, hXbound⟩
    by_contra! hlarge
    have hRu : ∃ U : Polynomial (ZMod 2), R / g = U ^ 2 := by
      by_contra hz
      have h := hLas (Or.inl hz)
      omega
    have hSv : ∃ V : Polynomial (ZMod 2), S / g = V ^ 2 := by
      by_contra hz
      have h := hLas (Or.inr hz)
      omega
    obtain ⟨U, hU⟩ := hRu
    obtain ⟨V, hV⟩ := hSv
    have hgr : g * U ^ 2 = R := by
      rw [← hU]
      exact EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left R S)
    have hgs : g * V ^ 2 = S := by
      rw [← hV]
      exact EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right R S)
    have hVn : V ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at hgs
      exact hSn hgs.symm
    have hUV : IsCoprime U V := by
      apply (IsCoprime.pow_iff (by decide : 0 < 2) (by decide : 0 < 2)).mp
      rw [← hU, ← hV]
      exact isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg
    have hcases := square_gcd P Q U V hPQ hP hUV hgr.symm hgs.symm
    have hdegrees : 1 + P.natDegree = g.natDegree + 2 * V.natDegree := by
      have h := congrArg Polynomial.natDegree hgs
      rw [Polynomial.natDegree_mul hg (pow_ne_zero 2 hVn), Polynomial.natDegree_pow,
        Polynomial.natDegree_mul Polynomial.X_ne_zero hP, Polynomial.natDegree_X] at h
      omega
    let E := e Q * α - e P
    let E' := e V * α - e U
    have hEn : E ≠ 0 := sub_ne_zero.mpr (hα P Q hQ)
    have hE'n : E' ≠ 0 := sub_ne_zero.mpr (hα U V hVn)
    have hm : α * (x * α ^ 2 + 1) = x := by
      change x * α ^ 3 + α + x = 0 at hroot
      linear_combination hroot - x * (CharTwo.two_eq_zero (R := LaurentSeries (ZMod 2)))
    have hfn : x * α ^ 2 + 1 ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hm
      exact hx hm.symm
    have hfo : (x * α ^ 2 + 1).order = -1 := by
      have h := congrArg HahnSeries.order hm
      rw [HahnSeries.order_mul han hfn, hao, hxo] at h
      omega
    have hraw : e S * α ^ 2 - e R = -((x * α ^ 2 + 1) * E) := by
      have hex : e Polynomial.X = x := Polynomial.aeval_X x
      simp only [S, R, E, map_mul, map_add, hex]
      linear_combination e Q * hm - e P * (CharTwo.two_eq_zero (R := LaurentSeries (ZMod 2)))
    have hsq : E' ^ 2 = (e V * α) ^ 2 - (e U) ^ 2 := by
      simpa [E'] using map_sub (FiniteField.frobeniusAlgHom (ZMod 2)
        (LaurentSeries (ZMod 2))) (e V * α) (e U)
    have hnew : e g * E' ^ 2 = e S * α ^ 2 - e R := by
      rw [hsq, mul_pow, mul_sub, ← mul_assoc, ← map_pow, ← map_mul, hgs,
        ← map_pow, ← map_mul, hgr]
    have horder : -(g.natDegree : ℤ) + 2 * E'.order = E.order - 1 := by
      have h := congrArg HahnSeries.order hnew
      have hegn : e g ≠ 0 := polyToLaurentInv_ne_zero g hg
      rw [hraw, HahnSeries.order_mul hegn (pow_ne_zero 2 hE'n),
        HahnSeries.order_pow, HahnSeries.order_neg, HahnSeries.order_mul hfn hEn, hfo] at h
      change (polyToLaurentInv g).order + 2 • E'.order = -1 + E.order at h
      rw [order_polyToLaurentInv] at h
      simpa [nsmul_eq_mul, sub_eq_add_neg, add_comm] using h
    have hdpos : 0 < d := by
      by_contra hz
      have hd0 : d = 0 := by omega
      have hQ1 := Polynomial.eq_one_of_monic_natDegree_zero (monic_two Q hQ) (by omega)
      have hP1 := Polynomial.eq_one_of_monic_natDegree_zero (monic_two P hP) (by omega)
      rw [hQ1, hP1, polyToLaurentInv_one, one_mul, hfirst] at hlarge
      omega
    rcases hcases with ⟨hgX, hxV⟩ | hgX2
    · change g = Polynomial.X at hgX
      have hgd : g.natDegree = 1 := by rw [hgX]; exact Polynomial.natDegree_X
      have hsmall : V.natDegree < d := by omega
      have hnewclose : V.natDegree < (polyToLaurentInv V * α - polyToLaurentInv U).order := by
        change (V.natDegree : ℤ) < E'.order
        change (d : ℤ) + 2 < E.order at hlarge
        omega
      have hi := (ih V.natDegree hsmall U V rfl hUV hVn hnewclose).2 hxV
      change E'.order ≤ V.natDegree + 1 at hi
      change (d : ℤ) + 2 < E.order at hlarge
      omega
    · change g = Polynomial.X ^ 2 at hgX2
      have hgd : g.natDegree = 2 := by rw [hgX2]; exact Polynomial.natDegree_X_pow 2
      have hsmall : V.natDegree < d := by omega
      have hnewclose : V.natDegree < (polyToLaurentInv V * α - polyToLaurentInv U).order := by
        change (V.natDegree : ℤ) < E'.order
        change (d : ℤ) + 2 < E.order at hlarge
        omega
      have hi := (ih V.natDegree hsmall U V rfl hUV hVn hnewclose).1
      change E'.order ≤ V.natDegree + 2 at hi
      change (d : ℤ) + 2 < E.order at hlarge
      omega

/-- **Baum–Sweet cubic: partial quotients of degree at most 2.** If
$\alpha \in \mathbb{F}_2((x^{-1}))$ satisfies $x\alpha^3 + \alpha + x = 0$, then every partial
quotient $b_n$ of $\alpha$, $n \ge 0$, has degree at most $2$ in $x$.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Corollary 2 (`integers-2026-A57-cor-2`). -/
public theorem baumSweet_x_cubic_partialQuotient_degree_le_two
    (α : LaurentSeries (ZMod 2))
    (hroot : laurentInvVar (ZMod 2) * α ^ 3 + α + laurentInvVar (ZMod 2) = 0) :
    ∀ n : ℕ, ∀ m : ℤ, m < -2 → (laurentPartialQuotient α n).coeff m = 0 := by
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have hα := root_irrational α hroot
  have hao := (root_orders α hroot).2.1
  intro n m hm
  cases n with
  | zero =>
    rw [(laurentPartialQuotient_zero α).1, laurentPolyPart_coeff, ite_eq_left (by omega)]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  | succ n =>
    obtain ⟨P, hp⟩ := exists_polyToLaurentInv_eq_laurentConvNum α (n + 1)
    obtain ⟨Q, hq⟩ := exists_polyToLaurentInv_eq_laurentConvDen α (n + 1)
    obtain ⟨R, hr⟩ := exists_polyToLaurentInv_eq_laurentConvNum α n
    obtain ⟨S, hs⟩ := exists_polyToLaurentInv_eq_laurentConvDen α n
    have hstep := LaurentConvergent.denominator_step α hα n
    have hQ : Q ≠ 0 := by
      intro hz
      apply hstep.1
      rw [← hq, hz, polyToLaurentInv_zero]
    have hPQ : IsCoprime P Q := by
      refine ⟨S, -R, ?_⟩
      apply polyToLaurentInv_injective
      simp only [polyToLaurentInv, map_add, map_mul, map_neg, map_one]
      change polyToLaurentInv S * polyToLaurentInv P +
        -polyToLaurentInv R * polyToLaurentInv Q = 1
      rw [hp, hq, hr, hs]
      have hdet := (laurentConvergent_properties α hα).2.1 n
      simp only [CharTwo.neg_one_eq_one, one_pow] at hdet
      linear_combination hdet
    have hqo : (laurentConvDen α (n + 1)).order = -(Q.natDegree : ℤ) := by
      rw [← hq, order_polyToLaurentInv]
    have he : (laurentConvDen α (n + 1) * α - laurentConvNum α (n + 1)).order =
        -(laurentConvDen α (n + 2)).order := by
      simpa [Nat.add_assoc] using (LaurentConvergent.residual_order α hα (n + 1)).2
    rw [← hp, ← hq] at he
    have hclose : Q.natDegree < (polyToLaurentInv Q * α - polyToLaurentInv P).order := by
      have hlt := hstep.2.2.1
      rw [hqo] at hlt
      omega
    have hb := (approximation_bound α hroot Q.natDegree P Q rfl hPQ hQ hclose).1
    rw [hstep.2.2.2, hqo] at he
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

end

end MetaMathlibExt
