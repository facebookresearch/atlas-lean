/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotients
import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLaurentMobiusOrderIdentities

/-!
# Lasjaunias's bound on the next partial quotient

We prove the bound by reducing the two linear forms by their gcd and descending on the
reduced denominator's degree to recognize approximations to a field-cardinality power.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Lemma 5 (quoting Lasjaunias, Lemma 1) (`integers-2026-A57-lem-5`).
-/

namespace MetaMathlibExt

@[expose] public noncomputable section

private theorem polynomial_coeff {K : Type*} [Field K] (P : Polynomial K) (m : ℤ) :
    (polyToLaurentInv P).coeff m = if m ≤ 0 then P.coeff (-m).toNat else 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [polyToLaurentInv, map_add, HahnSeries.coeff_add] at *
    rw [hP, hQ, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    simp only [polyToLaurentInv, Polynomial.aeval_monomial, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply, laurentInvVar, HahnSeries.single_pow, HahnSeries.single_mul_single,
      zero_add, mul_one, nsmul_eq_mul, mul_neg, mul_one, HahnSeries.coeff_single,
      Polynomial.coeff_monomial]
    by_cases h : m = -(n : ℤ)
    · subst m
      simp
    · by_cases hm : m ≤ 0
      · have hn : n ≠ (-m).toNat := by
          intro hn
          have ht := Int.toNat_of_nonneg (neg_nonneg.mpr hm)
          rw [← hn] at ht
          omega
        simp [h, hm, hn]
      · simp [h, hm]

private theorem polynomial_order {K : Type*} [Field K] (P : Polynomial K) (hP : P ≠ 0) :
    polyToLaurentInv P ≠ 0 ∧ (polyToLaurentInv P).order = -(P.natDegree : ℤ) := by
  have hc : (polyToLaurentInv P).coeff (-(P.natDegree : ℤ)) ≠ 0 := by
    simpa [polynomial_coeff, Polynomial.coeff_natDegree] using
      Polynomial.leadingCoeff_ne_zero.mpr hP
  have he := HahnSeries.ne_zero_of_coeff_ne_zero hc
  refine ⟨he, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_⟩
  by_contra! hlt
  have hm : (polyToLaurentInv P).order ≤ 0 := by omega
  have hn : P.natDegree < (-(polyToLaurentInv P).order).toNat := by
    have ht := Int.toNat_of_nonneg (neg_nonneg.mpr hm)
    omega
  have hz := Polynomial.coeff_eq_zero_of_natDegree_lt hn
  exact HahnSeries.coeff_order_eq_zero.not.mpr he (by simp [polynomial_coeff, hm, hz])

private theorem polynomial_part_exists {K : Type*} [Field K] (x : LaurentSeries K) :
    ∃ B : Polynomial K, polyToLaurentInv B = laurentPolyPart x := by
  classical
  let B := ∑ n ∈ Finset.range ((-x.order).toNat + 1), Polynomial.monomial n (x.coeff (-(n : ℤ)))
  refine ⟨B, ?_⟩
  ext m
  rw [polynomial_coeff, laurentPolyPart_coeff]
  by_cases hm : m ≤ 0
  · simp only [hm, ↓reduceIte]
    have ht := Int.toNat_of_nonneg (neg_nonneg.mpr hm)
    have hcoeff : B.coeff (-m).toNat =
        if (-m).toNat < (-x.order).toNat + 1 then x.coeff m else 0 := by
      simp [B, Polynomial.coeff_monomial, Finsupp.single_apply, ht]
    rw [hcoeff]
    split_ifs with h
    · rfl
    · have hlt : m < x.order := by
        have ho := Int.self_le_toNat (-x.order)
        omega
      exact (HahnSeries.coeff_eq_zero_of_lt_order hlt).symm
  · simp [hm]

private theorem remainder_order {K : Type*} [Field K] (x : LaurentSeries K) :
    0 < (x - laurentPolyPart x).orderTop := by
  suffices (1 : WithTop ℤ) ≤ (x - laurentPolyPart x).orderTop by
    exact lt_of_lt_of_le (by decide) this
  rw [HahnSeries.le_orderTop_iff_forall]
  intro m hm
  have hm0 : m ≤ 0 := Int.lt_add_one_iff.mp (WithTop.coe_lt_coe.mp hm)
  simp [HahnSeries.coeff_sub, laurentPolyPart_coeff, hm0]

private theorem close_power_pair {K : Type*} [Field K] [Fintype K]
    (S R : Polynomial K) (hS : S ≠ 0) (hcop : IsCoprime R S) (x : LaurentSeries K)
    (hclose : ((S.natDegree : ℤ) : WithTop ℤ) ≤
      (polyToLaurentInv S * x ^ Fintype.card K - polyToLaurentInv R).orderTop) :
    (∃ U : Polynomial K, R = U ^ Fintype.card K) ∧
      ∃ V : Polynomial K, S = V ^ Fintype.card K := by
  classical
  induction hd : S.natDegree using Nat.strong_induction_on generalizing S R x with
  | ind d ih =>
    let q := Fintype.card K
    let e : Polynomial K →ₐ[K] LaurentSeries K := Polynomial.aeval (laurentInvVar K)
    obtain ⟨B, hB⟩ := polynomial_part_exists x
    let y := x - e B
    let T := R - B ^ q * S
    let E := e S * y ^ q - e T
    have hq : 0 < q := Fintype.card_pos
    have hE : E = e S * x ^ q - e R := by
      change e S * (x - e B) ^ q - e (R - B ^ q * S) = _
      rw [show (x - e B) ^ q = x ^ q - (e B) ^ q from
        map_sub (FiniteField.frobeniusAlgHom K (LaurentSeries K)) x (e B),
        map_sub, map_mul, map_pow]
      ring
    change ((S.natDegree : ℤ) : WithTop ℤ) ≤ (e S * x ^ q - e R).orderTop at hclose
    rw [← hE] at hclose
    have hy : 0 < y.orderTop := by
      change 0 < (x - polyToLaurentInv B).orderTop
      rw [hB]
      exact remainder_order x
    have hyp : 0 < (y ^ q).orderTop := by
      by_cases hy0 : y = 0
      · simp [hy0, Nat.ne_of_gt hq]
      · have hpow0 := pow_ne_zero q hy0
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hpow0, HahnSeries.order_pow,
          nsmul_eq_mul, WithTop.coe_pos]
        exact mul_pos (by omega) ((HahnSeries.zero_lt_orderTop_iff hy0).mp hy)
    obtain ⟨heS, hoS⟩ := polynomial_order S hS
    change e S ≠ 0 at heS
    change (e S).order = -(S.natDegree : ℤ) at hoS
    have hprod : (↑(-(S.natDegree : ℤ)) : WithTop ℤ) < (e S * y ^ q).orderTop := by
      rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero heS, hoS]
      simpa using WithTop.add_lt_add_left (x := (↑(-(S.natDegree : ℤ)) : WithTop ℤ))
        WithTop.coe_ne_top hyp
    have hTident : e T = e S * y ^ q - E := by dsimp [E]; ring
    have hmin := HahnSeries.min_orderTop_le_orderTop_sub (x := e S * y ^ q) (y := E)
    rw [← hTident] at hmin
    have hTbound : (↑(-(S.natDegree : ℤ)) : WithTop ℤ) ≤ (e T).orderTop := by
      refine (le_min hprod.le ?_).trans hmin
      have hle : (↑(-(S.natDegree : ℤ)) : WithTop ℤ) ≤ ↑(S.natDegree : ℤ) := by
        exact_mod_cast (show -(S.natDegree : ℤ) ≤ S.natDegree by omega)
      exact hle.trans hclose
    have hcT : IsCoprime T S := by simpa [T] using hcop
    have hconstant (V : Polynomial K) (hV : V.natDegree = 0) : V = V ^ q := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hV, ← map_pow, FiniteField.pow_card]
    by_cases hd0 : S.natDegree = 0
    · have hT0 : T.natDegree = 0 := by
        by_cases ht0 : T = 0
        · simp [ht0]
        · obtain ⟨heT, hoT⟩ := polynomial_order T ht0
          change e T ≠ 0 at heT
          change (e T).order = -(T.natDegree : ℤ) at hoT
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero heT, hoT, hd0,
            WithTop.coe_le_coe] at hTbound
          omega
      refine ⟨⟨B * S + T, ?_⟩, ⟨S, hconstant S hd0⟩⟩
      rw [show (B * S + T) ^ q = (B * S) ^ q + T ^ q from
        map_add (FiniteField.frobeniusAlgHom K (Polynomial K)) (B * S) T,
        mul_pow, ← hconstant S hd0, ← hconstant T hT0]
      dsimp [T]
      ring
    · have hdpos : 0 < S.natDegree := Nat.pos_of_ne_zero hd0
      have ht0 : T ≠ 0 := by
        intro ht
        have hu : IsUnit S := hcop.symm.isUnit_of_dvd (by
          refine ⟨B ^ q, ?_⟩
          have hr : R = B ^ q * S := sub_eq_zero.mp ht
          rw [hr, mul_comm])
        exact hd0 (Polynomial.natDegree_eq_zero_of_isUnit hu)
      obtain ⟨heT, hoT⟩ := polynomial_order T ht0
      change e T ≠ 0 at heT
      change (e T).order = -(T.natDegree : ℤ) at hoT
      have htdeg : T.natDegree < S.natDegree := by
        have hstrict : (↑(-(S.natDegree : ℤ)) : WithTop ℤ) < (e T).orderTop := by
          refine (lt_min hprod ?_).trans_le hmin
          have hlt : (↑(-(S.natDegree : ℤ)) : WithTop ℤ) < ↑(S.natDegree : ℤ) := by
            exact_mod_cast (show -(S.natDegree : ℤ) < S.natDegree by omega)
          exact hlt.trans_le hclose
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero heT, hoT,
          WithTop.coe_lt_coe] at hstrict
        omega
      have hy0 : y ≠ 0 := by
        intro hz
        have heq : E = -e T := by simp [E, hz, Nat.ne_of_gt hq]
        rw [heq, HahnSeries.orderTop_neg,
          ← HahnSeries.order_eq_orderTop_of_ne_zero heT, hoT,
          WithTop.coe_le_coe] at hclose
        omega
      have hprodorder : (e S * y ^ q).orderTop = (e T).orderTop := by
        have htlt : (e T).orderTop < E.orderTop := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero heT, hoT]
          have hlt : (↑(-(T.natDegree : ℤ)) : WithTop ℤ) < ↑(S.natDegree : ℤ) := by
            exact_mod_cast (show -(T.natDegree : ℤ) < S.natDegree by omega)
          exact hlt.trans_le hclose
        have heq : e S * y ^ q = e T - (-E) := by dsimp [E]; ring
        rw [heq, HahnSeries.orderTop_sub (by simpa using htlt)]
      have hyorder : (y ^ q).order = (S.natDegree : ℤ) - T.natDegree := by
        rw [HahnSeries.orderTop_mul,
          ← HahnSeries.order_eq_orderTop_of_ne_zero heS,
          ← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero q hy0),
          ← HahnSeries.order_eq_orderTop_of_ne_zero heT, hoS, hoT,
          ← WithTop.coe_add, WithTop.coe_inj] at hprodorder
        omega
      have hinvorder : ((y⁻¹) ^ q).order = -(y ^ q).order := by
        have h := HahnSeries.order_mul (pow_ne_zero q hy0)
          (pow_ne_zero q (inv_ne_zero hy0))
        rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow, HahnSeries.order_one] at h
        omega
      have hnew : ((T.natDegree : ℤ) : WithTop ℤ) ≤
          (e T * (y⁻¹) ^ q - e S).orderTop := by
        have heq : e T * (y⁻¹) ^ q - e S = -E * (y⁻¹) ^ q := by
          dsimp [E]
          rw [neg_sub, sub_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ hy0, one_pow, mul_one]
        rw [heq, HahnSeries.orderTop_mul, HahnSeries.orderTop_neg,
          ← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero q (inv_ne_zero hy0)),
          hinvorder, hyorder]
        rw [add_comm E.orderTop]
        have h := add_le_add_right hclose
          ((-((S.natDegree : ℤ) - T.natDegree) : ℤ) : WithTop ℤ)
        have heq : -((S.natDegree : ℤ) - T.natDegree) + (S.natDegree : ℤ) =
            T.natDegree := by omega
        simpa only [← WithTop.coe_add, heq] using h
      obtain ⟨⟨V, hV⟩, ⟨U, hU⟩⟩ := ih T.natDegree (by omega) T S ht0 hcT.symm
        y⁻¹ hnew rfl
      refine ⟨⟨B * V + U, ?_⟩, ⟨V, hV⟩⟩
      rw [show (B * V + U) ^ q = (B * V) ^ q + U ^ q from
        map_add (FiniteField.frobeniusAlgHom K (Polynomial K)) (B * V) U,
        mul_pow, ← hV, ← hU]
      dsimp [T]
      ring

section LaurentContinuedFraction

variable {K : Type*} [Field K]

/-- **Lasjaunias's bound on the next partial quotient.** Let $\mathbb{F}_q$ be a finite field, let
$A, B, C, D \in \mathbb{F}_q[x]$ with $C \ne 0$, and let
$\alpha \in \mathbb{F}_q((x^{-1}))$ be irrational with $\alpha = (A\alpha^q + B)/(C\alpha^q + D)$.
The fixed-point equation and irrationality force $\Delta = AD - BC \ne 0$.
Write $|y| = |x|^{\deg y}$ for the absolute value on $\mathbb{F}_q((x^{-1}))$, where $\deg y$ is
the largest exponent of $x$ occurring in $y \ne 0$, and write $P_n/Q_n$ for the convergents and
$b_n$ for the partial quotients of $\alpha$. Let $n \ge 0$, let $P, Q \in \mathbb{F}_q[x]$ be
coprime with $Q \ne 0$ and $P/Q = P_n/Q_n$, and suppose $|\alpha - P/Q| < |\alpha - A/C|$. Put
$R_1 = DP - BQ$, $S_1 = -CP + AQ$ and $\delta_1 = \gcd(R_1, S_1)$. If $R_1/\delta_1$ or
$S_1/\delta_1$ is not a $q$-th power in $\mathbb{F}_q[x]$, then
$|b_{n+1}| < |\Delta|\,|\delta_1|^{-2}$.

The hypothesis $C \ne 0$, which makes $A/C$ meaningful, is implicit in the paper.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Lemma 5 (quoting Lasjaunias, Lemma 1) (`integers-2026-A57-lem-5`). -/
public theorem lasjaunias_partialQuotient_bound [Fintype K] [DecidableEq K]
    (A B C D : Polynomial K)
    (hC : C ≠ 0) (α : LaurentSeries K) (hα : LaurentIsIrrational α)
    (hfix : α = (polyToLaurentInv A * α ^ Fintype.card K + polyToLaurentInv B) /
      (polyToLaurentInv C * α ^ Fintype.card K + polyToLaurentInv D))
    (n : ℕ) (P Q : Polynomial K) (hPQ : IsCoprime P Q) (hQ : Q ≠ 0)
    (hconv : polyToLaurentInv P * laurentConvDen α (n + 1) =
      polyToLaurentInv Q * laurentConvNum α (n + 1))
    (hclose : (α - polyToLaurentInv A / polyToLaurentInv C).order <
      (α - polyToLaurentInv P / polyToLaurentInv Q).order)
    (hpow : (¬ ∃ T : Polynomial K,
        (D * P - B * Q) / gcd (D * P - B * Q) (-C * P + A * Q) = T ^ Fintype.card K) ∨
      ¬ ∃ T : Polynomial K,
        (-C * P + A * Q) / gcd (D * P - B * Q) (-C * P + A * Q) = T ^ Fintype.card K) :
    -(laurentPartialQuotient α (n + 1)).order <
      ((A * D - B * C).natDegree : ℤ) - 2 * (gcd (D * P - B * Q) (-C * P + A * Q)).natDegree
    := by
  let e : Polynomial K →ₐ[K] LaurentSeries K := Polynomial.aeval (laurentInvVar K)
  let R := D * P - B * Q
  let S := -C * P + A * Q
  let g := gcd R S
  let r := R / g
  let s := S / g
  have hSe : S ≠ 0 := by
    intro hz
    have heC := (polynomial_order C hC).1
    have heQ := (polynomial_order Q hQ).1
    have hmul : e A * e Q = e P * e C := by
      have h := congrArg e hz
      simp only [S, map_add, map_mul, map_neg, map_zero] at h
      linear_combination h
    have hfrac : polyToLaurentInv A / polyToLaurentInv C =
        polyToLaurentInv P / polyToLaurentInv Q := by
      apply (div_eq_div_iff heC heQ).mpr
      exact hmul
    rw [hfrac] at hclose
    exact lt_irrefl _ hclose
  have hg : g ≠ 0 := by
    intro hz
    have h := gcd_dvd_right R S
    change g ∣ S at h
    rw [hz, zero_dvd_iff] at h
    exact hSe h
  have hs : s ≠ 0 := right_div_gcd_ne_zero hSe
  have hcop : IsCoprime r s := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg
  have hgs : g * s = S := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right R S)
  have hgr : g * r = R := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left R S)
  have hraw : e g * (e s * α ^ Fintype.card K - e r) =
      e S * α ^ Fintype.card K - e R := by
    rw [mul_sub, ← mul_assoc, ← map_mul, hgs, ← map_mul, hgr]
  have hdeg : S.natDegree = g.natDegree + s.natDegree := by
    rw [← hgs, Polynomial.natDegree_mul hg hs]
  have hord := (laurentMobius_order_identities A B C D hC α hα hfix
    n P Q hPQ hQ hconv).1 hclose
  change (e S * α ^ Fintype.card K - e R).order =
    (S.natDegree : ℤ) - (A * D - B * C).natDegree -
      (laurentPartialQuotient α (n + 1)).order at hord
  by_contra! hfail
  have hred : ((s.natDegree : ℤ) : WithTop ℤ) ≤
      (e s * α ^ Fintype.card K - e r).orderTop := by
    by_cases hz : e s * α ^ Fintype.card K - e r = 0
    · simp [hz]
    · obtain ⟨heg, hog⟩ := polynomial_order g hg
      change e g ≠ 0 at heg
      change (e g).order = -(g.natDegree : ℤ) at hog
      have h := HahnSeries.order_mul heg hz
      rw [hraw, hord, hog] at h
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hz, WithTop.coe_le_coe]
      change (A * D - B * C).natDegree - 2 * (g.natDegree : ℤ) ≤
        -(laurentPartialQuotient α (n + 1)).order at hfail
      have hd : (S.natDegree : ℤ) = g.natDegree + (s.natDegree : ℤ) := by
        exact_mod_cast hdeg
      omega
  have hpowers := close_power_pair s r hs hcop α hred
  rcases hpow with hpow | hpow
  · exact hpow hpowers.1
  · exact hpow hpowers.2

end LaurentContinuedFraction

end

end MetaMathlibExt
