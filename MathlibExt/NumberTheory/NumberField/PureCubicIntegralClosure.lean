/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-!
# Integers of a pure cubic field off the exceptional classes modulo nine

## References

* K. Conrad, *The ring of integers in a radical extension*, §3.
-/

namespace NumberField
open Polynomial Algebra

private lemma eisensteinRadical {m p : ℤ} (hp : Prime p) (hm : Squarefree m) (hd : p ∣ m) :
    (X ^ 3 - C m).IsEisensteinAt (Ideal.span {p}) := by
  apply (monic_X_pow_sub_C m (by decide : 3 ≠ 0)).isEisensteinAt_of_mem_of_notMem
    (mt Ideal.span_singleton_eq_top.mp hp.not_isUnit)
  · intro i hi
    rw [natDegree_X_pow_sub_C] at hi
    rw [Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C]
    split_ifs <;> simp_all
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [coeff_sub, coeff_X_pow, coeff_C_zero, OfNat.zero_ne_ofNat, ite_false, zero_sub,
      dvd_neg, pow_two]
    exact fun h => hp.not_isUnit (hm p h)

private lemma eisensteinShift {m : ℤ} (h₀ : ¬3 ∣ m) (h₁ : ¬m ≡ 1 [ZMOD 9])
    (h₂ : ¬m ≡ -1 [ZMOD 9]) :
    ((X ^ 3 - C m).comp (X + C m)).IsEisensteinAt (Ideal.span {(3 : ℤ)}) := by
  let F : ℤ[X] := X^3 + C (3*m) * X^2 + C (3*m^2) * X + C (m^3 - m)
  have he : (X ^ 3 - C m).comp (X + C m) = F := by simp [F, sub_comp, pow_comp]; ring
  have h3 : 3 ∣ m^3 - m := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    rw [Int.cast_sub, Int.cast_pow]
    exact (by decide : ∀ x : ZMod 3, x^3 - x = 0) _
  have h9 : ¬(9 : ℤ) ∣ m^3 - m := by
    intro h
    replace h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr h
    rw [Int.cast_sub, Int.cast_pow] at h
    have hh := (by decide : ∀ x : ZMod 9, x^3-x=0 → x=0 ∨ x=1 ∨ x= -1) _ h
    rcases hh with h | h | h
    · exact h₀ ((by decide : (3 : ℤ) ∣ 9).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd m 9).mp h))
    · exact h₁ ((ZMod.intCast_eq_intCast_iff m 1 9).mp (by simpa using h))
    · exact h₂ ((ZMod.intCast_eq_intCast_iff m (-1) 9).mp (by simpa using h))
  rw [he]
  have hm : F.Monic := by rw [← he]; exact (monic_X_pow_sub_C m (by decide)).comp_X_add_C m
  apply hm.isEisensteinAt_of_mem_of_notMem
    (mt Ideal.span_singleton_eq_top.mp (by decide : ¬IsUnit (3 : ℤ)))
  · intro i hi
    have hdeg : F.natDegree = 3 := by rw [← he, natDegree_comp, natDegree_X_add_C, mul_one,
      natDegree_X_pow_sub_C]
    rw [hdeg] at hi
    rw [Ideal.mem_span_singleton]
    interval_cases i <;> simp only [F, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C,
      coeff_mul_X_pow', coeff_mul_X] <;> norm_num
    exact h3
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simpa [F, coeff_zero_eq_eval_zero] using h9

private lemma adjoin_shift {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] (x : K) (m : ℤ) :
    adjoin R ({x - m} : Set K) = adjoin R {x} := by
  apply le_antisymm <;> apply adjoin_le <;> rw [Set.singleton_subset_iff]
  · exact (adjoin R {x}).sub_mem (self_mem_adjoin_singleton R x) (Subalgebra.intCast_mem _ _)
  · convert (adjoin R {x-m}).add_mem (self_mem_adjoin_singleton R (x-m))
      (Subalgebra.intCast_mem _ m) using 1; simp

private lemma cancelNat {K : Type*} [Field K] (S : Subalgebra ℤ K) (D : ℕ)
    (hD : D ≠ 0) (hs : ∀ p : ℕ, p.Prime → p ∣ D → ∀ z : K, IsIntegral ℤ z →
      (p : K) * z ∈ S → z ∈ S) (z : K) (hz : IsIntegral ℤ z) (h : (D : K) * z ∈ S) : z ∈ S := by
  have go (d : ℕ) : d ∣ D → ∀ x : K, IsIntegral ℤ x → (d : K)*x ∈ S → x ∈ S := by
    induction d using induction_on_primes with
    | zero => simp [hD]
    | one => simp
    | prime_mul p k hp ih =>
      intro hpk x hx hmul
      refine ih ((dvd_mul_left k p).trans hpk) x hx ?_
      apply hs p hp ((dvd_mul_right p k).trans hpk) ((k : K)*x) ((isIntegral_natCast _).mul hx)
      simpa only [Nat.cast_mul, mul_assoc] using hmul
  exact go D (dvd_refl _) z hz h

/-- **Integral power basis for a pure cubic field.** Let $m$ be a squarefree integer with
$m\not\equiv 1,-1\pmod9$, and let $K$ be a field with a power basis $1,\theta,\theta^2$
over $\mathbb Q$, where $\theta$ has minimal polynomial $X^3-m$. Then the algebraic integers
of $K$ form exactly $\mathbb Z[\theta]$.

Source: K. Conrad, [*The ring of integers in a radical extension*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/integersradical.pdf), Theorems 3.1–3.2, pp. 2–3, specialized to degree three (cf. Table 2, p. 5). -/
public theorem pureCubic_integralClosure {K : Type*} [Field K] [Algebra ℚ K]
    (B : PowerBasis ℚ K) {m : ℤ} (hm : Squarefree m) (h₁ : ¬ m ≡ 1 [ZMOD 9])
    (h₂ : ¬ m ≡ -1 [ZMOD 9]) (hmin : minpoly ℤ B.gen = X ^ 3 - C m) :
    integralClosure ℤ K = adjoin ℤ {B.gen} := by
  let := B.finite
  have hint : IsIntegral ℤ B.gen := of_not_not fun h =>
    (monic_X_pow_sub_C m (by decide : 3 ≠ 0)).ne_zero (hmin.symm.trans (minpoly.eq_zero h))
  have hq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  rw [hmin, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at hq
  have hdim : B.dim = 3 := by rw [← B.natDegree_minpoly, hq, natDegree_X_pow_sub_C]
  have hdisc : discr ℚ B.basis = -27 * (m : ℚ)^2 := by
    have hnorm : norm ℚ B.gen = (m : ℚ) := by
      rw [PowerBasis.norm_gen_eq_coeff_zero_minpoly, hdim, hq]; norm_num [coeff_X_pow]
    rw [discr_powerBasis_eq_norm, hq, derivative_sub, derivative_X_pow, derivative_C, sub_zero,
      map_mul, map_pow, aeval_X, aeval_C, map_mul, map_pow, hnorm, Algebra.norm_algebraMap,
      B.finrank, hdim]; norm_num
  refine le_antisymm (fun z hz => ?_) (adjoin_le_integralClosure hint)
  change IsIntegral ℤ z at hz
  let D := 27 * m.natAbs^2
  have hD : D ≠ 0 := by simp [D, hm.ne_zero]
  apply cancelNat _ D hD _ z hz
  · have h := discr_mul_isIntegral_mem_adjoin ℚ hint hz
    rw [hdisc, Algebra.smul_def] at h
    convert (adjoin ℤ {B.gen}).neg_mem h using 1
    have hsq : (m.natAbs : K) ^ 2 = (m : K) ^ 2 := by
      simpa only [Int.cast_ofNat, Int.cast_natCast, Nat.cast_pow, Int.cast_pow] using
        congrArg (fun a : ℤ => (a : K)) (Int.natAbs_pow_two m)
    simp only [D, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, hsq, map_mul, map_neg, map_ofNat,
      map_pow, map_intCast, neg_mul, neg_neg]
  · intro p hp hpD x hx hpx
    have hpi := Nat.prime_iff_prime_int.mp hp
    have hp3m : p = 3 ∨ (p : ℤ) ∣ m := by
      rcases hp.dvd_mul.mp hpD with h | h
      · left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow (n := 3) h)
      · right; exact Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow h)
    by_cases hd : (p : ℤ) ∣ m
    · apply mem_adjoin_of_smul_prime_smul_of_minpoly_isEisensteinAt (B := B) hpi hint hx
      · simpa only [zsmul_eq_mul, Int.cast_natCast] using hpx
      · rw [hmin]; exact eisensteinRadical hpi hm hd
    obtain rfl := hp3m.resolve_right hd
    let y := B.gen - (m : K)
    have hy : IsIntegral ℤ y := hint.sub (isIntegral_intCast _)
    have hyq : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
    have htop : adjoin ℚ {y} = ⊤ := by rw [adjoin_shift, B.adjoin_gen_eq_top]
    let B' := PowerBasis.ofAdjoinEqTop' hyq htop
    have hygen : B'.gen = y := PowerBasis.ofAdjoinEqTop'_gen ..
    have hmin' : minpoly ℤ y = (X ^ 3 - C m).comp (X + C m) := by
      apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hy, map_comp]
      rw [show y = B.gen - algebraMap ℚ K (m : ℚ) by simp [y], minpoly.sub_algebraMap, hq]
      simp
    have hadj : adjoin ℤ {B'.gen} = adjoin ℤ {B.gen} := by rw [hygen]; exact adjoin_shift B.gen m
    rw [← hadj] at hpx ⊢
    apply mem_adjoin_of_smul_prime_smul_of_minpoly_isEisensteinAt (B := B') hpi (hygen ▸ hy) hx
    · simpa only [zsmul_eq_mul, Int.cast_natCast] using hpx
    · rw [hygen, hmin']; exact eisensteinShift hd h₁ h₂

end NumberField
