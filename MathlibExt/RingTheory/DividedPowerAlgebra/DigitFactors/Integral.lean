/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DividedPowerAlgebra.DigitFactors.Factors
import Mathlib.Tactic

/-!
# Divisibility before reduction
-/

@[expose] public noncomputable section
open MvPolynomial DividedPowerAlgebra Finsupp Finset
namespace DividedPowerDigits
variable (p : ℕ) [Fact p.Prime]

private lemma bounded_nonzero {e : ℕ →₀ ℕ} (h : ∀ i, e i < p) :
    mk p (monomial e (1 : F p)) ≠ 0 := by
  rw [mk, Ideal.Quotient.mkₐ_eq_mk, Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro hm
  have z := admissible_coeff p e h hm
  simp at z

lemma monomial_zero_iff (e : ℕ →₀ ℕ) :
    (∏ i ∈ e.support, gen p i ^ e i) = 0 ↔ ∃ i, p ≤ e i := by
  constructor
  · intro he; by_contra! h; apply bounded_nonzero p h
    apply (presentation p).injective
    rw [← prod_X_pow_eq_monomial, map_prod, map_prod, map_zero]
    simp only [map_pow]
    change (∏ i ∈ e.support, presentation p (x p i) ^ e i) = 0
    simpa only [presentation_x, gen] using he
  · rintro ⟨i,hi⟩; apply prod_eq_zero (i := i)
    · exact mem_support_iff.mpr (by have := (Fact.out : p.Prime).pos; omega)
    · exact (exact_height p i _).mpr hi

abbrev Integral := DividedPowerAlgebra ℤ ℤ
abbrev integralGen (i : ℕ) : Integral := dp ℤ (p ^ i) 1

def reduce : Integral →ₐ[ℤ] D p := DividedPowerAlgebra.map (F p) (Algebra.linearMap ℤ (F p))
lemma reduce_gen (i : ℕ) : reduce p (integralGen p i) = gen p i := by
  simp [reduce, integralGen, gen, c]

private lemma divisible_power (i : ℕ) : (p : Integral) ∣ integralGen p i ^ p := by
  let d := p ^ i
  let m : ℕ := Multiset.multinomial (p • {d})
  have h : gen p i ^ p = (m : D p) * c p (p*d) := pow_dp ..
  have z : (m : F p) = 0 := by
    have e : (m : F p) • c p (p*d) = 0 := by
      rw [Algebra.smul_def, map_natCast, ← h, gen_nil]
    simpa [read_c] using congrArg (read p (p*d)) e
  obtain ⟨v,hv⟩ := (ZMod.natCast_eq_zero_iff ..).mp z
  refine ⟨(v : Integral) * dp ℤ (p*d) (1 : ℤ), ?_⟩
  have e : integralGen p i ^ p = (m : Integral) * dp ℤ (p*d) 1 := pow_dp ..
  rw [e, hv, Nat.cast_mul, mul_assoc]

/-- **A product of integral prime-digit generators is divisible exactly at overflow.** In
the rank-one integral divided power algebra take finitely many generators with indices $p^i$ and
raise them to exponents $e_i$. The product is a multiple of $p$ in the integral algebra
if and only if at least one $e_i$ is at least $p$. In particular a product with only
ordinary base-$p$ digits survives reduction, even when several digits are nonzero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.5, criterion (∗), printed pp. 286–287. -/
theorem integral_divisibility (e : ℕ →₀ ℕ) :
    (p : Integral) ∣ (∏ i ∈ e.support, integralGen p i ^ e i) ↔ ∃ i, p ≤ e i := by
  constructor
  · rintro ⟨v,hv⟩; apply (monomial_zero_iff p e).mp
    have h0 : (p : D p) = 0 := (map_natCast (algebraMap (F p) (D p)) p).symm.trans
      ((congrArg (algebraMap (F p) (D p)) (ZMod.natCast_self p)).trans (map_zero _))
    simpa only [map_prod, map_pow, reduce_gen, map_mul, map_natCast, h0, zero_mul] using
      congrArg (reduce p) hv
  · rintro ⟨i,hi⟩
    have hm : i ∈ e.support := mem_support_iff.mpr (by have := (Fact.out : p.Prime).pos; omega)
    exact (divisible_power p i).trans ((pow_dvd_pow (integralGen p i) hi).trans
      (Finset.dvd_prod_of_mem (fun k => integralGen p k ^ e k) hm))

end DividedPowerDigits
