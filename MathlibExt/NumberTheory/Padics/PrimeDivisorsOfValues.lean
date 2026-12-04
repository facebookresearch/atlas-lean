/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Prime divisors and p-adic roots of integer polynomials

The proofs are adapted from the Formal-Math repository's formalization of Bo-Hae Im and Michael Larsen,
*Open conditions for infinite multiplicity eigenvalues on elliptic curves* (2005), arXiv:math/0503156v1.
-/

namespace Polynomial

/-- **Schur's theorem**, in prime-avoidance form. A nonconstant integer polynomial takes a value
divisible by some prime that does not divide a prescribed nonzero integer. -/
public theorem exists_prime_dvd_eval_avoiding (f : Polynomial ℤ) (hf : f.natDegree ≠ 0)
    (D : ℤ) (hD : D ≠ 0) :
    ∃ (p : ℕ) (x : ℤ), p.Prime ∧ ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ∣ f.eval x := by
  obtain ⟨a, ha⟩ := (eventually_eval_ne_zero_cofinite (p := f) (by
    intro h
    simp [h] at hf)).exists
  obtain ⟨h, hh⟩ := f.X_sub_C_dvd_sub_C_eval (a := a)
  let q : Polynomial ℤ := C a + C (D * f.eval a) * X
  let g : Polynomial ℤ := 1 + C D * X * h.comp q
  have hid : C (f.eval a) * g = f.comp q := by
    have he := congrArg (fun p : Polynomial ℤ => p.comp q) hh
    simp only [sub_comp, C_comp, mul_comp, X_comp, q, add_sub_cancel_left] at he
    rw [map_mul C] at he
    dsimp [g, q]
    rw [map_mul C]
    linear_combination -he
  have hq : q.natDegree = 1 := by
    change (C a + C (D * f.eval a) * X).natDegree = 1
    rw [add_comm, natDegree_add_C, natDegree_C_mul_X _ (mul_ne_zero hD ha)]
  have hg : g.natDegree ≠ 0 := by
    have he := congrArg natDegree hid
    rw [natDegree_C_mul ha, natDegree_comp, hq, mul_one] at he
    exact he ▸ hf
  let := g.tendstoCofinite_of_natDegree_ne_zero hg
  have hfinite := Filter.TendstoCofinite.finite_preimage g.eval
    ({-1, 0, 1} : Finset ℤ).finite_toSet
  obtain ⟨b, hb⟩ := hfinite.exists_notMem
  have hunit : (g.eval b).natAbs ≠ 1 := by
    intro h
    apply hb
    rcases Int.natAbs_eq_iff.mp h with h | h <;> simp [h]
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hunit
  have hpg' : (p : ℤ) ∣ g.eval b := Int.natCast_dvd.mpr hpg
  have heval : g.eval b = 1 + D * b * h.eval (a + D * f.eval a * b) := by simp [g, q]
  have hpD : ¬ (p : ℤ) ∣ D := by
    intro hpd
    have hp1 : (p : ℤ) ∣ 1 := by
      simpa [heval] using dvd_sub hpg'
        ((hpd.mul_right b).mul_right (h.eval (a + D * f.eval a * b)))
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
  refine ⟨p, a + D * f.eval a * b, hp, hpD, ?_⟩
  have he := congrArg (fun p : Polynomial ℤ => p.eval b) hid
  simp only [q, eval_mul, eval_C, eval_comp, eval_add, eval_X] at he
  rw [← he]
  exact hpg'.mul_left _

/-- A nonconstant integer polynomial that is separable over `ℚ` has a root in `ℤ_[p]`
for some prime `p` that does not divide a prescribed nonzero integer. -/
public theorem exists_padicInt_root_avoiding (f : Polynomial ℤ) (hf : f.natDegree ≠ 0)
    (hsep : (f.map (algebraMap ℤ ℚ)).Separable) (D : ℤ) (hD : D ≠ 0) :
    ∃ (p : ℕ) (hp : p.Prime), ¬ (p : ℤ) ∣ D ∧
      letI : Fact p.Prime := ⟨hp⟩
      ∃ x : ℤ_[p], f.aeval x = 0 := by
  let d := f.resultant f.derivative
  obtain ⟨A, B, _, _, hAB⟩ :=
    exists_mul_add_mul_eq_C_resultant f f.derivative le_rfl le_rfl (Or.inl hf)
  have hd : d ≠ 0 := by
    let i : ℤ →+* ℚ := algebraMap ℤ ℚ
    have hi : Function.Injective i := Int.cast_injective
    have hcoprime : IsCoprime (f.map i) (f.derivative.map i) := by
      simpa only [separable_def, derivative_map] using hsep
    have hrat := resultant_ne_zero _ _ hcoprime
    rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi, resultant_map_map] at hrat
    exact Int.cast_ne_zero.mp hrat
  obtain ⟨p, x, hp, hpAvoid, hpx⟩ :=
    f.exists_prime_dvd_eval_avoiding hf (d * D) (mul_ne_zero hd hD)
  have hpd : ¬ (p : ℤ) ∣ d := fun h => hpAvoid (h.mul_right D)
  have hpD : ¬ (p : ℤ) ∣ D := fun h => hpAvoid (h.mul_left d)
  have hderiv : ¬ (p : ℤ) ∣ f.derivative.eval x := by
    intro h
    have he := congrArg (fun P : Polynomial ℤ => P.eval x) hAB
    simp only [eval_add, eval_mul, eval_C] at he
    change f.eval x * A.eval x + f.derivative.eval x * B.eval x = d at he
    exact hpd (he ▸ dvd_add (hpx.mul_right _) (h.mul_right _))
  let : Fact p.Prime := ⟨hp⟩
  have hnorm : ‖f.aeval (algebraMap ℤ ℤ_[p] x)‖ <
      ‖f.derivative.aeval (algebraMap ℤ ℤ_[p] x)‖ ^ 2 := by
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, aeval_algebraMap_apply_eq_algebraMap_eval]
    change ‖((f.eval x : ℤ) : ℤ_[p])‖ < ‖((f.derivative.eval x : ℤ) : ℤ_[p])‖ ^ 2
    have hnormDeriv : ‖((f.derivative.eval x : ℤ) : ℤ_[p])‖ = 1 := by
      have h := (padicNorm.int_eq_one_iff (p := p) (f.derivative.eval x)).mpr hderiv
      simpa only [← Padic.eq_padicNorm, Rat.cast_intCast, Rat.cast_one, PadicInt.norm_def,
        PadicInt.coe_intCast] using congrArg (fun r : ℚ => (r : ℝ)) h
    rw [hnormDeriv, one_pow]
    exact PadicInt.norm_intCast_lt_one_iff.mpr hpx
  obtain ⟨z, hz, _⟩ := hensels_lemma hnorm
  exact ⟨p, hp, hpD, z, hz⟩

end Polynomial
