/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Irreducibility of the prime cyclotomic polynomial modulo the square of the prime

Reduction modulo the prime makes every nonconstant factor vanish at one. Two such factors
cannot occur: their values at one would have zero product modulo the squared prime, whereas
the original polynomial takes the nonzero value given by the prime itself.

## References

* K. Kedlaya, MIT 18.786, spring 2006, problem set 3, problem 5, p. 1,
  <https://kskedlaya.org/18.786/ps03.pdf>.
-/

namespace Polynomial

variable {p : ℕ} [Fact p.Prime]
private abbrev R (p : ℕ) := ZMod (p ^ 2)
private noncomputable def rho (p : ℕ) : R p →+* ZMod p :=
  ZMod.castHom (dvd_pow_self _ (by decide : 2 ≠ 0)) _
private lemma cast_zero (x : R p) : rho p x = 0 ↔ p ∣ x.val := by
  have : rho p x = (x.val : ZMod p) := by rw [← map_natCast (rho p)]; simp
  rw [this,ZMod.natCast_eq_zero_iff]
private lemma prod_zero {x y : R p} (hx : rho p x = 0) (hy : rho p y = 0) : x*y=0 := by
  rw [← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  exact dvd_trans (Dvd.intro 1 (by simp [sq]))
    (Nat.mul_dvd_mul ((cast_zero x).mp hx) ((cast_zero y).mp hy))
private lemma lift_unit {f : (R p)[X]} (h : IsUnit (f.map (rho p))) : IsUnit f := by
  obtain ⟨u,hunit,hu⟩ := isUnit_iff.mp h
  apply isUnit_of_coeff_isUnit_isNilpotent
  · have H := congrArg (fun g : (ZMod p)[X] ↦ g.coeff 0) hu
    simp only [coeff_map,coeff_C_zero] at H
    have h0 : rho p (f.coeff 0) ≠ 0 := by rw [← H]; exact hunit.ne_zero
    have hh := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0 < 2)).2
      (fun h ↦ h0 ((cast_zero _).mpr h))
    simpa using hh
  · intro i hi; have H := congrArg (fun g : (ZMod p)[X] ↦ g.coeff i) hu
    have h0 : rho p (f.coeff i) = 0 := by simpa [coeff_C,hi] using H.symm
    exact ⟨2,by rw [sq]; exact prod_zero h0 h0⟩

private lemma red_cyc : (cyclotomic p (ZMod p)) = (X-1)^(p-1) := by
  have H := cyclotomic_prime_mul_X_sub_one (ZMod p) p
  apply mul_right_cancel₀ (show (X-1 : (ZMod p)[X]) ≠ 0 by simpa using X_sub_C_ne_zero (1:ZMod p))
  rw [H,← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le, sub_pow_char,one_pow]
private lemma vanishes {f : (R p)[X]} (hf : f ∣ cyclotomic p (R p)) (hn : ¬IsUnit f) :
    rho p (f.eval 1) = 0 := by
  have hd : f.map (rho p) ∣ (X-1)^(p-1) := by
    rw [← red_cyc,← map_cyclotomic p (rho p)]; exact (mapRingHom (rho p)).map_dvd hf
  obtain ⟨n,-,ha⟩ := (dvd_prime_pow (by simpa using prime_X_sub_C (1:ZMod p)) _).mp hd
  cases n with
  | zero => exact False.elim (hn (lift_unit (associated_one_iff_isUnit.mp (by simpa using ha))))
  | succ n =>
    have hdiv : X-C (1:ZMod p) ∣ f.map (rho p) := by
      apply dvd_trans _ ha.symm.dvd; simp
    have H := dvd_iff_isRoot.mp hdiv
    rw [← eval_map_apply,map_one]; exact H

/-- **Irreducibility of the prime cyclotomic polynomial modulo the squared prime.**
For a prime $p$, the polynomial $1+X+\cdots+X^{p-1}$ is irreducible over the ring
$\mathbb Z/p^2\mathbb Z$: it is not a unit, and in every factorization one factor is a unit.

Source: posed as an exercise in K. Kedlaya, MIT 18.786, spring 2006, problem set 3, problem 5, p. 1,
<https://kskedlaya.org/18.786/ps03.pdf>. The proof over the nonreduced ring is derived here. -/
public theorem irreducible_cyclotomic_mod_prime_square (p : ℕ) [Fact p.Prime] :
    Irreducible (cyclotomic p (ZMod (p ^ 2))) := by
  have hp : p.Prime := Fact.out
  have he : (cyclotomic p (R p)).eval 1 = (p : R p) := by simp [cyclotomic_prime]
  constructor
  · intro hu; have H := hu.map (evalRingHom (1 : R p))
    exact ZMod.prime_natCast_not_isUnit_pow hp (by decide : 0 < 2) (by simpa [he] using H)
  · intro f g h; by_contra! H
    have z := prod_zero (vanishes ⟨g,h⟩ H.1) (vanishes ⟨f,h.trans (mul_comm ..)⟩ H.2)
    have e := congrArg (fun q : (R p)[X] ↦ q.eval 1) h
    rw [he,eval_mul,z] at e; have hh := (ZMod.natCast_eq_zero_iff ..).mp e
    exact (not_le_of_gt (by nlinarith [hp.one_lt] : p < p^2)) (Nat.le_of_dvd hp.pos hh)

end Polynomial
