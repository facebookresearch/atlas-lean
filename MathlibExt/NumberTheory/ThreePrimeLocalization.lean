/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# Compute the spectrum and localization of a three-prime modulus

## References

* P. Garrett, [*Number theory exercises 05*](https://www-users.cse.umn.edu/~garrett/m/number_theory/exercises/noth-ex-11-07-2011.pdf), exercise 05.2, p. 1.
-/

namespace ZMod

private abbrev gen (n k : ℕ) := Ideal.span ({(k : ZMod n)} : Set (ZMod n))

private lemma red_ker {k n : ℕ} (hk : k ∣ n) :
    RingHom.ker (castHom hk (ZMod k)) = gen n k := by
  ext x; obtain ⟨z,rfl⟩ := intCast_surjective x
  rw [Ideal.mem_span_singleton, RingHom.mem_ker, map_intCast]
  constructor
  · intro H; obtain ⟨t,ht⟩ := (intCast_zmod_eq_zero_iff_dvd ..).mp H
    exact ⟨(t : ZMod n),by exact_mod_cast congrArg (fun y : ℤ ↦ (y : ZMod n)) ht⟩
  · rintro ⟨t,ht⟩; have e := congrArg (castHom hk (ZMod k)) ht
    simpa only [map_intCast,map_mul,map_natCast,natCast_self,mul_zero,zero_mul] using e

private lemma max_gen {k n : ℕ} [Fact k.Prime] (hk : k ∣ n) : (gen n k).IsMaximal :=
  red_ker hk ▸ RingHom.ker_isMaximal_of_surjective _ (castHom_surjective hk)

private lemma diff_gen {k l n : ℕ} [hk : Fact k.Prime] [hl : Fact l.Prime]
    (hl' : l ∣ n) (h : k ≠ l) : gen n k ≠ gen n l := by
  intro e; have hmem : (k : ZMod n) ∈ gen n k := Ideal.subset_span (by simp)
  rw [e,← red_ker hl',RingHom.mem_ker,map_natCast,natCast_eq_zero_iff] at hmem
  exact h ((Nat.prime_dvd_prime_iff_eq hl.out hk.out).mp hmem).symm

/-- **Prime ideals and localization of a three-prime residue ring.** For distinct primes
$p,q,r$, the only prime ideals of $\mathbb Z/(pqr)$ are $(p),(q),(r)$. The localization
at $(p)$ is $\mathbb F_p$, with the original ring acting by the natural reduction.

Source: posed as an exercise in P. Garrett, [*Number theory exercises 05*](https://www-users.cse.umn.edu/~garrett/m/number_theory/exercises/noth-ex-11-07-2011.pdf), exercise 05.2, p. 1. -/
public theorem three_prime_spectrum_localization {p q r : ℕ}
    [hp : Fact p.Prime] [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    let R := ZMod (p*q*r)
    let P := Ideal.span ({(p : R)} : Set R)
    let Q := Ideal.span ({(q : R)} : Set R)
    let T := Ideal.span ({(r : R)} : Set R)
    (∀ I : Ideal R, I.IsPrime ↔ I = P ∨ I = Q ∨ I = T) ∧ P ≠ Q ∧ P ≠ T ∧ Q ≠ T ∧
      ∃ hP : P.IsPrime, letI := hP; Nonempty (Localization.AtPrime P ≃+* ZMod p) := by
  let n := p*q*r
  have dp : p ∣ n := ⟨q*r, by simp [n,Nat.mul_assoc]⟩
  have dq : q ∣ n := ⟨p*r, by dsimp [n]; ac_rfl⟩
  have dr : r ∣ n := dvd_mul_left ..
  have mP := max_gen dp; have mQ := max_gen dq; have mT := max_gen dr
  refine ⟨?_,diff_gen dq hpq,diff_gen dr hpr,diff_gen dr hqr,mP.isPrime,?_⟩
  · intro I; constructor
    · intro hi
      have e : (p : ZMod n) * q * r ∈ I := by
        rw [← Nat.cast_mul,← Nat.cast_mul]; exact (natCast_self n) ▸ I.zero_mem
      rcases hi.mem_or_mem e with h | h
      · rcases hi.mem_or_mem h with h | h
        · exact .inl (mP.eq_of_le hi.ne_top ((Ideal.span_singleton_le_iff_mem I).mpr h)).symm
        · exact .inr (.inl (mQ.eq_of_le hi.ne_top ((Ideal.span_singleton_le_iff_mem I).mpr h)).symm)
      · exact .inr (.inr (mT.eq_of_le hi.ne_top ((Ideal.span_singleton_le_iff_mem I).mpr h)).symm)
    · rintro (rfl | rfl | rfl)
      · exact mP.isPrime
      · exact mQ.isPrime
      · exact mT.isPrime
  · let P := gen n p
    let f := castHom dp (ZMod p)
    let : Algebra (ZMod n) (ZMod p) := f.toAlgebra
    let : P.IsPrime := mP.isPrime
    have hk : RingHom.ker f = P := red_ker dp
    have hloc : IsLocalization P.primeCompl (ZMod p) := by
      apply (isLocalization_iff ..).mpr
      refine ⟨fun y ↦ isUnit_iff_ne_zero.mpr (fun H ↦ y.2 (hk.le H)),?_,?_⟩
      · intro z; obtain ⟨x,hx⟩ := castHom_surjective dp z
        exact ⟨⟨x,1⟩, by change z * f 1 = f x; rw [map_one,mul_one]; exact hx.symm⟩
      · intro x y he
        have hprod : ¬ p ∣ q*r := fun h ↦ (hp.out.dvd_mul.mp h).elim
          (fun d ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp d))
          (fun d ↦ hpr ((Nat.prime_dvd_prime_iff_eq hp.out hr.out).mp d))
        have hnot : ((q*r : ℕ) : ZMod n) ∉ P := by
          rw [← hk,RingHom.mem_ker,map_natCast,natCast_eq_zero_iff]; exact hprod
        refine ⟨⟨((q*r : ℕ) : ZMod n),hnot⟩,?_⟩
        have hd : x-y ∈ P := hk ▸ (show f (x-y)=0 by rw [map_sub,sub_eq_zero]; exact he)
        obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hd
        apply sub_eq_zero.mp; rw [← mul_sub,ht]; change (↑(q*r) : ZMod n)*((p : ZMod n)*t) = 0
        rw [← mul_assoc,← Nat.cast_mul,show q*r*p=n by dsimp [n]; ac_rfl,natCast_self,zero_mul]
    exact ⟨(Localization.algEquiv P.primeCompl (ZMod p)).toRingEquiv⟩

end ZMod
