/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reduction of the twentieth cyclotomic polynomial at every prime

## References

* P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf),
  September 2026, §3, Exercise 18, p. 39.
-/

namespace MetaMathlibExt
open Polynomial

private lemma residue_order {p : ℕ} (hc : Nat.Coprime p 20) :
    orderOf (ZMod.unitOfCoprime p hc) = if p%20=1 then 1 else
      if p%20=9 ∨ p%20=11 ∨ p%20=19 then 2 else 4 := by
  let u := ZMod.unitOfCoprime p hc
  have hval : (u.val).val = p%20 := ZMod.val_natCast 20 p
  have H : ∀ t : ZMod 20, t.val.Coprime 20 → t^4=1 := by decide
  have H₂ : ∀ t : ZMod 20, t^2=1 ↔ t.val=1 ∨ t.val=9 ∨ t.val=11 ∨ t.val=19 := by decide
  have H₁ : ∀ t : ZMod 20, t=1 ↔ t.val=1 := by decide
  have hu : u^4=1 := Units.ext (H u.val (by rw [hval]; simpa using hc))
  have ho : orderOf u ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hu
  change orderOf u = _; split_ifs with h1 h2
  · exact orderOf_eq_one_iff.mpr (Units.ext ((H₁ _).2 (hval.trans h1)))
  · apply orderOf_eq_prime
    · apply Units.ext; apply (H₂ _).2; rw [hval]; tauto
    · intro hh; apply h1; rw [← hval]; exact (H₁ _).1 (congrArg Units.val hh)
  · have hh : ¬ u^2=1 := by
      intro hh; have := (H₂ _).1 (congrArg Units.val hh); rw [hval] at this; tauto
    have hn : ¬orderOf u ∣ 2 := fun h ↦ hh (orderOf_dvd_iff_pow_eq_one.mp h)
    obtain ⟨k,hk,hEq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf u ∣ 2^2 from ho)
    interval_cases k <;> simp_all

private lemma ram_two : cyclotomic 20 (ZMod 2) = cyclotomic 5 (ZMod 2)^2 := by
  exact cyclotomic_mul_prime_pow_eq _ (p := 2) (m := 5) (by decide) (k := 2) (by decide)
private lemma ram_five : cyclotomic 20 (ZMod 5) = cyclotomic 4 (ZMod 5)^4 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact cyclotomic_mul_prime_pow_eq _ (p := 5) (m := 4) (by decide) (k := 1) (by decide)

/-- **Factor degrees of the twentieth cyclotomic polynomial at unramified primes.**
Let $p$ be a rational prime other than two or five. The irreducible factors of the twentieth
cyclotomic polynomial $\Phi_{20}$ over $\mathbb F_p$ have common degree $d$, and there are
$8/d$ distinct monic irreducible factors. Here $d=1$ for $p\equiv1\pmod{20}$, $d=2$ for residues
$9,11,19$, and $d=4$ for the remaining invertible residues modulo twenty.

Source: posed as an exercise in P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf),
§3, Exercise 18, p. 39. The residue table is derived here using the multiplicative order. -/
public theorem twentieth_cyclotomic_factor_degrees (p : ℕ) [hp : Fact p.Prime]
    (h₂ : p ≠ 2) (h₅ : p ≠ 5) :
    let d := if p%20=1 then 1 else if p%20=9 ∨ p%20=11 ∨ p%20=19 then 2 else 4
    (∀ f : (ZMod p)[X], f ∣ cyclotomic 20 (ZMod p) → Irreducible f → f.natDegree=d) ∧
      (UniqueFactorizationMonoid.normalizedFactors (cyclotomic 20 (ZMod p))).toFinset.card =
        8/d := by
  have hc : Nat.Coprime p 20 := by
    apply hp.out.coprime_iff_not_dvd.mpr; intro h
    rw [show 20=2*2*5 by decide] at h
    have np2 : ¬p ∣ 2 := fun h ↦ h₂ ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
    have np5 : ¬p ∣ 5 := fun h ↦ h₅ ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp h)
    rcases hp.out.dvd_mul.mp h with h|h
    · exact (hp.out.dvd_mul.mp h).elim np2 np2
    · exact np5 h
  dsimp only; rw [← residue_order hc]
  have hcard : Fintype.card (ZMod p) = p^1 := by simp
  constructor
  · intro f hf hI
    simpa only [pow_one] using natDegree_of_dvd_cyclotomic_of_irreducible hcard hc hf hI
  · simpa only [pow_one,show Nat.totient 20=8 by decide] using
      normalizedFactors_cyclotomic_card hcard hc

/-- **The twentieth cyclotomic polynomial is reducible modulo every prime.**
The polynomial $\Phi_{20}$ is irreducible over $\mathbb Q$, but its reduction in $\mathbb F_p[X]$
is reducible for every rational prime $p$. At $p=2$ it is the square of the irreducible
quartic $\Phi_5$; at $p=5$ it is
$(X-2)^4(X+2)^4$.

Source: posed as an exercise in P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf),
§3, Exercise 18, p. 39. The explicit repeated factors are derived here. -/
public theorem cyclotomic_twenty_reducible_mod_every_prime :
    Irreducible (cyclotomic 20 ℚ) ∧ (∀ p : ℕ, p.Prime → ¬Irreducible (cyclotomic 20 (ZMod p))) ∧
      cyclotomic 20 (ZMod 2) = cyclotomic 5 (ZMod 2)^2 ∧
      Irreducible (cyclotomic 5 (ZMod 2)) ∧ cyclotomic 20 (ZMod 5) = (X-2)^4*(X+2)^4 := by
  refine ⟨cyclotomic.irreducible_rat (by decide),?_,ram_two,?_,?_⟩
  · intro p hp; let : Fact p.Prime := ⟨hp⟩
    by_cases h₂ : p=2
    · subst p; rw [ram_two,sq]; intro h
      have H := (h.isUnit_or_isUnit rfl).elim id id
      exact not_isUnit_of_natDegree_pos _ (by rw [natDegree_cyclotomic]; decide) H
    by_cases h₅ : p=5
    · subst p; rw [ram_five,show (4:ℕ)=2+2 by decide,pow_add]; intro h
      have H := (h.isUnit_or_isUnit rfl).elim id id
      exact not_isUnit_of_natDegree_pos _ (by rw [natDegree_pow,natDegree_cyclotomic]; decide) H
    · intro H; have h := (twentieth_cyclotomic_factor_degrees p h₂ h₅).1 _ (dvd_refl _) H
      rw [natDegree_cyclotomic,show Nat.totient 20=8 by decide] at h; split_ifs at h <;> omega
  · apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (p := 2) (n := 5) (by decide) dvd_rfl
    let u := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)
    rw [natDegree_cyclotomic]; change 4 = orderOf u
    have hd : orderOf u ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (by decide +kernel)
    have hn : ¬ orderOf u ∣ 2 := fun h ↦
      (by decide +kernel : u^2 ≠ 1) (orderOf_dvd_iff_pow_eq_one.mp h)
    obtain ⟨k,hk,hEq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf u ∣ 2^2 from hd)
    interval_cases k <;> simp_all
  · rw [ram_five,show (4:ℕ)=2^(1+1) by decide,cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    rw [← mul_pow]; congr 1
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one]
    have h : (4:(ZMod 5)[X]) = -1 := by
      have he : (4:ZMod 5) = -1 := by decide
      simpa only [map_ofNat,map_neg,map_one] using congrArg Polynomial.C he
    linear_combination h

end MetaMathlibExt
