/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Finset
private abbrev poly {A : Type*} [CommRing A] (x : A) := x^2+x+1
private abbrev roots (m : ℕ) := {x : ZMod m // poly x=0}
private def cnt (m : ℕ) := Nat.card (roots m)
private def changeRings {m n : ℕ} (d : m ∣ n) (x : roots n) : roots m :=
  ⟨ZMod.castHom d (ZMod m) x.val,by
    simpa only [poly,map_add,map_pow,map_one,map_zero] using congrArg (ZMod.castHom d (ZMod m)) x.2⟩
private lemma absent {n m : ℕ} (d : m ∣ n) (none : ∀ x : ZMod m, poly x≠0) : cnt n=0 := by
  apply Nat.card_eq_zero.mpr; left; constructor; intro x; exact none _ (changeRings d x).2
private lemma splitRoot {A : Type*} [CommRing A] [IsLocalRing A]
    (unit : IsUnit (3 : A)) (x : A) : poly x=0 ↔ x^3=1 ∧ x≠1 := by
  have product : (x-1)*poly x=x^3-1 := by dsimp [poly]; ring
  constructor
  · intro h; refine ⟨sub_eq_zero.mp (by rw [← product,h,mul_zero]),?_⟩
    rintro rfl; apply unit.ne_zero; linear_combination h
  · rintro ⟨e,ne⟩; rw [e,sub_self] at product
    have alt := IsLocalRing.isUnit_or_isUnit_of_isUnit_add (show IsUnit (poly x+(x-1)*(-(x+2))) by
      convert unit using 1; dsimp [poly]; ring)
    rcases alt with h|h
    · exact False.elim (ne (sub_eq_zero.mp (h.mul_right_cancel (by simpa using product))))
    · apply (isUnit_of_mul_isUnit_left h).mul_left_cancel
      simpa using product
private lemma regular (p k : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    cnt (p^(k+1)) = if p%3=1 then 2 else 0 := by
  classical
  let thirdLocalPrime : Fact p.Prime := ⟨hp⟩
  let R := ZMod (p^(k+1)); let thirdLocalCyclic : IsCyclic Rˣ :=
    ZMod.isCyclic_units_of_prime_pow p hp h2 _
  have three : IsUnit (3:R) := (ZMod.isUnit_iff_coprime 3 _).mpr
    ((Nat.prime_three.coprime_iff_not_dvd.mpr fun d ↦ h3
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d).symm).pow_right _)
  let K := (powMonoidHom 3 : Rˣ →* Rˣ).ker
  let one : K := 1
  let f (v : {z : K // z≠one}) : roots (p^(k+1)) :=
    ⟨(v.val.val:R),(splitRoot three _).mpr ⟨by
      have eq : v.val.val^3=1 := v.val.property; exact congrArg Units.val eq,
      fun e ↦ v.2 (Subtype.ext (Units.ext e))⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq; exact Subtype.ext (Subtype.ext (Units.ext (congrArg Subtype.val eq)))
    · rintro ⟨x,h⟩; obtain ⟨eq,ne⟩ := (splitRoot three x).mp h
      let u : Rˣ := Units.mkOfMulEqOne x (x^2) (by linear_combination eq)
      have ok : u∈K := Units.ext (show x^3=1 from eq)
      exact ⟨⟨⟨u,ok⟩,fun e ↦ ne (congrArg (fun v : K ↦ (v.val:R)) e)⟩,rfl⟩
  have Kcard : Nat.card K=(p^k*(p-1)).gcd 3 := by
    rw [IsCyclic.card_powMonoidHom_ker,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ hp]
  have d3 : 3∣p^k*(p-1) ↔ p%3=1 := by
    have pn : ¬3∣p^k := fun e ↦ h3
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow e)).symm
    rw [Nat.prime_three.dvd_mul,or_iff_right pn,Nat.dvd_iff_mod_eq_zero]; have := hp.two_le; omega
  rw [cnt,← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]
  have singleton : Fintype.card {x : K // x=one}=1 := by simp
  rw [singleton,← Nat.card_eq_fintype_card,Kcard]; by_cases d : p%3=1
  · rw [ite_eq_left d,Nat.gcd_eq_right ((d3.mpr d))]
  · rw [ite_eq_right d,(Nat.prime_three.coprime_iff_not_dvd.mpr (d3.not.mpr d)).symm.gcd_eq_one]
private lemma localCount (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    cnt (p^k) = if p=3 then (if k=1 then 1 else 0) else if p%3=1 then 2 else 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; by_cases h2 : p=2
  · subst p; exact absent (dvd_pow_self _ (by omega)) (by decide +kernel : ∀ x : ZMod 2, poly x≠0)
  by_cases h3 : p=3
  · subst p; cases k with
    | zero => change cnt 3=1; rw [cnt,Nat.card_eq_fintype_card]; decide +kernel
    | succ k =>
      exact absent (pow_dvd_pow 3 (by omega : 2≤k+1+1))
        (by decide +kernel : ∀ x : ZMod 9, poly x≠0)
  · rw [ite_eq_right h3]; exact regular p k hp h2 h3
private lemma product (m : ℕ) (hm : m ≠ 0) :
    cnt m=∏ p : m.primeFactors,cnt (p.val^m.factorization p) := by
  let e := ZMod.equivPi m hm
  let iso : roots m ≃ ((p : m.primeFactors) → roots (p.val^m.factorization p)) :=
    { toFun := fun x i ↦ ⟨e x.val i,by
        have h := congrFun (congrArg e x.2) i
        simpa only [poly,map_add,map_pow,map_one,map_zero,
          Pi.add_apply,Pi.pow_apply,Pi.one_apply,Pi.zero_apply] using h⟩
      invFun := fun x ↦ ⟨e.symm (fun i ↦ (x i).val),by
        apply e.injective
        simp only [poly,map_add,map_pow,map_one,map_zero,RingEquiv.apply_symm_apply]
        exact funext (fun i ↦ (x i).2)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun x ↦ by funext i; exact Subtype.ext (congrFun (e.apply_symm_apply _) i) }
  rw [cnt,Nat.card_congr iso,Nat.card_pi]; rfl
private abbrev allowed (m : ℕ) := ¬9∣m ∧ ∀ p ∈ m.primeFactors, p≠3 → p%3=1
private lemma total (m : ℕ) (hm : 0 < m) : cnt m =
    if allowed m then 2^(m.primeFactors.erase 3).card else 0 := by
  classical
  rw [product m hm.ne']; let K (p : m.primeFactors) := cnt (p.val^m.factorization p)
  have pos (p : m.primeFactors) : 0 < m.factorization p :=
    (Nat.prime_of_mem_primeFactors p.2).factorization_pos_of_dvd hm.ne'
      (Nat.dvd_of_mem_primeFactors p.2)
  have hK (p : m.primeFactors) :=
    localCount _ _ (Nat.prime_of_mem_primeFactors p.2) (pos p)
  have three := Nat.prime_three.pow_dvd_iff_le_factorization (k:=2) hm.ne'
  by_cases ok : allowed m
  · rw [ite_eq_left ok]; have eq (p : m.primeFactors) : K p = if p.val=3 then 1 else 2 := by
      rw [show K p= _ from hK p]; by_cases h : p.val=3
      · rw [ite_eq_left h,ite_eq_left h]; have po := pos p
        have nf := ok.1; rw [h] at po ⊢; change ¬(3^2)∣m at nf; rw [three] at nf
        rw [ite_eq_left (by omega)]
      · rw [ite_eq_right h,ite_eq_right h,ite_eq_left (ok.2 _ p.2 h)]
    change ∏ p : m.primeFactors,K p=_; simp_rw [eq]
    rw [Finset.prod_coe_sort m.primeFactors (fun p : ℕ ↦ if p=3 then (1:ℕ) else 2)]
    calc _ = ∏ p ∈ m.primeFactors.erase 3, (2:ℕ) := by
           by_cases h : 3∈m.primeFactors
           · rw [← Finset.prod_erase_mul _ _ h]; simp only [ite_true,mul_one]
             apply Finset.prod_congr rfl; intro p hp; rw [ite_eq_right (Finset.ne_of_mem_erase hp)]
           · rw [Finset.erase_eq_of_notMem h]; apply Finset.prod_congr rfl; intro p hp
             rw [ite_eq_right (show p≠3 from fun e ↦ h (e ▸ hp))]
         _ = _ := by simp
  · rw [ite_eq_right ok]; by_cases nine : 9∣m
    · have h3 : 3∈m.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_three,(by decide : 3∣9).trans nine,hm.ne'⟩
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨3,h3⟩ : m.primeFactors))
      have fact := three.mp nine; simpa [show m.factorization 3≠1 by omega] using (hK ⟨3,h3⟩)
    · have bad : ¬∀ p ∈ m.primeFactors,p≠3 → p%3=1 := fun h ↦ ok ⟨nine,h⟩
      push Not at bad; obtain ⟨p,mem,ne,v⟩ := bad
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨p,mem⟩ : m.primeFactors))
      simpa [ne,v] using (hK ⟨p,mem⟩)
private lemma witness (m : ℕ) (hm : 0 < m) : (∃ n : ℤ, (m:ℤ)∣n^2+n+1) ↔ allowed m := by
  classical
  have z (n : ℤ) : (m:ℤ)∣n^2+n+1 ↔ poly (n:ZMod m)=0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
  have eq : (∃ n : ℤ, (m:ℤ)∣n^2+n+1) ↔ Nonempty (roots m) := by
    constructor
    · rintro ⟨n,h⟩; exact ⟨⟨n,(z n).mp h⟩⟩
    · rintro ⟨x⟩; obtain ⟨n,e⟩ := ZMod.intCast_surjective x.val; exact ⟨n,(z n).mpr (e ▸ x.2)⟩
  let thirdModNZ : NeZero m := ⟨hm.ne'⟩
  have positive : 0<cnt m ↔ Nonempty (roots m) :=
    Nat.card_pos_iff.trans (and_iff_left inferInstance)
  rw [eq,← positive]; change 0<cnt m ↔ _; rw [total m hm]; by_cases h : allowed m
  · rw [ite_eq_left h]; exact iff_of_true (by positivity) h
  · rw [ite_eq_right h]; exact iff_of_false (by decide) h
private lemma modThree (m : ℕ) (hm : 0 < m) (ok : allowed m) : m%3≠2 := by
  by_cases d : 3∣m
  · rw [Nat.mod_eq_zero_of_dvd d]; decide
  · have E : (m:ZMod 3)=1 := by
      nth_rw 1 [Nat.prod_primeFactors_pow_factorization hm.ne']; push_cast
      apply Finset.prod_eq_one; intro p h
      have ne : p≠3 := fun e ↦ d (e ▸ Nat.dvd_of_mem_primeFactors h)
      have v := ok.2 _ h ne; have u : (p:ZMod 3)=1 := by rw [← ZMod.natCast_mod p 3,v]; rfl
      rw [u,one_pow]
    have q := congrArg ZMod.val E; change m%3=1 at q; omega

/-- **All moduli dividing values of the third cyclotomic polynomial.**
An integer value of $n^2+n+1$ has no positive divisor
congruent to five modulo six. More precisely, a positive modulus divides a value exactly if
nine does not divide it and every prime divisor other than three is one modulo three. The
number of solution classes is then two to the number of distinct such primes. Modulo $273$ the four
classes are $16$, $100$, $172$ and $256$.

Source: posed as an exercise in William Stein, *Elementary Number Theory: Primes,
Congruences, and Secrets*, §4.6, Exercise 4.10, p. 91,
<https://wstein.org/ent/ent.pdf#page=98>. The converse, count and example are derived. -/
public theorem third_cyclotomic_value_divisor_fibers (m : ℕ) (hm : 0 < m) :
    let ok := ¬9∣m ∧ ∀ p ∈ m.primeFactors, p≠3 → p%3=1
    ((∃ n : ℤ, (m:ℤ)∣n^2+n+1) ↔ ok) ∧
    Nat.card {x : ZMod m // x^2+x+1=0}=(if ok then 2^(m.primeFactors.erase 3).card else 0) ∧
    (∀ n : ℤ,(m:ℤ)∣n^2+n+1 → m%6≠5) ∧
    (∀ x : ZMod 273,x^2+x+1=0 ↔ x=16 ∨ x=100 ∨ x=172 ∨ x=256) := by
  refine ⟨witness m hm,total m hm,?_,by decide +kernel⟩
  intro n hn; have e := modThree m hm ((witness m hm).mp ⟨n,hn⟩); omega

end
end MetaMathlibExt
