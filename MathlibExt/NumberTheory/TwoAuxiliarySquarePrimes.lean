/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.SquareClasses
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# Two auxiliary primes for the rational S-unit square test

## References

* J. S. Milne, *Class Field Theory*, VII, Lemma 6.9 and Proposition 6.10.
-/

namespace Padic
open ZMod
private abbrev SignPair := Bool × Bool
private def test (r : Fin 8) (b : SignPair) : Bool :=
  decide ((if b.1 then (if r.val % 4 = 1 then 1 else -1 : ℤ) else 1) *
    (if b.2 then (if r.val = 1 ∨ r.val = 7 then 1 else -1 : ℤ) else 1) = 1)
private abbrev good (r s : ℕ) := r % 8 ≠ 1 ∧ s % 8 ≠ 1 ∧ r % 8 ≠ s % 8
private abbrev pairTest (r s : Fin 8) (b : SignPair) := (test r b, test s b)
private lemma enum (r s : Fin 8) (hr : r.val % 2 = 1) (hs : s.val % 2 = 1) :
    (Function.Surjective (pairTest r s) ↔ good r.val s.val) := by
  unfold Function.Surjective; revert r s; decide +kernel
private abbrev bits (p q : ℕ) (b c : Bool) := (if b then p else 1)*(if c then q else 1)
private lemma enumBits (r s : Fin 8) (hr : r.val % 2 = 1) (hs : s.val % 2 = 1) :
    (∀ i j : Bool, (bits r.val s.val i j) % 8 = 1 → i = false ∧ j = false) ↔ good r.val s.val := by
  revert r s; decide +kernel
private lemma oddTest (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (v : SignPair) :
    IsSquare ((if v.1 then -1 else 1 : ℚ_[p]) * (if v.2 then 2 else 1)) ↔
      test ⟨p % 8,Nat.mod_lt _ (by decide)⟩ v = true := by
  let m : ℤ := (if v.1 then -1 else 1)*(if v.2 then 2 else 1)
  have eq : ((if v.1 then -1 else 1 : ℚ_[p]) * (if v.2 then 2 else 1)) = (m:ℚ_[p]) := by
    push_cast [m]; split <;> split <;> simp_all
  have un : IsUnit (m:ℤ_[p]) := by
    have pu : IsUnit (2:ℤ_[p])  := PadicInt.isUnit_iff.mpr
      ((PadicInt.norm_natCast_eq_one_iff (n := 2)).mpr
        ((Nat.coprime_primes hp.out Nat.prime_two).mpr h2))
    rcases v with ⟨a,b⟩; cases a <;> cases b <;> simp [m,pu]
  have unit := isSquare_zpow_mul_iff_of_ne_two h2 0 un.unit
  have val : ((un.unit:ℤ_[p]):ℚ_[p]) = (m:ℚ_[p]) := by rw [IsUnit.unit_spec]; norm_cast
  have modp : PadicInt.toZMod (un.unit:ℤ_[p]) = (m:ZMod p) := by rw [IsUnit.unit_spec,map_intCast]
  have nz : (m:ZMod p) ≠ 0 := modp ▸ (un.unit.isUnit.map PadicInt.toZMod).ne_zero
  rw [eq,←val,
    show IsSquare ((un.unit:ℤ_[p]):ℚ_[p]) ↔ IsSquare (m:ZMod p) by simpa [modp] using unit,
    ←legendreSym.eq_one_iff p nz]
  have hh := hp.out.eq_two_or_odd.resolve_left h2
  have e1 : legendreSym p (-1) = if p % 4 = 1 then 1 else -1 := by
    rw [legendreSym.at_neg_one h2]
    rw [χ₄_nat_eq_if_mod_four,ite_eq_right (by omega)]
  have e2 : legendreSym p 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
    rw [legendreSym.at_two h2]
    rw [χ₈_nat_eq_if_mod_eight,ite_eq_right (by omega)]
  obtain ⟨a,b⟩ := v; dsimp only [m]; rw [legendreSym.mul]
  cases a <;> cases b <;>
    simp only [test,Bool.false_eq_true,ite_false,ite_true,decide_eq_true_eq,
      legendreSym.at_one,e1,e2,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)]
private lemma squareStrip {F : Type*} [Field F] (x t : F) (ht : t ≠ 0) :
    IsSquare (x*t^2) ↔ IsSquare x := by
  constructor
  · rintro ⟨y,h⟩; refine ⟨y/t,?_⟩; field_simp [ht]; linear_combination h
  · rintro ⟨y,rfl⟩; exact ⟨y*t,by ring⟩
private lemma dyad (d : ℕ) (hd : Odd d) (a : Bool) :
    IsSquare ((if a then 2 else 1 : ℚ_[2])*(d:ℚ_[2])) ↔ a = false ∧ d % 8 = 1 := by
  have u : IsUnit (d:ℤ_[2])  := PadicInt.isUnit_iff.mpr
    ((PadicInt.norm_natCast_eq_one_iff (n := d)).mpr (Nat.coprime_two_left.mpr hd))
  have e : PadicInt.toZModPow 3 (u.unit:ℤ_[2]) = (d:ZMod 8) := by
    rw [IsUnit.unit_spec]; exact map_natCast ..
  have v : ((u.unit:ℤ_[2]):ℚ_[2]) = (d:ℚ_[2]) := by rw [IsUnit.unit_spec]; norm_cast
  cases a
  · simpa [v,e,show (d:ZMod 8) = 1 ↔ d % 8 = 1 from (ZMod.natCast_eq_natCast_iff d 1 8)] using
      isSquare_two_zpow_mul_iff 0 u.unit
  · simpa [v] using isSquare_two_zpow_mul_iff 1 u.unit
private lemma nSqRat (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (b c : Bool) :
    IsSquare (bits p q b c : ℚ) ↔ b = false ∧ c = false := by
  rw [Rat.isSquare_natCast_iff]; cases b <;> cases c
  · simp [bits]
  · simp [bits,hq.not_isSquare]
  · simp [bits,hp.not_isSquare]
  simp only [bits,ite_true,Bool.true_eq_false,and_self,iff_false]
  have cp := (Nat.coprime_primes hp hq).mpr ne
  intro ⟨t,e⟩; have d := Nat.dvd_of_mul_dvd_mul_left hp.pos (show p*p ∣ p*q by
    have pt : p ∣ t := hp.dvd_mul.mp (e ▸ dvd_mul_right p q) |>.elim id id
    rw [e]; exact mul_dvd_mul pt pt); exact ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d)
private lemma valPrime (r t : ℕ) (hr : r.Prime) (ht : t.Prime) :
    padicValRat r (t:ℚ) = if r = t then 1 else 0 := by
  split_ifs with h
  · subst t; exact padicValRat.self hr.one_lt
  · have nd : ¬r ∣ t := fun e => h ((Nat.prime_dvd_prime_iff_eq hr ht).mp e)
    rw [padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd nd]; rfl
private lemma positiveBits (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (b c : Bool) : 0 < bits p q b c := by
  cases b <;> cases c <;> simp [bits,hp,hq]
private lemma bitsOdd (p q : ℕ) (hp : Odd p) (hq : Odd q) (b c : Bool) : Odd (bits p q b c) := by
  cases b <;> cases c <;> simp [bits,hp,hq,hp.mul hq]
private lemma vbits (r p q : ℕ) (hr : r.Prime) (hp : p.Prime) (hq : q.Prime) (b c : Bool) :
    padicValRat r (bits p q b c : ℚ) =
      (if r = p ∧ b = true then 1 else 0)+(if r = q ∧ c = true then 1 else 0) := by
  let pr : Fact r.Prime := ⟨hr⟩
  have pn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have qn : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  cases b <;> cases c <;> simp [bits,padicValRat.mul pn qn,valPrime r p hr hp,valPrime r q hr hq]
/-- **Two auxiliary odd primes detect squares of rational S-units precisely in distinct classes.**
For S consisting of the real and dyadic places, the four S-unit square classes are represented
by 1, −1, 2 and −2. For distinct odd primes $p,q$, their local square tests on $1,-1,2,-2$ give
every pair of signs exactly when $p$ and $q$ are distinct modulo $8$ and both lie in $\{3,5,7\}$
modulo $8$. This is also exactly when a positive rational supported at 2,p,q is forced to be a
square by its dyadic test.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, VII, Lemma 6.9 and Proposition 6.10, pp. 218–219. The exact two-prime criterion and
counterexamples to its converse without the residue condition are derived here. -/
public theorem two_auxiliary_primes_detect_rational_s_unit_squares (p q : ℕ)
    [hp : Fact p.Prime] [hq : Fact q.Prime] (p2 : p ≠ 2) (q2 : q ≠ 2) (pq : p ≠ q) :
    let good := p % 8 ≠ 1 ∧ q % 8 ≠ 1 ∧ p % 8 ≠ q % 8
    let u := fun v : Bool × Bool => (if v.1 then -1 else 1 : ℚ) * (if v.2 then 2 else 1)
    (good ↔ ∀ a b : Bool, ∃ v, (IsSquare (u v : ℚ_[p]) ↔ a = true) ∧
      (IsSquare (u v : ℚ_[q]) ↔ b = true)) ∧
    (good ↔ ∀ x : ℚ, 0 < x → (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ p → r ≠ q → padicValRat r x = 0) →
      IsSquare (x:ℚ_[2]) → IsSquare x) ∧
    (¬good → ∃ d : ℕ, (d = p ∨ d = q ∨ d = p*q) ∧ IsSquare (d:ℚ_[2]) ∧ ¬IsSquare (d:ℚ)) := by
  classical
  intro good u
  let P : Fin 8 := ⟨p % 8,Nat.mod_lt _ (by decide)⟩
  let Q : Fin 8 := ⟨q % 8,Nat.mod_lt _ (by decide)⟩
  have po := hp.out.odd_of_ne_two p2; have qo := hq.out.odd_of_ne_two q2
  have ph : P.val % 2 = 1 := by dsimp [P]; have := hp.out.eq_two_or_odd.resolve_left p2; omega
  have qh : Q.val % 2 = 1 := by dsimp [Q]; have := hq.out.eq_two_or_odd.resolve_left q2; omega
  have gg : Padic.good P.val Q.val ↔ good := by simp [Padic.good,P,Q,good]
  have sur := (enum P Q ph qh).trans gg; have ck := (enumBits P Q ph qh).trans gg
  have red (b c : Bool) : bits P.val Q.val b c %8 = bits p q b c %8 := by
    cases b <;> cases c <;> simp [bits,P,Q,Nat.mul_mod]
  have dy (b c : Bool) : IsSquare (bits p q b c : ℚ_[2]) ↔ bits P.val Q.val b c %8 = 1 := by
    rw [red]; simpa using dyad (bits p q b c) (bitsOdd p q po qo b c) false
  have fail (h : ¬good) : ∃ b c : Bool, ¬(b = false ∧ c = false) ∧
      IsSquare (bits p q b c : ℚ_[2]) ∧ ¬IsSquare (bits p q b c : ℚ) := by
    have neg := mt ck.mp h; push Not at neg
    obtain ⟨b,c,hd,hn⟩ := neg
    refine ⟨b,c,?_,(dy b c).mpr hd,?_⟩
    · intro e; exact hn e.1 e.2
    · intro e; obtain ⟨h1,h2⟩ := (nSqRat p q hp.out hq.out pq b c).mp e; exact hn h1 h2
  have char (r : ℕ) [Fact r.Prime] (r2 : r ≠ 2) (v : SignPair) :
      IsSquare (u v : ℚ_[r]) ↔ test ⟨r % 8,Nat.mod_lt _ (by decide)⟩ v = true := by
    have h := oddTest r r2 v
    rcases v with ⟨i,j⟩; cases i <;> cases j <;> simpa [u] using h
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · rw [←sur]; constructor
    · intro h a b; obtain ⟨v,ev⟩ := h (a,b)
      have e : test P v = a := congrArg Prod.fst ev; have f : test Q v = b := congrArg Prod.snd ev
      refine ⟨v,?_,?_⟩
      · rw [char p p2 v]; exact iff_of_eq (congrArg (· = true) e)
      · rw [char q q2 v]; exact iff_of_eq (congrArg (· = true) f)
    · intro h ⟨a,b⟩; obtain ⟨v,e,f⟩ := h a b; refine ⟨v,Prod.ext ?_ ?_⟩
      · exact Bool.eq_iff_iff.mpr ((char p p2 v).symm.trans e)
      · exact Bool.eq_iff_iff.mpr ((char q q2 v).symm.trans f)
  · intro h x hx hsup hdy
    let f (r : ℕ) := padicValRat r x
    let b := decide (f p %2 = 1); let c := decide (f q %2 = 1); let d := bits p q b c
    have dp := positiveBits p q hp.out.pos hq.out.pos b c
    have nz : (d:ℚ) ≠ 0 := by exact_mod_cast dp.ne'
    have V (r : ℕ) (hr : r.Prime) : padicValRat r (d:ℚ) = _ := vbits r p q hr hp.out hq.out b c
    have evenTwo : Even (f 2) := by
      obtain ⟨z,hz⟩ := hdy; have E := congrArg Padic.valuation hz
      rw [Padic.valuation_ratCast,←sq,Padic.valuation_pow] at E
      exact ⟨z.valuation,by dsimp [f]; omega⟩
    have sq : IsSquare (x/(d:ℚ)) := by
      apply Rat.isSquare_iff_even_factorization.mpr; refine ⟨by positivity,?_⟩
      intro r hr; let rp : Fact r.Prime := ⟨hr⟩; rw [padicValRat.div hx.ne' nz,V r hr]
      have par (v : ℤ) : Even (v-(if v % 2 = 1 then 1 else 0)) := by
        rw [Int.even_iff]; split <;> omega
      by_cases a : r = p
      · subst r; simpa [pq,b,f] using par (padicValRat p x)
      by_cases z : r = q
      · subst r; simpa [pq.symm,c,f] using par (padicValRat q x)
      simp only [a,z,false_and,ite_false,zero_add,sub_zero]
      by_cases e : r = 2
      · subst r; exact evenTwo
      · rw [hsup r hr e a z]; exact ⟨0,rfl⟩
    obtain ⟨t,ht⟩ := sq
    have xt : x = (d:ℚ)*t^2 := by field_simp [nz] at ht; rw [sq]; linear_combination ht
    have tn : t ≠ 0 := by rintro rfl; simp at xt; linarith
    have xd : (x:ℚ_[2]) = (d:ℚ_[2])*(t:ℚ_[2])^2 := by exact_mod_cast xt
    have dlocal : IsSquare (d:ℚ_[2]) :=
      (squareStrip _ (t:ℚ_[2]) (by exact_mod_cast tn)).mp (xd ▸ hdy)
    obtain ⟨be,ce⟩ := ck.mpr h b c ((dy b c).mp dlocal)
    rw [xt,show d = 1 by simp [d,be,ce],Nat.cast_one,one_mul]; exact ⟨t,pow_two t⟩
  · intro all; by_contra bad; obtain ⟨b,c,_,hd,hns⟩ := fail bad; apply hns
    apply all _ (by exact_mod_cast positiveBits p q hp.out.pos hq.out.pos b c) _ hd
    intro r hr _ ep eq; simpa [ep,eq] using vbits r p q hr hp.out hq.out b c
  · intro bad; obtain ⟨b,c,hn,hd,hns⟩ := fail bad; refine ⟨_,?_,hd,hns⟩
    cases b <;> cases c <;> simp_all [bits]
end Padic
