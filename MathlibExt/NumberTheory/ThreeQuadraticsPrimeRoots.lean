/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
import MathlibExt.NumberTheory.Padics.HilbertSymbol.OddFormula
import Mathlib.Tactic

/-!
# A reducible sextic with a root modulo every prime

## References

* J. S. Milne, *Algebraic Number Theory*, Remark 8.40(d).
-/

namespace Polynomial
private abbrev f {R : Type*} [CommRing R] (x : R) := (x^2-2)*(x^2-3)*(x^2-6)
private lemma root {R : Type*} [CommRing R] [IsDomain R] (x : R) :
    f x=0 ↔ x^2=2 ∨ x^2=3 ∨ x^2=6 := by simp [f,or_assoc,sub_eq_zero]
private lemma map_f {R S : Type*} [CommRing R] [CommRing S] (e : R →+* S) (x : R) :
    e (f x)=f (e x) := by norm_num [f,map_ofNat]
private lemma integral {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (h : f x = 0) : ‖x‖ ≤ 1 := by
  have b (k : ℕ) (hk : x^2=(k:ℚ_[p])) : ‖x‖≤1 := by
    have he := congrArg norm hk; rw [norm_pow] at he
    have le : ‖(k:ℚ_[p])‖≤1 := (k:ℤ_[p]).2
    nlinarith [sq_nonneg (‖x‖-1),norm_nonneg x]
  rcases (root x).mp h with r|r|r
  · exact b 2 r
  · exact b 3 r
  · exact b 6 r
private lemma finiteException (p : ℕ) [Fact p.Prime] (h : ∀ x : ZMod (p^3), f x≠0) :
    ∀ x : ℚ_[p], f x≠0 := by
  intro x hx; let y : ℤ_[p] := ⟨x,integral hx⟩
  have hy : f y=0 := by apply Subtype.ext; exact hx
  apply h (PadicInt.toZModPow 3 y); rw [←map_f,hy,map_zero]
private lemma size (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    {x : ZMod p | f x=0}.toFinset.card =
      if IsSquare (2:ZMod p) ∧ IsSquare (3:ZMod p) then 6 else 2 := by
  classical
  let s (n : ℤ) := {x : ZMod p | x^2=(n:ZMod p)}.toFinset
  have nz (k : ℕ) (h : 0<k) (lt : k<p) : (k:ZMod p)≠0 :=
    fun e => (Nat.not_dvd_of_pos_of_lt h lt) ((ZMod.natCast_eq_zero_iff ..).mp e)
  have n2 : (2:ZMod p)≠0 := nz 2 (by decide) (by omega)
  have n3 : (3:ZMod p)≠0 := nz 3 (by decide) (by omega)
  have dif (a b : ℕ) (h : a<b) (k : b-a<p) : (a:ZMod p)≠(b:ZMod p) := by
    intro e; apply nz (b-a) (by omega) k; rw [Nat.cast_sub (by omega),e,sub_self]
  have dis (a b : ℕ) (h : a<b) (k : b-a<p) : Disjoint (s a) (s b) := by
    apply Finset.disjoint_left.mpr; intro x hx hy
    simp only [s,Set.mem_toFinset,Set.mem_ofPred_eq,Int.cast_natCast] at hx hy
    exact dif a b h k (hx.symm.trans hy)
  have d23 := dis 2 3 (by decide) (by omega); have d26 := dis 2 6 (by decide) (by omega)
  have d36 := dis 3 6 (by decide) (by omega)
  have eq : {x : ZMod p | f x=0}.toFinset=(s 2 ∪ s 3) ∪ s 6 := by
    ext x; simp [s,or_assoc,sub_eq_zero]
  norm_num only [Nat.cast_ofNat] at d23 d26 d36
  rw [eq,Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d26,d36⟩),
    Finset.card_union_of_disjoint d23]
  have sz (a : ℤ) : ((s a).card:ℤ)=legendreSym p a+1 := legendreSym.card_sqrts p (by omega) a
  have cn : ((s 6).card:ℤ)=legendreSym p 2*legendreSym p 3+1 :=
    (sz 6).trans (by rw [←legendreSym.mul]; norm_num)
  have t := sz 2; have u := sz 3
  have l2 : legendreSym p 2=1 ↔ IsSquare (2:ZMod p) := by
    simpa only [Int.cast_ofNat] using (legendreSym.eq_one_iff (p := p) (a := 2) (by simpa using n2))
  have l3 : legendreSym p 3=1 ↔ IsSquare (3:ZMod p) := by
    simpa only [Int.cast_ofNat] using (legendreSym.eq_one_iff (p := p) (a := 3) (by simpa using n3))
  rcases legendreSym.eq_one_or_neg_one (p := p) (a := 2) (by simpa using n2) with x|x <;>
    rcases legendreSym.eq_one_or_neg_one (p := p) (a := 3) (by simpa using n3) with y|y
  · rw [ite_eq_left ⟨l2.mp x,l3.mp y⟩]
    rw [x,y] at cn; rw [x] at t; rw [y] at u; norm_num1 at cn t u; omega
  · rw [ite_eq_right (fun h => by have := l3.mpr h.2; omega)]
    rw [x,y] at cn; rw [x] at t; rw [y] at u; norm_num1 at cn t u; omega
  · rw [ite_eq_right (fun h => by have := l2.mpr h.1; omega)]
    rw [x,y] at cn; rw [x] at t; rw [y] at u; norm_num1 at cn t u; omega
  · rw [ite_eq_right (fun h => by have := l2.mpr h.1; omega)]
    rw [x,y] at cn; rw [x] at t; rw [y] at u; norm_num1 at cn t u; omega
private lemma simple (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (x : ZMod p) (hx : f x = 0) :
    (derivative ((X^2-2)*(X^2-3)*(X^2-6) : (ZMod p)[X])).eval x ≠ 0 := by
  have nz (k : ℕ) (h : 0<k) (lt : k<p) : (k:ZMod p)≠0 :=
    fun e => (Nat.not_dvd_of_pos_of_lt h lt) ((ZMod.natCast_eq_zero_iff ..).mp e)
  have n2 : (2:ZMod p)≠0 := nz 2 (by decide) (by omega)
  have n3 : (3:ZMod p)≠0 := nz 3 (by decide) (by omega)
  have n6 : (6:ZMod p)≠0 := by rw [show (6:ZMod p)=2*3 by norm_num]; exact mul_ne_zero n2 n3
  rw [derivative_mul,derivative_mul]
  simp only [derivative_sub,derivative_X_pow,derivative_ofNat,sub_zero,eval_add,eval_mul,
    eval_sub,eval_pow,eval_X,eval_ofNat,eval_C]; rcases (root x).mp hx with e|e|e
  · have xx : x≠0 := fun h => n2 (by simpa [h] using e.symm)
    rw [e]; convert mul_ne_zero (pow_ne_zero 3 n2) xx using 1; ring
  · have xx : x≠0 := fun h => n3 (by simpa [h] using e.symm)
    rw [e]; convert mul_ne_zero (neg_ne_zero.mpr n6) xx using 1; ring
  · have xx : x≠0 := fun h => n6 (by simpa [h] using e.symm)
    rw [e]; convert mul_ne_zero (mul_ne_zero (pow_ne_zero 3 n2) n3) xx using 1; ring
private lemma liftRoot (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (x : ZMod p) (hx : f x = 0) :
    ∃ y : ℤ_[p], f y=0 ∧ PadicInt.toZMod y=x := by
  have one (n : ℕ) (h : x^2=(n:ZMod p)) (nx : (n:ZMod p)≠0) :
      ∃ y : ℤ_[p], y^2=n ∧ PadicInt.toZMod y=x := by
    have issq : IsSquare (n:ZMod p) := ⟨x,by simpa [sq] using h.symm⟩
    obtain ⟨y,hy⟩ := PadicInt.isSquare_of_isSquare_toZMod (by omega : p≠2)
      (w := (n:ℤ_[p])) (by simpa using nx) (by simpa using issq)
    have yy : y^2=n := by simpa [sq] using hy.symm
    have eq : (PadicInt.toZMod y)^2=x^2 := by rw [←map_pow,yy,map_natCast,h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · exact ⟨y,yy,e⟩
    · exact ⟨-y,by simpa using yy,by rw [map_neg,e,neg_neg]⟩
  have nz (k : ℕ) (h : 0<k) (lt : k<p) : (k:ZMod p)≠0 :=
    fun e => (Nat.not_dvd_of_pos_of_lt h lt) ((ZMod.natCast_eq_zero_iff ..).mp e)
  have n2 : (2:ZMod p)≠0 := nz 2 (by decide) (by omega)
  have n3 : (3:ZMod p)≠0 := nz 3 (by decide) (by omega)
  have n6 : (6:ZMod p)≠0 := by rw [show (6:ZMod p)=2*3 by norm_num]; exact mul_ne_zero n2 n3
  rcases (root x).mp hx with h|h|h
  · obtain ⟨y,e,r⟩ := one 2 h n2; exact ⟨y,(root y).mpr (.inl e),r⟩
  · obtain ⟨y,e,r⟩ := one 3 h n3; exact ⟨y,(root y).mpr (.inr (.inl e)),r⟩
  · obtain ⟨y,e,r⟩ := one 6 h n6; exact ⟨y,(root y).mpr (.inr (.inr e)),r⟩

open scoped Classical in
/-- **$(X^2-2)(X^2-3)(X^2-6)$ has a root modulo every prime, but none over the rationals.**
Write $f = (X^2-2)(X^2-3)(X^2-6)$. Then $f$ has no rational root, and $f$ has a root modulo every
prime $p$. For each prime $p \ge 5$, $f$ has exactly six roots modulo $p$ if both 2 and 3 are
squares modulo $p$, and exactly two otherwise; every such root is simple (the derivative of $f$
does not vanish at it) and is the reduction of a root of $f$ in $\mathbb Z_p$. Finally, $f$ has
no root modulo 8, no root modulo 27, no root in $\mathbb Q_2$ and no root in $\mathbb Q_3$.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Remark 8.40(d), p. 150. The root counts, simplicity, lifts and the obstructions modulo 8
and 27 are derived here. -/
public theorem three_quadratics_prime_roots_and_local_exceptions :
    let F := fun {R : Type} [CommRing R] (x : R) => (x^2-2)*(x^2-3)*(x^2-6)
    (∀ x : ℚ, F x≠0) ∧ (∀ (p : ℕ) [Fact p.Prime], ∃ x : ZMod p, F x=0) ∧
      (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        {x : ZMod p | F x=0}.toFinset.card=(if IsSquare (2:ZMod p) ∧ IsSquare (3:ZMod p)
          then 6 else 2) ∧ ∀ x : ZMod p, F x=0 → ∃ y : ℤ_[p], F y=0 ∧ PadicInt.toZMod y=x) ∧
      (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ x : ZMod p, F x=0 →
        (derivative ((X^2-2)*(X^2-3)*(X^2-6) : (ZMod p)[X])).eval x ≠ 0) ∧
      (∀ x : ZMod 8, F x≠0) ∧ (∀ x : ZMod 27, F x≠0) ∧
      (∀ x : ℚ_[2], F x≠0) ∧ (∀ x : ℚ_[3], F x≠0) := by
  intro F; have a : ∀ x : ZMod 8, f x≠0 := by decide +kernel
  have b : ∀ x : ZMod 27, f x≠0 := by decide +kernel
  have l := finiteException 2 a; have r := finiteException 3 b
  refine ⟨?_,?_,fun p _ hp => ⟨size p hp,liftRoot p hp⟩,fun p _ => simple p,a,b,l,r⟩
  · intro x h
    exact l (x:ℚ_[2]) ((map_f (Rat.castHom ℚ_[2]) x).symm.trans
      ((congrArg (Rat.castHom ℚ_[2]) h).trans (map_zero _)))
  · intro p inst; by_cases h : 5 ≤ p
    · have pos : 0<{x : ZMod p | f x=0}.toFinset.card := by rw [size p h]; split <;> decide
      obtain ⟨x,hx⟩ := Finset.card_pos.mp pos; exact ⟨x,Set.mem_toFinset.mp hx⟩
    · have prime : p.Prime := inst.out
      have : p=2 ∨ p=3 := by interval_cases p <;> norm_num at *
      rcases this with rfl|rfl
      · exact ⟨0, (root _).mpr (.inl (by norm_num; rfl))⟩
      · exact ⟨0, (root _).mpr (.inr (.inl (by norm_num; rfl)))⟩

end Polynomial
