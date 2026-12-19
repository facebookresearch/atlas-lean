/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
namespace HallThirty
open Polynomial
noncomputable section
variable {k : Type*} [Field k] [CharZero k]
public def A {R : Type*} [CommRing R] (T : R) := 18553 -9922*T +14397*T^2 -2652*T^3 +2862*T^4
    -336*T^5 +378*T^6 +12*T^7 +33*T^8 +2*T^9 +T^10
public def B {R : Type*} [CommRing R] (T : R) := -1164691 +3904161*T -1877667*T^2
    +2102099*T^3 -700503*T^4 +580785*T^5 -108631*T^6 +96507*T^7 -9729*T^8 +10963*T^9 -33*T^10
      +969*T^11 +67*T^12 +51*T^13 +3*T^14 +T^15
public def D {R : Type*} [CommRing R] (T : R) := 5029693672896 -1151585880192*T
    +730072388160*T^2 -58773123072*T^3 +101934635328*T^4 +5509980288*T^5 +4591650240*T^6
public def Ar {R : Type*} [CommRing R] (T : R) := 1 +2*T +33*T^2 +12*T^3 +378*T^4 -336*T^5
    +2862*T^6 -2652*T^7 +14397*T^8 -9922*T^9 +18553*T^10
public def Br {R : Type*} [CommRing R] (T : R) := 1 +3*T +51*T^2 +67*T^3 +969*T^4 -33*T^5
    +10963*T^6 -9729*T^7 +96507*T^8 -108631*T^9 +580785*T^10 -700503*T^11 +2102099*T^12
      -1877667*T^13 +3904161*T^14 -1164691*T^15
public def Dr {R : Type*} [CommRing R] (T : R) := 4591650240 +5509980288*T +101934635328*T^2
    -58773123072*T^3 +730072388160*T^4 -1151585880192*T^5 +5029693672896*T^6
omit [CharZero k] in
private lemma diff (T : k[X]) : A T^3-B T^2=D T := by unfold A B D; ring
omit [CharZero k] in
private lemma reciprocal (T : k[X]) : Ar T^3-Br T^2=T^24*Dr T := by unfold Ar Br Dr; ring
omit [CharZero k] in
private lemma wr : 3*derivative (A (X:k[X]))*B X-2*A X*derivative (B X)= -110199605760 := by
  unfold A B
  simp only [derivative_add,derivative_sub,derivative_neg,derivative_mul,derivative_ofNat,
    derivative_X_pow,derivative_X,Nat.reduceSub, Nat.cast_ofNat,C_ofNat]; ring
private lemma degs : (A (X:k[X])).natDegree=10 ∧ (B (X:k[X])).natDegree=15 ∧ (D
    (X:k[X])).natDegree=6 := by
  refine ⟨?_,?_,?_⟩
  · unfold A; compute_degree!
  · unfold B; compute_degree!
  · unfold D; compute_degree!
private lemma nonzero : A (X:k[X])≠0 ∧ B (X:k[X])≠0 ∧ D (X:k[X])≠0 := by
  have h:=degs (k:=k)
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩ <;> rw [e,natDegree_zero] at h <;> omega
omit [CharZero k] in
private lemma eqv (x : k) : 3*(A (X:k[X])).derivative.eval x*(B (X:k[X])).eval x-2*(A
    (X:k[X])).eval x*(B (X:k[X])).derivative.eval x= -110199605760 := by
      simpa only [eval_sub,eval_mul,eval_neg,eval_ofNat] using congrArg (Polynomial.eval x)
        (wr (k:=k))
private lemma noCommon (x : k) : (A (X:k[X])).eval x≠0 ∨ (B (X:k[X])).eval x≠0 := by
  by_contra! h; have e:=eqv x
  simp only [h.1,h.2,mul_zero,zero_mul,sub_self] at e
  exact (by norm_num : (0:k)≠ -110199605760) e
private lemma smallA (x : k) : (A (X:k[X])).rootMultiplicity x≤1 := by
  by_contra! h; obtain ⟨p,q⟩ := (one_lt_rootMultiplicity_iff_isRoot nonzero.1).mp h
  have e:=eqv x; change (A (X:k[X])).eval x=0 at p; change (A (X:k[X])).derivative.eval x=0 at q
  simp only [p,q,mul_zero,zero_mul,sub_self] at e
  exact (by norm_num : (0:k)≠ -110199605760) e
private lemma smallB (x : k) : (B (X:k[X])).rootMultiplicity x≤1 := by
  by_contra! h; obtain ⟨p,q⟩ := (one_lt_rootMultiplicity_iff_isRoot nonzero.2.1).mp h
  have e:=eqv x; change (B (X:k[X])).eval x=0 at p; change (B (X:k[X])).derivative.eval x=0 at q
  simp only [p,q,mul_zero,sub_self] at e
  exact (by norm_num : (0:k)≠ -110199605760) e
public def fiber (c : k) : k[X] := A X^3-C c*B X^2
omit [CharZero k] in
private lemma chain (c : k) : B X*derivative (fiber c)-2*derivative (B X)*fiber c=
    A X^2*(-110199605760:k[X]) := by
  rw [←wr]; unfold fiber; simp only [derivative_sub,derivative_pow,derivative_C_mul]
  norm_num [C_ofNat]; ring
private lemma simple (c x : k) (hc : c ≠ 0) : (fiber c).rootMultiplicity x ≤ 1 := by
  by_contra! h; have nz : fiber c≠0 := by intro e; rw [e,rootMultiplicity_zero] at h; omega
  obtain ⟨p,q⟩ := (one_lt_rootMultiplicity_iff_isRoot nz).mp h
  change (fiber c).eval x=0 at p; change (fiber c).derivative.eval x=0 at q
  have z:=congrArg (Polynomial.eval x) (chain c)
  simp only [eval_sub,eval_mul,eval_pow,eval_neg,eval_ofNat,p,q,mul_zero,sub_self] at z
  have ax : (A (X:k[X])).eval x=0 := by
    rcases mul_eq_zero.mp z.symm with t|t
    · exact (pow_eq_zero_iff (by decide : 2≠0)).mp t
    · exact False.elim ((by norm_num : (-110199605760:k)≠0) t)
  have e : c*(B (X:k[X])).eval x^2=0 := by
    rw [fiber,eval_sub,eval_pow,eval_mul,eval_C,eval_pow,ax] at p; linear_combination -p
  exact (noCommon x).elim (fun r => r ax) (fun r => (mul_ne_zero hc (pow_ne_zero 2 r)) e)
omit [CharZero k] in
private lemma oneFiber : fiber (1:k)=D (X:k[X]) := by simpa [fiber] using diff (X:k[X])
omit [CharZero k] in
private lemma distinct [IsAlgClosed k] [DecidableEq k] (f : k[X])
    (h : ∀ x, f.rootMultiplicity x ≤ 1) :
    f.roots.Nodup ∧ f.roots.toFinset.card=f.natDegree := by
  classical
  have nd := Multiset.nodup_iff_count_le_one.mpr (fun x => (f.count_roots (a:=x)) ▸ h x)
  exact ⟨nd,(Multiset.toFinset_card_of_nodup nd).trans (IsAlgClosed.splits
    f).natDegree_eq_card_roots.symm⟩
private lemma inf : (Ar (X:k[X])^3-Br X^2).rootMultiplicity 0=24 ∧ (Br (X:k[X])).eval 0=1 := by
  have ev : (Dr (X:k[X])).eval 0=4591650240 := by simp [Dr]
  have ne : ¬(Dr (X:k[X])).IsRoot 0 := by rw [IsRoot.def,ev]; norm_num
  have nd : Dr (X:k[X])≠0 := by intro e; exact ne (by simp [e])
  rw [reciprocal,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 24 X_ne_zero) nd),
    rootMultiplicity_eq_zero ne,add_zero]
  classical
  rw [←count_roots,roots_pow,roots_X]; simp [Br]
end
end HallThirty
open Polynomial HallThirty

/-- **The three branch fibers of a degree-thirty Hall rational function.**
In characteristic zero take A and B with the following coefficients in ascending powers of t:
A: (18553,−9922,14397,−2652,2862,−336,378,12,33,2,1);
B: (−1164691,3904161,−1877667,2102099,−700503,580785,−108631,96507,−9729,10963,−33,969,67,51,3,1).
Then D=A³−B² has coefficients (5029693672896,−1151585880192,730072388160,−58773123072,
101934635328,5509980288,4591650240). Since 3A′B−2AB′=−110199605760, all three
polynomials have simple roots and no two have a common root. The function A³/B² has degree 30.
Over an algebraically closed field its ten zeros have multiplicity three and its fifteen
poles have multiplicity two. Over one there are six simple finite points, and infinity has
multiplicity 24: in the parameter 1/t, the numerator of A³/B²−1 vanishes to order 24
and the denominator is a unit. Every other fiber is unramified.

Source: Noam D. Elkies, *Rational points near curves and small nonzero |x³−y²| via lattice
reduction*, [§4.1, pp. 23–24, equation (35)](https://arxiv.org/pdf/math/0005139#page=24). -/
public theorem the_three_branch_fibers_of_a_degree_thirty_hall_rational_function :
    ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [DecidableEq k],
    let a:=A (X:k[X]); let b:=B (X:k[X]); let d:=D (X:k[X]);
    a^3-b^2=d ∧ 3*a.derivative*b-2*a*b.derivative= -110199605760 ∧
    (a^3).natDegree=30 ∧ (b^2).natDegree=30 ∧ d.natDegree=6 ∧
    IsCoprime a b ∧ IsCoprime a d ∧ IsCoprime b d ∧
    a.roots.Nodup ∧ b.roots.Nodup ∧ d.roots.Nodup ∧
    a.roots.toFinset.card=10 ∧ b.roots.toFinset.card=15 ∧ d.roots.toFinset.card=6 ∧
    (a^3).roots=3 • a.roots ∧ (b^2).roots=2 • b.roots ∧
    (∀ c : k,c≠0 → ∀ x,(fiber c).rootMultiplicity x≤1) ∧
    (Ar (X:k[X])^3-Br X^2).rootMultiplicity 0=24 ∧ (Br (X:k[X])).eval 0=1 := by
  intro k _ _ _ _; dsimp only; have de:=degs (k:=k)
  have ha:=distinct (A (X:k[X])) smallA; have hb:=distinct (B (X:k[X])) smallB
  have hd:=distinct (D (X:k[X])) (fun x => oneFiber (k:=k) ▸ simple 1 x one_ne_zero)
  have common (x : k) := noCommon x
  have ab := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k (A (X:k[X])) (B X)).mpr (fun x => by
      simpa using common x)
  have ad : IsCoprime (A (X:k[X])) (D X) := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).mpr; intro x
    rw [←diff]; simp only [coe_aeval_eq_eval,eval_sub,eval_pow]
    rcases common x with h|h
    · exact Or.inl h
    · by_cases e : (A (X:k[X])).eval x=0
      · right; rw [e]; simpa using pow_ne_zero 2 h
      · exact Or.inl e
  have bd : IsCoprime (B (X:k[X])) (D X) := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).mpr; intro x
    rw [←diff]; simp only [coe_aeval_eq_eval,eval_sub,eval_pow]
    rcases common x with h|h
    · by_cases e : (B (X:k[X])).eval x=0
      · right; rw [e]; simpa using pow_ne_zero 3 h
      · exact Or.inl e
    · exact Or.inl h
  exact ⟨diff _,wr,by rw [natDegree_pow,de.1],by rw [natDegree_pow,de.2.1],de.2.2,ab,ad,bd,
    ha.1,hb.1,hd.1,ha.2.trans de.1,hb.2.trans de.2.1,hd.2.trans de.2.2,roots_pow ..,
      roots_pow ..,fun c hc x => simple c x hc,inf⟩
end MetaMathlibExt
