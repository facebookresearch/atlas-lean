/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open Polynomial
public instance bilkentThreePrime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
noncomputable section
private abbrev F := ZMod 3
private abbrev R := Polynomial (ZMod 3)

/-- The coefficient triple of a binary quadratic form over $\mathbb F_3[T]$. -/
public abbrev bilkentTernaryTriple :=
  Polynomial (ZMod 3) × Polynomial (ZMod 3) × Polynomial (ZMod 3)
/-- Evaluation on a pair of polynomials. -/
public def bilkentFormValue (q : bilkentTernaryTriple) (x y : Polynomial (ZMod 3)) :
    Polynomial (ZMod 3) := q.1*x^2+q.2.1*x*y+q.2.2*y^2

/-- Proper equivalence under a two by two polynomial change of determinant one. -/
public def bilkentFormEquiv (q r : bilkentTernaryTriple) : Prop :=
  ∃ a b c d : R, a*d-b*c=1 ∧ ∀ x y, bilkentFormValue q (a*x+b*y) (c*x+d*y)=bilkentFormValue r x y

/-- The five reduced forms, with the exact discriminant fixed rather than its square class. -/
public def bilkentEvenForms : Fin 5 → bilkentTernaryTriple :=
  ![(1,0,X^2-1),(X,1,X),(X,-1,X),(X-1,0,X+1),(X+1,0,X-1)]

/-- The reduction inequalities and discriminant equation. Primitivity follows automatically
here: any common nonunit divisor would have its square dividing the squarefree discriminant. -/
public def bilkentEvenReduced (q : bilkentTernaryTriple) : Prop :=
  q.1.Monic ∧ q.2.1.degree<q.1.degree ∧ q.1.degree≤q.2.2.degree ∧ q.2.1^2-4*q.1*q.2.2=1-X^2

private lemma normal {A B D : R} (h : bilkentEvenReduced (A, B, D)) :
    ∃ i, (A,B,D) = bilkentEvenForms i := by
  rcases h with ⟨mon,lt,le,disc⟩
  change B^2-4*A*D=1-X^2 at disc
  change B.degree<A.degree at lt; change A.degree≤D.degree at le
  change A.Monic at mon
  have four : (4:R)=1 := by
    simpa only [map_ofNat,map_one] using congrArg (C : F →+* R) (by decide : (4:F)=1)
  rw [four,one_mul] at disc
  have E : A*D=B^2+(X^2-1) := by linear_combination -disc
  have dn : D≠0 := by
    intro h; rw [h,degree_zero] at le; exact mon.ne_zero (degree_eq_bot.mp (le_bot_iff.mp le))
  have nl : A.natDegree≤D.natDegree := by
    simpa [degree_eq_natDegree mon.ne_zero,degree_eq_natDegree dn] using le
  have bound : A.natDegree≤1 := by
    by_contra! bad
    have bl : B.natDegree<A.natDegree := by
      by_cases z : B=0
      · simp [z]; omega
      · simpa [degree_eq_natDegree z,degree_eq_natDegree mon.ne_zero] using lt
    have up := natDegree_add_le (B^2) ((X:R)^2-1)
    rw [← E,natDegree_mul mon.ne_zero dn,natDegree_pow] at up
    have ux : ((X:R)^2-1).natDegree≤2 := by compute_degree
    omega
  have zeroOr : A.natDegree=0 ∨ A.natDegree=1 := by omega
  rcases zeroOr with h0|h1
  · have A1 := eq_one_of_monic_natDegree_zero mon h0; subst A
    have bz : B=0 := by
      by_contra bz
      rw [degree_eq_natDegree bz,degree_one] at lt
      exact Nat.not_lt_zero _ (by exact_mod_cast lt)
    subst B; simp only [one_mul,zero_pow (by decide : 2≠0),zero_add] at E
    exact ⟨0,by simp [bilkentEvenForms,E]⟩
  · have AE := mon.eq_X_add_C h1
    have BE := eq_C_of_natDegree_le_zero (p := B) (by
      by_cases z : B=0
      · simp [z]
      · rw [degree_eq_natDegree z,degree_eq_natDegree mon.ne_zero,h1] at lt
        have e : B.natDegree < 1 := by exact_mod_cast lt
        omega)
    let a := A.coeff 0; let b := B.coeff 0
    have eqA : A=X+C a := AE
    have eqB : B=C b := BE
    have rel := congrArg (eval (-a)) E
    have rel' : (0:F) = b^2 + (a^2-1) := by simpa [eqA,eqB] using rel
    have root : b^2+a^2=1 := by linear_combination -rel'
    have tab : ∀ a b : F, b^2+a^2=1 →
        (a=0 ∧ b=1) ∨ (a=0 ∧ b= -1) ∨ (a= -1 ∧ b=0) ∨ (a=1 ∧ b=0) := by decide
    rcases tab a b root with h|h|h|h
    all_goals rcases h with ⟨ha,hb⟩; rw [ha] at eqA; rw [hb] at eqB
    all_goals norm_num at eqA eqB
    · refine ⟨1,?_⟩; change (A,B,D)=(X,1,X)
      have eD : D=X := by
        apply mul_left_cancel₀ mon.ne_zero; rw [eqA,eqB] at E; rw [eqA]; linear_combination E
      exact Prod.ext eqA (Prod.ext eqB eD)
    · refine ⟨2,?_⟩; change (A,B,D)=(X,-1,X)
      have eD : D=X := by
        apply mul_left_cancel₀ mon.ne_zero; rw [eqA,eqB] at E; rw [eqA]; linear_combination E
      exact Prod.ext eqA (Prod.ext eqB eD)
    · refine ⟨3,?_⟩; change (A,B,D)=(X-1,0,X+1); have eD : D=X+1 := by
        apply mul_left_cancel₀ mon.ne_zero; rw [eqA,eqB] at E; rw [eqA]; linear_combination E
      simp [eqA,eqB,eD,sub_eq_add_neg]
    · refine ⟨4,?_⟩; change (A,B,D)=(X+1,0,X-1); have eD : D=X-1 := by
        apply mul_left_cancel₀ mon.ne_zero; rw [eqA,eqB] at E; rw [eqA]; linear_combination E
      simp [eqA,eqB,eD]

private def hasVal (q : bilkentTernaryTriple) (t : R) := ∃ x y, bilkentFormValue q x y=t
private lemma transfers {q r : bilkentTernaryTriple} (h : bilkentFormEquiv q r) (t : R) :
    hasVal q t ↔ hasVal r t := by
  obtain ⟨a,b,c,d,det,e⟩ := h
  constructor
  · rintro ⟨x,y,hxy⟩; refine ⟨d*x-b*y,-c*x+a*y,?_⟩; rw [← e]
    rw [show a*(d*x-b*y)+b*(-c*x+a*y)=x by linear_combination x*det,
      show c*(d*x-b*y)+d*(-c*x+a*y)=y by linear_combination y*det,hxy]
  · rintro ⟨x,y,hxy⟩; exact ⟨_,_,(e x y).trans hxy⟩

private lemma noOne (i : Fin 5) (hi : i ≠ 0) : ¬hasVal (bilkentEvenForms i) 1 := by
  rintro ⟨x,y,h⟩
  let t : F := if i.val ≤ 2 then -1 else 1
  have e := congrArg (eval t) h
  have impossible : ∀ (j : Fin 5) (u v : F), j≠0 →
      let p : F := if j.val ≤ 2 then -1 else 1
      (![(1:F),p,p,p-1,p+1] j)*u^2+(![0,1,-1,0,0] j)*u*v +
        (![p^2-1,p,p,p+1,p-1] j)*v^2 ≠ 1 := by decide +kernel
  apply impossible i (x.eval t) (y.eval t) hi
  fin_cases i <;> simpa [bilkentFormValue,bilkentEvenForms,t] using e

private lemma noX (i : Fin 5) (hi : 3 ≤ (i.val : ℕ)) : ¬hasVal (bilkentEvenForms i) X := by
  rintro ⟨x,y,h⟩; have e := congrArg (eval (1:F)) h
  have bad : ∀ v : F, (1+1:F)*v^2 ≠ 1 := by decide
  have cases : i=3 ∨ i=4 := by omega
  rcases cases with rfl|rfl
  · apply bad (y.eval 1); simpa [bilkentEvenForms,bilkentFormValue] using e
  · apply bad (x.eval 1); simpa [bilkentEvenForms,bilkentFormValue] using e

private def family (i : Fin 5) : ℕ := if i=0 then 0 else if i.val<3 then 1 else 2
private lemma iff_family (i j : Fin 5) :
    bilkentFormEquiv (bilkentEvenForms i) (bilkentEvenForms j) ↔
    family i=family j := by
  have h1 (l : Fin 5) : hasVal (bilkentEvenForms l) 1 ↔ l=0 := by
    constructor
    · contrapose!; exact noOne l
    · rintro rfl; exact ⟨1,0,by simp [bilkentEvenForms,bilkentFormValue]⟩
  have xm (l : Fin 5) (hl : l=1 ∨ l=2) : hasVal (bilkentEvenForms l) X := by
    rcases hl with rfl|rfl <;> exact ⟨1,0,by simp [bilkentEvenForms,bilkentFormValue]⟩
  constructor
  · intro eq; have a := transfers eq 1; rw [h1,h1] at a
    have b := transfers eq X
    by_cases h : i=0
    · simp [family,h,a.mp h]
    have hh := mt a.mpr h
    simp only [family,ite_eq_right h,ite_eq_right hh]
    by_cases m : i.val<3 <;> by_cases n : j.val<3 <;> simp only [m,n,ite_true,ite_false]
    · exact False.elim (noX j (by omega) (b.mp (xm i (by fin_cases i <;> simp_all))))
    · exact False.elim (noX i (by omega) (b.mpr (xm j (by fin_cases j <;> simp_all))))
  · intro eq
    by_cases same : i=j
    · subst j; exact ⟨1,0,0,1,by ring,fun _ _ ↦ by simp⟩
    have cases : (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨ (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) := by
      revert eq same; decide +revert
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals exact ⟨0,-1,1,0,by ring,fun x y ↦ by simp [bilkentEvenForms,bilkentFormValue]; ring⟩

private lemma forms_ok (i : Fin 5) : bilkentEvenReduced (bilkentEvenForms i) := by
  have four : (4:R)=1 := by
    simpa only [map_ofNat,map_one] using congrArg (C : F →+* R) (by decide : (4:F)=1)
  have dp : (X+1:R).degree=1 := by simpa only [C_1] using degree_X_add_C (1:F)
  have dm : (X-1:R).degree=1 := by simpa only [C_1] using degree_X_sub_C (1:F)
  have ds : (X^2-1:R).degree=(↑(2:ℕ) : WithBot ℕ) := by
    simpa only [C_1] using degree_X_pow_sub_C (by decide : 0<2) (1:F)
  have mp : (X+1:R).Monic := by simpa only [C_1] using monic_X_add_C (1:F)
  have mm : (X-1:R).Monic := by simpa only [C_1] using monic_X_sub_C (1:F)
  fin_cases i <;> unfold bilkentEvenReduced <;> dsimp [bilkentEvenForms]
  all_goals refine ⟨?_,?_,?_,?_⟩
  all_goals first | exact monic_one | exact monic_X | assumption |
    solve | simp [dp,dm,ds] | (rw [four]; ring1)

/-- **Five reduced forms of even polynomial discriminant lie in three proper-equivalence classes.**
Over $\mathbb F_3[T]$, the reduced forms $Ax^2+Bxy+Dy^2$ with $B^2-4AD=1-T^2$, $A$ monic and $\deg
B<\deg A\le\deg D$ are $(1,0,T^2-1)$, $(T,1,T)$, $(T,-1,T)$, $(T-1,0,T+1)$ and $(T+1,0,T-1)$. Under
proper equivalence the first is alone, and the next two and the last two form the two other classes.

Source: Franz Lemmermeyer, Bilkent *Algebraic Number Theory*, Fall 2006, §6.1, pp. 83–84,
<http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf#page=84>. The even-degree example and
the two pairings are given there; exclusion of any further equivalence is derived here. -/
public theorem even_polynomial_discriminant_orbits :
    (∀ q, bilkentEvenReduced q ↔ ∃ i, q = bilkentEvenForms i) ∧
    Function.Injective bilkentEvenForms ∧
    (∀ i j, bilkentFormEquiv (bilkentEvenForms i) (bilkentEvenForms j) ↔
      (if i=0 then 0 else if i.val<3 then 1 else 2 : ℕ) =
      (if j=0 then 0 else if j.val<3 then 1 else 2 : ℕ)) := by
  refine ⟨fun q ↦ ⟨?_,?_⟩,?_,iff_family⟩
  · rcases q with ⟨A,B,D⟩; exact normal
  · rintro ⟨i,rfl⟩; exact forms_ok i
  · intro i j h
    let code (q : bilkentTernaryTriple) := (q.1.eval 0,q.2.1.eval 0,q.2.2.eval 0,q.1.eval 1)
    let tab : Fin 5 → F × F × F × F := ![(1,0,-1,1),(0,1,0,1),(0,-1,0,1),(-1,0,1,0),(1,0,-1,2)]
    have vals (k : Fin 5) : code (bilkentEvenForms k)=tab k := by
      fin_cases k <;> norm_num [code,bilkentEvenForms,tab]
    have ht : Function.Injective tab := by decide
    apply ht; rw [← vals,← vals,h]

end
end MetaMathlibExt
