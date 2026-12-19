/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reduced polynomial forms for cubic and quintic discriminants

## References

* F. Lemmermeyer, [*Algebraic Number Theory*](http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf),
  14 December 2006, §6.1, pp. 83–87.
-/

namespace MetaMathlibExt
open Polynomial

/-- **Degree-reduced polynomial forms of a specified discriminant.**
For a field $K$ and $D\in K[T]$, take triples $(A,B,C)$ with $A$ monic,
$\deg B<\deg A\le\deg C$ and $B^2-4AC=D$, using $\deg 0=-\infty$. For squarefree $D$,
primitivity is automatic: the square of any common divisor of the coefficients divides $D$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*](http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf),
§6.1, pp. 83–84. The discriminant representative is fixed exactly here. -/
public abbrev ReducedPolynomialForm {K : Type*} [Field K] (D : K[X]) :=
  {q : K[X] × K[X] × K[X] // q.1.Monic ∧ q.2.1.degree < q.1.degree ∧
    q.1.degree ≤ q.2.2.degree ∧ q.2.1^2-4*q.1*q.2.2=D}

/-- **Squarefree discriminant forces a polynomial form to be primitive.**
Let $D$ be squarefree in $K[T]$, with $K$ a field. Every common polynomial divisor of the
three coefficients of a reduced form of discriminant $D$ is a unit of $K[T]$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*](http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf),
§6.1, p. 83. The implication is derived here from the discriminant identity. -/
public theorem reduced_polynomial_form_primitive {K : Type*} [Field K] {D : K[X]}
    (hD : Squarefree D) (q : ReducedPolynomialForm D) (d : K[X])
    (hA : d ∣ q.val.1) (hB : d ∣ q.val.2.1) (hC : d ∣ q.val.2.2) : IsUnit d := by
  obtain ⟨a,ha⟩ := hA; obtain ⟨b,hb⟩ := hB; obtain ⟨c,hc⟩ := hC
  apply hD d; refine ⟨b^2-4*a*c,?_⟩
  rw [← q.property.2.2.2,ha,hb,hc]; ring

private lemma degree_sum {K : Type*} [Field K] (h4 : (4 : K) ≠ 0) {D : K[X]}
    (q : ReducedPolynomialForm D) : q.val.1.natDegree + q.val.2.2.natDegree = D.natDegree := by
  obtain ⟨⟨a,b,c⟩,hm,hb,hc,hd⟩ := q
  change b.degree < a.degree at hb; change a.degree ≤ c.degree at hc
  change b^2-4*a*c=D at hd; change a.natDegree+c.natDegree=D.natDegree
  have hn : a ≠ 0 := hm.ne_zero
  have hcn : c ≠ 0 := zero_le_degree_iff.mp ((zero_le_degree_iff.mpr hn).trans hc)
  have hprod : (4*a*c).natDegree=a.natDegree+c.natDegree := by
    rw [mul_assoc,show (4:K[X])=C (4:K) by rw [map_ofNat],natDegree_C_mul h4,natDegree_mul hn hcn]
  have hpn : 4*a*c ≠ 0 := by
    rw [show (4:K[X])=C (4:K) by rw [map_ofNat]]
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr h4) hn) hcn
  rw [← hd,← hprod]; symm; apply natDegree_eq_of_degree_eq
  apply degree_sub_eq_right_of_degree_lt
  by_cases hbn : b=0
  · rw [hbn,zero_pow (by decide : 2 ≠ 0),degree_zero,degree_eq_natDegree hpn]
    exact WithBot.bot_lt_coe _
  · rw [degree_eq_natDegree (pow_ne_zero _ hbn),degree_eq_natDegree hpn,natDegree_pow,hprod]
    have hl := natDegree_lt_natDegree hbn hb
    have hle := natDegree_le_natDegree hc
    exact_mod_cast (by omega : 2*b.natDegree<a.natDegree+c.natDegree)

private lemma first_bound {K : Type*} [Field K] (h4 : (4 : K) ≠ 0) {D : K[X]}
    (q : ReducedPolynomialForm D) : 2*q.val.1.natDegree ≤ D.natDegree := by
  have ha := q.property.2.2.1
  have hn := q.property.1.ne_zero
  have hc := zero_le_degree_iff.mp ((zero_le_degree_iff.mpr hn).trans ha)
  have hle := natDegree_le_natDegree ha
  have := degree_sum h4 q; omega

private lemma unique_tail {K : Type*} [Field K] (h4 : (4 : K) ≠ 0) {D : K[X]}
    {q r : ReducedPolynomialForm D} (ha : q.val.1 = r.val.1)
    (hb : q.val.2.1 = r.val.2.1) : q = r := by
  obtain ⟨⟨a,b,c⟩,hm,_,_,h⟩ := q; obtain ⟨⟨a',b',c'⟩,_,_,_,h'⟩ := r
  change a=a' at ha; change b=b' at hb; subst a'; subst b'
  change b^2-4*a*c=D at h; change b^2-4*a*c'=D at h'
  have h4' : (4:K[X])≠0 := by simpa only [map_ofNat] using C_ne_zero.mpr h4
  have hc : c=c' :=
    mul_left_cancel₀ (mul_ne_zero h4' hm.ne_zero) (sub_right_injective (b := b^2) (h.trans h'.symm))
  subst c'; rfl

private noncomputable abbrev delta {K : Type*} [Field K] (a b : K) : K[X] := -X^3+C a*X+C b
private abbrev Pts {K : Type*} [Field K] (a b : K) := Option {v : K × K // v.2^2= -v.1^3+a*v.1+b}
private noncomputable def code {K : Type*} [Field K] (h4 : (4 : K) ≠ 0) (a b : K) :
    Pts a b → ReducedPolynomialForm (delta a b)
  | none => ⟨(1,0,C (4:K)⁻¹ * (-delta a b)),monic_one,by simp,by
      rw [degree_one]; apply zero_le_degree_iff.mpr
      apply mul_ne_zero (C_ne_zero.mpr (inv_ne_zero h4))
      apply neg_ne_zero.mpr; intro hh
      have hD : (delta a b).natDegree=3 := by unfold delta; compute_degree!
      simp [hh] at hD,by
      change (0:K[X])^2-4*1*(C (4:K)⁻¹ * (-delta a b))=_
      rw [show (4:K[X])=C (4:K) by rw [map_ofNat]]; simp [← mul_assoc,← C_mul,h4]⟩
  | some ⟨(x,y),h⟩ => ⟨(X-C x,C y,C (4:K)⁻¹ * (X^2+C x*X+C (x^2-a))),monic_X_sub_C _,by
      rw [degree_X_sub_C]; exact lt_of_le_of_lt degree_C_le (by decide),by
      rw [degree_X_sub_C,degree_C_mul (inv_ne_zero h4)]
      have H : (X^2+C x*X+C (x^2-a)).degree=2 := by compute_degree!
      rw [H]; decide,by
      change y^2= -x^3+a*x+b at h
      change C y^2-4*(X-C x)*(C (4:K)⁻¹*(X^2+C x*X+C (x^2-a)))=delta a b
      have H := congrArg (C : K →+* K[X]) h
      simp only [map_pow,map_add,map_neg,map_mul] at H
      have hcoef : (4:K[X])*C (4:K)⁻¹=1 := by
        rw [show (4:K[X])=C (4:K) by rw [map_ofNat],← C_mul,mul_inv_cancel₀ h4,C_1]
      simp only [delta,map_sub,map_pow]
      linear_combination H - (X-C x)*(X^2+C x*X+(C x^2-C a))*hcoef⟩

private lemma code_bij {K : Type*} [Field K] (h4 : (4 : K) ≠ 0) (a b : K) :
    Function.Bijective (code h4 a b) := by
  constructor
  · intro j k h; have ha := congrArg (fun q ↦ q.val.1) h; have hb := congrArg (fun q ↦ q.val.2.1) h
    cases j with
    | none => cases k with
      | none => rfl
      | some k => exfalso; have hh := congrArg natDegree ha; simp [code] at hh
    | some j => cases k with
      | none => exfalso; have hh := congrArg natDegree ha; simp [code] at hh
      | some k => congr 1; apply Subtype.ext; apply Prod.ext
                  · apply C_injective; apply sub_right_injective (b := X); exact ha
                  · exact C_injective hb
  · intro q; obtain ⟨⟨A,B,G⟩,hA,hB,hG,hD⟩ := q
    change B.degree < A.degree at hB; change B^2-4*A*G=delta a b at hD
    have hd : (delta a b).natDegree=3 := by unfold delta; compute_degree!
    let q : ReducedPolynomialForm (delta a b) := ⟨(A,B,G),hA,hB,hG,hD⟩
    have hb := first_bound h4 q; change 2*A.natDegree ≤ _ at hb; rw [hd] at hb
    by_cases h0 : A.natDegree=0
    · obtain rfl := hA.natDegree_eq_zero.mp h0
      have hz : B=0 := by apply degree_eq_bot.mp; simpa using hB
      subst B; exact ⟨none,unique_tail h4 rfl rfl⟩
    · have h1 : A.natDegree=1 := by omega
      let x := -A.coeff 0; let y := B.coeff 0
      have heA : A=X-C x := by simpa [x] using hA.eq_X_add_C h1
      have heB : B=C y := eq_C_of_natDegree_eq_zero (by
        by_cases hz : B=0; · simp [hz]
        have hh := natDegree_lt_natDegree hz hB; omega)
      have h := congrArg (eval x) hD
      rw [heA,heB] at h
      exact ⟨some ⟨(x,y),by simpa [delta] using h⟩,unique_tail h4 heA.symm heB.symm⟩

/-- **Reduced polynomial forms of cubic discriminant correspond to points on the cubic.**
Let $K$ be a field of characteristic other than two and $D=-T^3+aT+b$ squarefree in $K[T]$.
The points of $y^2=D(x)$, together with infinity, are in bijection with the reduced forms of
discriminant $D$. Infinity has $A=1,B=0$; an affine point $(x,y)$ has $A=T-x,B=y$. In both
cases $C$ is determined uniquely by $4AC=B^2-D$. The squarefree hypothesis is the source's
standing assumption. It makes every form here primitive (`reduced_polynomial_form_primitive`),
so these are exactly the source's reduced forms; the bijection itself does not use it.

Source: F. Lemmermeyer, [*Algebraic Number Theory*](http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf),
§6.1, Theorem 6.5, p. 86. -/
public theorem cubic_discriminant_reduced_forms_equiv_points {K : Type*} [Field K]
    (h₂ : (2 : K) ≠ 0) (a b : K) (_hs : Squarefree (-X ^ 3 + C a * X + C b : K[X])) :
    ∃ e : Option {v : K × K // v.2^2= -v.1^3+a*v.1+b} ≃ ReducedPolynomialForm (-X^3+C a*X+C b),
      (e none).val.1=1 ∧ (e none).val.2.1=0 ∧ ∀ v, (e (some v)).val.1=X-C v.val.1 ∧
        (e (some v)).val.2.1=C v.val.2 := by
  have h4 : (4 : K) ≠ 0 := by rw [show (4:K)=2*2 by norm_num]; exact mul_ne_zero h₂ h₂
  exact ⟨Equiv.ofBijective _ (code_bij h4 a b),rfl,rfl,fun _ ↦ ⟨rfl,rfl⟩⟩


/-- **Six reduced forms of cubic discriminant over the field with five elements.**
Over $\mathbb F_5[T]$ there are six reduced forms of discriminant $1-T^3$, and the affine points
$(x,y)$ of $y^2=1-x^3$ over $\mathbb F_5$ are $(0,\pm1),(1,0),(3,\pm2)$. By
`cubic_discriminant_reduced_forms_equiv_points` (with $a=0$, $b=1$) these points correspond to
the forms other than the principal one, with $A=T-x$, $B=y$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*](http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf),
§6.1, example on p. 86. -/
public theorem cubic_five_six_reduced_forms :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    Nat.card (ReducedPolynomialForm (K := ZMod 5) (1-X^3 : (ZMod 5)[X]))=6 ∧
      ∀ x y : ZMod 5, y^2=1-x^3 ↔ (x=0 ∧ (y=1 ∨ y= -1)) ∨ (x=1 ∧ y=0) ∨ (x=3 ∧ (y=2 ∨ y= -2)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have e := Equiv.ofBijective _ (code_bij (K := ZMod 5) (by decide) 0 1)
  have D : delta (0:ZMod 5) 1=1-X^3 := by simp [delta]; ring
  refine ⟨?_,by decide +kernel⟩; rw [← D,← Nat.card_congr e,Finite.card_option]
  rw [Nat.card_eq_fintype_card]; decide +kernel

private abbrev F := ZMod 3
private noncomputable abbrev D₅ : F[X] := 1-X^5
private noncomputable def row : Fin 10 → F[X] × F[X] × F[X] :=
  ![(1,0,X^5-1),(X,1,X^4),
    (X,-1,X^4),(X-1,0,X^4+X^3+X^2+X+1),
    (X^2,1,X^3),(X^2,-1,X^3),
    (X^2-X,X-1,X^3+X^2+X-1),(X^2-X,-X+1,X^3+X^2+X-1),
    (X^2-X-1,X,X^3+X^2-X+1),(X^2-X-1,-X,X^3+X^2-X+1)]
private lemma three_zero : (3:F[X])=0 := by
  have h : (3:F)=0 := by decide
  simpa only [map_ofNat,map_zero] using congrArg (C : F →+* F[X]) h
private lemma row_good (i : Fin 10) : (row i).1.Monic ∧ (row i).2.1.degree < (row i).1.degree ∧
    (row i).1.degree ≤ (row i).2.2.degree ∧ (row i).2.1^2-4*(row i).1*(row i).2.2=D₅ := by
  fin_cases i <;> dsimp [row,D₅]
  · refine ⟨by monicity!,?_,?_,?_⟩
    · simp
    · have ha : (1 : F[X]).degree=0 := by compute_degree!
      have hc : (X^5-1 : F[X]).degree=5 := by compute_degree!
      rw [ha,hc]; decide
    · linear_combination (-X^5+1)*three_zero
  · refine ⟨by monicity!,?_,?_,?_⟩
    · have ha : (X : F[X]).degree=1 := by compute_degree!
      have hb : (1 : F[X]).degree=0 := by compute_degree!
      rw [ha,hb]; decide
    · have ha : (X : F[X]).degree=1 := by compute_degree!
      have hc : (X^4 : F[X]).degree=4 := by compute_degree!
      rw [ha,hc]; decide
    · linear_combination (-X^5)*three_zero
  · refine ⟨by monicity!,?_,?_,?_⟩
    · have ha : (X : F[X]).degree=1 := by compute_degree!
      have hb : (-1 : F[X]).degree=0 := by compute_degree!
      rw [ha,hb]; decide
    · have ha : (X : F[X]).degree=1 := by compute_degree!
      have hc : (X^4 : F[X]).degree=4 := by compute_degree!
      rw [ha,hc]; decide
    · linear_combination (-X^5)*three_zero
  · refine ⟨by monicity!,?_,?_,?_⟩
    · rw [show (X-1 : F[X]).degree=1 by compute_degree!]; decide
    · have ha : (X-1 : F[X]).degree=1 := by compute_degree!
      have hc : (X^4+X^3+X^2+X+1 : F[X]).degree=4 := by compute_degree!
      rw [ha,hc]; decide
    · linear_combination (-X^5+1)*three_zero
  · refine ⟨by monicity!,?_,?_,?_⟩
    · have ha : (X^2 : F[X]).degree=2 := by compute_degree!
      have hb : (1 : F[X]).degree=0 := by compute_degree!
      rw [ha,hb]; decide
    · have ha : (X^2 : F[X]).degree=2 := by compute_degree!
      have hc : (X^3 : F[X]).degree=3 := by compute_degree!
      rw [ha,hc]; decide
    · linear_combination (-X^5)*three_zero
  · refine ⟨by monicity!,?_,?_,?_⟩
    · have ha : (X^2 : F[X]).degree=2 := by compute_degree!
      have hb : (-1 : F[X]).degree=0 := by compute_degree!
      rw [ha,hb]; decide
    · have ha : (X^2 : F[X]).degree=2 := by compute_degree!
      have hc : (X^3 : F[X]).degree=3 := by compute_degree!
      rw [ha,hc]; decide
    · linear_combination (-X^5)*three_zero
  · refine ⟨by monicity!,?_,?_,?_⟩
    · have ha : (X^2-X : F[X]).degree=2 := by compute_degree!
      have hb : (X-1 : F[X]).degree=1 := by compute_degree!
      rw [ha,hb]; decide
    · have ha : (X^2-X : F[X]).degree=2 := by compute_degree!
      have hc : (X^3+X^2+X-1 : F[X]).degree=3 := by compute_degree!
      rw [ha,hc]; decide
    · linear_combination (-X^5+3*X^2-2*X)*three_zero
  · refine ⟨by monicity!,?_,?_,?_⟩
    · have ha : (X^2-X : F[X]).degree=2 := by compute_degree!
      have hb : (-X+1 : F[X]).degree=1 := by compute_degree!
      rw [ha,hb]; decide
    · have ha : (X^2-X : F[X]).degree=2 := by compute_degree!
      have hc : (X^3+X^2+X-1 : F[X]).degree=3 := by compute_degree!
      rw [ha,hc]; decide
    · linear_combination (-X^5+3*X^2-2*X)*three_zero
  · refine ⟨by monicity!,?_,?_,?_⟩
    · have ha : (X^2-X-1 : F[X]).degree=2 := by compute_degree!
      have hb : (X : F[X]).degree=1 := by compute_degree!
      rw [ha,hb]; decide
    · have ha : (X^2-X-1 : F[X]).degree=2 := by compute_degree!
      have hc : (X^3+X^2-X+1 : F[X]).degree=3 := by compute_degree!
      rw [ha,hc]; decide
    · linear_combination (-X^5+4*X^3-X^2+1)*three_zero
  · refine ⟨by monicity!,?_,?_,?_⟩
    · have ha : (X^2-X-1 : F[X]).degree=2 := by compute_degree!
      have hb : (-X : F[X]).degree=1 := by compute_degree!
      rw [ha,hb]; decide
    · have ha : (X^2-X-1 : F[X]).degree=2 := by compute_degree!
      have hc : (X^3+X^2-X+1 : F[X]).degree=3 := by compute_degree!
      rw [ha,hc]; decide
    · linear_combination (-X^5+4*X^3-X^2+1)*three_zero
private noncomputable def make (i : Fin 10) : ReducedPolynomialForm D₅ := ⟨row i,row_good i⟩
private lemma make_inj : Function.Injective make := by
  let sig (q : ReducedPolynomialForm D₅) :=
    (q.val.1.eval 0,q.val.1.eval 1,q.val.1.eval (-1),q.val.2.1.eval 0,q.val.2.1.eval 1)
  let data : Fin 10 → F × F × F × F × F :=
    ![(1,1,1,0,0),(0,1,2,1,1),(0,1,2,2,2),(2,0,1,0,0),
    (0,1,1,1,1),(0,1,1,2,2),(0,0,2,2,0),(0,0,2,1,0),
    (2,2,1,0,1),(2,2,1,0,2)]
  have hs (i : Fin 10) : sig (make i)=data i := by
    fin_cases i <;> norm_num [sig,make,data,row] <;> decide +kernel
  intro i j h; have he := congrArg sig h; rw [hs,hs] at he
  exact (show ∀ k l : Fin 10, data k = data l → k=l by decide +kernel) i j he

set_option synthInstance.maxSize 1024 in
private lemma make_sur : Function.Surjective make := by
  rintro ⟨⟨A,B,G⟩,hm,hb,hg,hΔ⟩
  let q : ReducedPolynomialForm D₅ := ⟨(A,B,G),hm,hb,hg,hΔ⟩
  have hd : D₅.natDegree=5 := by dsimp [D₅]; compute_degree!
  have h4 : (4:F) ≠ 0 := by decide
  have hu := first_bound h4 q; change 2*A.natDegree ≤ _ at hu; rw [hd] at hu
  change B.degree < A.degree at hb; change B^2-4*A*G=D₅ at hΔ
  by_cases h0 : A.natDegree=0
  · obtain rfl := hm.natDegree_eq_zero.mp h0
    obtain rfl : B=0 := degree_eq_bot.mp (by simpa using hb)
    exact ⟨0,unique_tail h4 rfl rfl⟩
  by_cases h1 : A.natDegree=1
  · let x := -A.coeff 0; let y := B.coeff 0
    have ha : A=X-C x := by simpa [x] using hm.eq_X_add_C h1
    have hB : B=C y := eq_C_of_natDegree_eq_zero (by
      by_cases hz : B=0; · simp [hz]
      have := natDegree_lt_natDegree hz hb; omega)
    have HE := congrArg (eval x) hΔ; rw [ha,hB] at HE
    have H : y^2=1-x^5 := by simpa [D₅] using HE
    have cases₁ : ∀ x y : F, y^2=1-x^5 → ((x=0 ∧ y=1) ∨ (x=0 ∧ y= -1) ∨ (x=1 ∧ y=0)) := by decide
    rcases cases₁ x y H with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩
    · refine ⟨1,unique_tail h4 ?_ ?_⟩ <;> simp [make,row,ha,hB,hx,hy]
    · refine ⟨2,unique_tail h4 ?_ ?_⟩ <;> simp [make,row,ha,hB,hx,hy]
    · refine ⟨3,unique_tail h4 ?_ ?_⟩ <;> simp [make,row,ha,hB,hx,hy]
  · have h2 : A.natDegree=2 := by omega
    let r := A.coeff 1; let s := A.coeff 0; let u := B.coeff 1; let v := B.coeff 0
    have ha : A=X^2+C r*X+C s := by
      nth_rw 1 [A.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
      have hl : A.coeff 2=1 := h2 ▸ hm.coeff_natDegree
      simp [Finset.sum_range_succ,hl,r,s]; ring
    have hB : B=C u*X+C v := eq_X_add_C_of_natDegree_le_one (by
      by_cases hz : B=0; · simp [hz]
      have := natDegree_lt_natDegree hz hb; omega)
    let Z := QuadraticAlgebra F (-s) (-r); let w : Z := QuadraticAlgebra.omega
    have hz : aeval w A=0 := by
      rw [ha]; simp only [map_add,map_pow,map_mul,aeval_C,aeval_X]
      rw [sq,QuadraticAlgebra.omega_mul_omega_eq_add]; simp [Algebra.smul_def]; ring
    have HE := congrArg (aeval w) hΔ
    rw [hB] at HE
    simp only [D₅,map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,aeval_X,hz,aeval_C] at HE
    simp only [mul_zero,zero_mul,sub_zero] at HE
    let valid (r s u v : F) := let Z := QuadraticAlgebra F (-s) (-r)
      let w : Z := QuadraticAlgebra.omega
      (algebraMap F Z u*w+algebraMap F Z v)^2=1-w^5
    have H : ∀ r s u v : F, valid r s u v →
      (r=0 ∧ s=0 ∧ u=0 ∧ v=1) ∨
      (r=0 ∧ s=0 ∧ u=0 ∧ v=-1) ∨
      (r=-1 ∧ s=0 ∧ u=1 ∧ v=-1) ∨
      (r=-1 ∧ s=0 ∧ u=-1 ∧ v=1) ∨
      (r=-1 ∧ s=-1 ∧ u=1 ∧ v=0) ∨
      (r=-1 ∧ s=-1 ∧ u=-1 ∧ v=0) := by
      dsimp only [valid]; decide +kernel
    rcases H r s u v HE with
      ⟨hr,hs,hu,hv⟩|⟨hr,hs,hu,hv⟩|⟨hr,hs,hu,hv⟩|⟨hr,hs,hu,hv⟩|⟨hr,hs,hu,hv⟩|⟨hr,hs,hu,hv⟩
    · refine ⟨4,unique_tail h4 ?_ ?_⟩ <;> simp [make,row,ha,hB,hr,hs,hu,hv]
    · refine ⟨5,unique_tail h4 ?_ ?_⟩ <;> simp [make,row,ha,hB,hr,hs,hu,hv]
    · refine ⟨6,unique_tail h4 ?_ ?_⟩ <;> simp [make,row,ha,hB,hr,hs,hu,hv] <;> ring
    · refine ⟨7,unique_tail h4 ?_ ?_⟩ <;> simp [make,row,ha,hB,hr,hs,hu,hv]; ring
    · refine ⟨8,unique_tail h4 ?_ ?_⟩ <;> simp [make,row,ha,hB,hr,hs,hu,hv]; ring
    · refine ⟨9,unique_tail h4 ?_ ?_⟩ <;> simp [make,row,ha,hB,hr,hs,hu,hv]; ring

/-- **Ten reduced polynomial forms of quintic discriminant over the field with three elements.**
Over $\mathbb F_3[T]$ the discriminant $1-T^5$ admits precisely ten reduced forms $(A,B,C)$.
The leading polynomials $A$ have degrees zero, one and two with frequencies one, three and six.
In degree two the pairs $(A,B)$ are $(T^2,\pm1)$, $(T^2-T,\pm(T-1))$ and
$(T^2-T-1,\pm T)$; the discriminant determines $C$ uniquely.

Source: F. Lemmermeyer, [*Algebraic Number Theory*](http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf),
§6.1, example on p. 87. The explicit indexing by ten elements is derived here. -/
public theorem quintic_discriminant_f3_ten_reduced_forms :
    ∃ e : Fin 10 ≃ ReducedPolynomialForm (K := ZMod 3) (1-X^5),
      ∀ i, ((e i).val.1,(e i).val.2.1) =
        (![(1,0),(X,1),(X,-1),(X-1,0),
    (X^2,1),(X^2,-1),(X^2-X,X-1),(X^2-X,-X+1),
    (X^2-X-1,X),(X^2-X-1,-X)]) i := by
  exact ⟨Equiv.ofBijective make ⟨make_inj,make_sur⟩,fun i ↦ by fin_cases i <;> rfl⟩

end MetaMathlibExt
