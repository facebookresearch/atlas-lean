/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R]

/-- The cubic in the middle vertex of a chain of two level-two correspondences. -/
public def sutherlandTwoEquation (x : R) : Cubic R :=
  ⟨1, -x^2+1488*x-162000,1488*x^2+40773375*x+8748000000,
    x^3-162000*x^2+8748000000*x-157464000000000⟩

-- The norm of c+bZ+aZ² in R[Z]/(Z³+AZ²+BZ+C), from its multiplication matrix.
private def quadNorm (A B C a b c : R) : R :=
  let e := a*A-b
  c*((c-a*B)*(c-a*B+e*A)+e*(e*B-a*C)) +
    a*C*(b*(c-a*B+e*A)-a*(e*B-a*C)) + e*C*(-b*e-a*(c-a*B))

private lemma norm_split (u v w a b c : R) :
    quadNorm (-(u+v+w)) (u*v+u*w+v*w) (-(u*v*w)) a b c =
      (a*u^2+b*u+c)*(a*v^2+b*v+c)*(a*w^2+b*w+c) := by unfold quadNorm; ring

/-- **An explicit polynomial built from the level-two cubic.** The norm, from the cubic algebra
of `sutherlandTwoEquation x` in $Z$, of the quadratic
$(1488-y-x)Z^2+(1488(x+y)+40773375)Z+(y^2+xy+x^2-162000(x+y)+8748000000)$, computed from its
multiplication matrix. -/
public def sutherlandCyclicFour (x y : R) : R :=
  let f := sutherlandTwoEquation x
  quadNorm f.b f.c f.d (1488-y-x) (1488*(x+y)+40773375)
    (y^2+x*y+x^2-162000*(x+y)+8748000000)

/-- The divided difference in the last vertex, before taking the norm. -/
public def cyclicFourStep (x y : R) : R[X] :=
  C (1488-y-x)*X^2+C (1488*(x+y)+40773375)*X+C (y^2+x*y+x^2-162000*(x+y)+8748000000)

private theorem divided (x y z : R) :
    (sutherlandTwoEquation y).toPoly.eval z - (sutherlandTwoEquation x).toPoly.eval z =
      (y-x)*(cyclicFourStep x y).eval z := by
  simp [sutherlandTwoEquation,cyclicFourStep,Cubic.toPoly]; ring

private lemma residual {K : Type*} [Field K] [IsAlgClosed K] (x y : K) :
    (sutherlandTwoEquation x).toPoly.resultant (sutherlandTwoEquation y).toPoly =
      (y-x)^3*sutherlandCyclicFour x y ∧
    (sutherlandTwoEquation x).toPoly.resultant (cyclicFourStep x y) 3 2 =
      sutherlandCyclicFour x y := by
  classical
  let f := sutherlandTwoEquation x
  let g := (sutherlandTwoEquation y).toPoly
  have one : f.a = 1 := rfl
  have ha : f.a≠0 := one ▸ one_ne_zero
  have split := IsAlgClosed.splits f.toPoly
  have deg := Cubic.natDegree_of_a_ne_zero ha
  have lc := (Cubic.leadingCoeff_of_a_ne_zero ha).trans one
  obtain ⟨u,v,w,hr⟩ := Multiset.card_eq_three.mp (deg ▸ split.natDegree_eq_card_roots.symm)
  have hr' : (Cubic.map (RingHom.id K) f).roots = {u,v,w} := by
    change (Cubic.map (RingHom.id K) f).toPoly.roots = _
    simpa only [Cubic.map_toPoly,Polynomial.map_id] using hr
  have b := Cubic.b_eq_three_roots ha hr'
  have c := Cubic.c_eq_three_roots ha hr'
  have d := Cubic.d_eq_three_roots ha hr'
  simp only [RingHom.id_apply,one,one_mul] at b c d
  have norm : sutherlandCyclicFour x y = (cyclicFourStep x y).eval u * (cyclicFourStep x y).eval v *
      (cyclicFourStep x y).eval w := by
    change quadNorm f.b f.c f.d _ _ _ = _
    rw [b,c,d,norm_split]; simp [cyclicFourStep]
  have dg : (cyclicFourStep x y).natDegree ≤ 2 := by unfold cyclicFourStep; compute_degree
  have r (z : K) (hz : z∈({u,v,w} : Multiset K)) : g.eval z =
    (y-x)*(cyclicFourStep x y).eval z := by
    have hz' : z∈f.toPoly.roots := hr ▸ hz
    have hz0 := (Polynomial.mem_roots (Cubic.ne_zero_of_a_ne_zero ha)).mp hz'
    simpa only [g,show (sutherlandTwoEquation x).toPoly.eval z = 0 from hz0,sub_zero]
      using divided x y z
  change f.toPoly.resultant g = _ ∧ f.toPoly.resultant _ 3 2 = _
  constructor
  · rw [resultant_eq_prod_eval _ _ _ le_rfl split,lc,one_pow,one_mul,hr,norm]
    simp only [Multiset.map_cons,Multiset.map_singleton,Multiset.prod_cons,
      Multiset.prod_singleton,Multiset.insert_eq_cons]
    rw [r u (by simp),r v (by simp),r w (by simp)]; ring
  · rw [← deg,resultant_eq_prod_eval _ _ _ dg split,lc,one_pow,one_mul,hr,norm]
    simp [mul_assoc]

private abbrev M : ℤ[X] :=
  (X-287496)*(X+3375)^2*(X-54000)^2*(X^2+191025*X-121287375)^2

/-- **The explicit polynomial `sutherlandCyclicFour` on the diagonal has content two.**
For each nonzero point of order two in the rank-two level-four module, its four halves
form two distinct opposite pairs. The divided difference remains valid on the
diagonal. Here the level-two relation is $\Phi_2(x,Z)=Z^3+(-x^2+1488x-162000)Z^2$
$+(1488x^2+40773375x+8748000000)Z$ $+x^3-162000x^2+8748000000x-157464000000000$, and
$\mathrm{Res}_Z(\Phi_2(x,Z),\Phi_2(y,Z))=(y-x)^3\Psi(x,y)$ over algebraically closed fields, with
$\Psi$ = `sutherlandCyclicFour`.

Source: Andrew Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2017, Lecture 21,
Example 21.8, p. 3 and Remark 21.10, p. 6,
<https://math.mit.edu/classes/18.783/2017/LectureNotes21.pdf#page=6>. The level-two cubic
and the square-level nonprimitivity are stated there; the level-four factors are derived. -/
public theorem cyclic_four_modular_diagonal {K : Type*} [Field K] [IsAlgClosed K] :
    (∀ T : ZMod 4 × ZMod 4, T ≠ 0 → 2 • T = 0 →
      ∃ P Q : ZMod 4 × ZMod 4, 2 • P = T ∧ 2 • Q = T ∧ Q ≠ P ∧ Q ≠ -P ∧
        ∀ U : ZMod 4 × ZMod 4, 2 • U = T ↔ U = P ∨ U = -P ∨ U = Q ∨ U = -Q) ∧
    (∀ x y : K, (sutherlandTwoEquation x).toPoly.resultant (sutherlandTwoEquation y).toPoly =
      (y-x)^3*sutherlandCyclicFour x y) ∧
    (∀ x : K, (sutherlandTwoEquation x).toPoly.resultant (cyclicFourStep x x) 3 2 =
      sutherlandCyclicFour x x) ∧
    sutherlandCyclicFour (X : ℤ[X]) X =
      -2*(X-287496)*(X+3375)^2*(X-54000)^2*(X^2+191025*X-121287375)^2 ∧
    (sutherlandCyclicFour (X : ℤ[X]) X).content = 2 := by
  have h : sutherlandCyclicFour (X : ℤ[X]) X = C (-2)*M := by
    unfold sutherlandCyclicFour quadNorm sutherlandTwoEquation M
    simp only [map_neg,map_ofNat]; ring
  refine ⟨by decide +kernel,fun x y ↦ (residual x y).1,fun x ↦ (residual x x).2,?_,?_⟩
  · rw [h]; simp only [map_neg,map_ofNat]; unfold M; ring
  · have hm : M.Monic := by unfold M; monicity <;> decide
    rw [h,content_C_mul,hm.isPrimitive.content_eq_one,mul_one]; decide

end
end MetaMathlibExt
