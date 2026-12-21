/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open WeierstrassCurve
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K]

/-- The short Weierstrass model used for the homogeneous abscissa charts. -/
public def chartCubic (a b : K) : WeierstrassCurve K := ⟨0,0,0,a,b⟩

/-- Normalized coordinates on the projective line, with a point at infinity. -/
public def chartRatio (u v : K) : Option K := if v=0 then none else some (u/v)

private def reading {W : WeierstrassCurve K} : W.toAffine.Point → Option K
  | .zero => none
  | .some x _ _ => some x

/-- The global projective abscissa, through the canonical projective/affine identification. -/
public def sutherlandAbscissa {W : WeierstrassCurve K} (P : W.toProjective.Point) : Option K :=
  reading P.toAffineLift

omit [DecidableEq K] in
private lemma ratio_fib {W : WeierstrassCurve K} (P Q : W.toProjective.Point) :
    sutherlandAbscissa P=sutherlandAbscissa Q ↔ P=Q ∨ P= -Q := by
  classical
  let e := Projective.Point.toAffineAddEquiv W
  have resp (p q : W.toAffine.Point) : reading p=reading q ↔ p=q ∨ p= -q := by
    cases p <;> cases q
    · simp [reading]
    · simp [reading,Affine.Point.neg_some]
    · simp [reading,Affine.Point.neg_def,Affine.Point.neg]
    · simpa only [reading,Option.some.injEq] using Affine.Point.X_eq_iff
  change reading (e P)=reading (e Q) ↔ _
  rw [resp,← map_neg,e.injective.eq_iff,e.injective.eq_iff]

private lemma charts (a b : K) (p : Fin 3 → K) (hp : (chartCubic a b).toProjective.Nonsingular p) :
    let X := p 0; let Y := p 1; let Z := p 2
    let v := Y^2-a*X*Z-b*Z^2
    let P : (chartCubic a b).toProjective.Point := ⟨(Projective.nonsingularLift_iff p).mpr hp⟩
    ((X=0 ∧ Z=0) ↔ Z=0) ∧ ((v=0 ∧ X^2=0) ↔ X=0 ∧ Z≠0) ∧
    (Z≠0 → sutherlandAbscissa P=chartRatio X Z) ∧
    (¬(v=0 ∧ X^2=0) → sutherlandAbscissa P=chartRatio v (X^2)) := by
  dsimp only
  have eqn := (Projective.equation_iff p).mp hp.1
  simp only [chartCubic,zero_mul,add_zero] at eqn
  have he : (p 1^2-a*p 0*p 2-b*p 2^2)*p 2=p 0^3 := by linear_combination eqn
  by_cases hz : p 2=0
  · have hx := Projective.X_eq_zero_of_Z_eq_zero hp.1 hz
    have hy := Projective.Y_ne_zero_of_Z_eq_zero hp hz
    simp [sutherlandAbscissa,Projective.Point.toAffineLift_of_Z_eq_zero _ hz,reading,
      chartRatio,hz,hx,hy]
  · rw [sutherlandAbscissa,Projective.Point.toAffineLift_of_Z_ne_zero hz]
    simp only [reading]
    by_cases hx : p 0=0
    · have hv := (mul_eq_zero.mp (by simpa only [hx,zero_pow (by decide : 3≠0)] using he) :
          p 1^2-a*0*p 2-b*p 2^2=0 ∨ p 2=0).resolve_right hz
      have v : p 1^2-b*p 2^2=0 := by simpa using hv
      simp [chartRatio,hx,hz,v]
    · have eq := (div_eq_div_iff hz (pow_ne_zero 2 hx)).mpr
          (by linear_combination -he : p 0*p 0^2=(p 1^2-a*p 0*p 2-b*p 2^2)*p 2)
      simp [chartRatio,hz,hx,eq]

omit [DecidableEq K] in
private lemma geom_hits (a b : K) [IsAlgClosed K] [(chartCubic a b).IsElliptic] :
    Function.Surjective (sutherlandAbscissa (W := chartCubic a b)) := by
  classical
  rintro (_ | x)
  · exact ⟨0,by rw [sutherlandAbscissa,Projective.Point.toAffineLift_zero]; rfl⟩
  · obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+a*x+b) (by decide : 0<2)
    have h : (chartCubic a b).toAffine.Nonsingular x y := Affine.equation_iff_nonsingular.mp
      (by simpa [Affine.equation_iff,chartCubic] using hy)
    have hh := ((chartCubic a b).toProjective.nonsingularLift_some x y).mpr h
    exact ⟨⟨hh⟩,by rw [sutherlandAbscissa,Projective.Point.toAffineLift_some hh]; rfl⟩

omit [DecidableEq K] in
private lemma branch (a b : K) [NeZero (2 : K)] (P : (chartCubic a b).toProjective.Point) :
    P= -P ↔ (sutherlandAbscissa P).elim True (fun x ↦ x^3+a*x+b=0) := by
  classical
  let e := Projective.Point.toAffineAddEquiv (chartCubic a b)
  rw [← e.injective.eq_iff,map_neg]
  change e P= -(e P) ↔ (reading (e P)).elim _ _
  cases e P with
  | zero => exact ⟨fun _ ↦ trivial,fun _ ↦ rfl⟩
  | some x y hy =>
    have eqn := (Affine.equation_iff x y).mp hy.1
    simp only [chartCubic,zero_mul,add_zero] at eqn
    change (Affine.Point.some x y hy = Affine.Point.some x _ _) ↔ x^3+a*x+b=0
    rw [Affine.Point.some.injEq]
    simp only [true_and,Affine.negY,chartCubic,zero_mul,sub_zero]
    constructor
    · intro h; have hz : 2*y=0 := by linear_combination h
      rw [(mul_eq_zero.mp hz).resolve_left (NeZero.ne (2 : K))] at eqn; simpa using eqn.symm
    · intro h; have hz : y^2=0 := eqn.trans h
      have : y=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp hz
      simp [this]

/-- **Two homogeneous charts for the abscissa and its geometric fibers modulo negation.**
Points of $\mathbb P^1$ are written as affine values or $\infty$.
The two base loci are disjoint. A fiber consists of a point and its negative; it is a
singleton exactly over infinity or a root of the smooth cubic. That two affine points share an
abscissa exactly when they are equal or opposite is taken as known.

Source: Andrew Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2017, Lecture 24,
Example 24.1, p. 1; Example 24.8, p. 3, and the discussion of the degree of $x$ after it,
pp. 3–4, <https://math.mit.edu/classes/18.783/2017/LectureNotes24.pdf#page=1>. The two
homogeneous pairs and their values are given in Example 24.1, and the fibers of $x$ are
discussed after Example 24.8. -/
public theorem projective_abscissa_two_charts (a b : K) [NeZero (2 : K)] [IsAlgClosed K]
    [(chartCubic a b).IsElliptic] :
    (∀ p : Fin 3 → K, ∀ hp : (chartCubic a b).toProjective.Nonsingular p,
      let X := p 0; let Y := p 1; let Z := p 2; let v := Y^2-a*X*Z-b*Z^2
      let P : (chartCubic a b).toProjective.Point := ⟨(Projective.nonsingularLift_iff p).mpr hp⟩
      ((X=0 ∧ Z=0) ↔ Z=0) ∧ ((v=0 ∧ X^2=0) ↔ X=0 ∧ Z≠0) ∧
      (Z≠0 → sutherlandAbscissa P=chartRatio X Z) ∧
      (¬(v=0 ∧ X^2=0) → sutherlandAbscissa P=chartRatio v (X^2))) ∧
    Function.Surjective (sutherlandAbscissa (W := chartCubic a b)) ∧
    (∀ P Q : (chartCubic a b).toProjective.Point,
      sutherlandAbscissa P=sutherlandAbscissa Q ↔ P=Q ∨ P= -Q) ∧
    (∀ P : (chartCubic a b).toProjective.Point,
      P= -P ↔ (sutherlandAbscissa P).elim True (fun x ↦ x^3+a*x+b=0)) :=
  ⟨charts a b,geom_hits a b,ratio_fib,branch a b⟩

end
end MetaMathlibExt
