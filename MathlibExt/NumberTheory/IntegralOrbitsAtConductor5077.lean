/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

namespace MetaMathlibExt
namespace Integral5077
open WeierstrassCurve.Affine
/-- The minimal Weierstrass equation y²+y=x³−7x+6. -/
public def E : WeierstrassCurve.Affine ℚ := ⟨0,0,1,-7,6⟩
private instance good : E.IsElliptic := (WeierstrassCurve.isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by decide +kernel))
private def mk (x y : ℚ) (h : y ^ 2 + y = x ^ 3 - 7 * x + 6) : E.Point :=
  Point.some x y (equation_iff_nonsingular.mp ((equation_iff ..).mpr (by dsimp [E]; linarith)))
/-- The first generator. -/
public def A := mk 0 2 (by decide +kernel)
/-- The second generator. -/
public def B := mk 1 0 (by decide +kernel)
/-- The third generator. -/
public def C := mk 2 0 (by decide +kernel)
public abbrev Coeff := ℤ×ℤ×ℤ
/-- The rational point at an integer combination of the three generators. -/
public def point (v : Coeff) := v.1 • A+v.2.1 • B+v.2.2 • C
/-- Affine integral coordinates; infinity has no affine coordinates. -/
public def integral : E.Point→Option (ℤ×ℤ)
  | .zero => none
  | .some x y _ => if x.den=1 ∧ y.den=1 then some (x.num,y.num) else none
/-- A finite coefficient cube, including negative multiples and the origin. -/
public def cube : Finset Coeff := (Finset.Icc (-3) 3).product ((Finset.Icc (-3) 3).product
    (Finset.Icc (-3) 3))
/-- A short combination witnessing one sign at each abscissa. -/
public def reps : List (Coeff×(ℤ×ℤ)) := [
  ((0,1,1),(-3,-1)),
  ((0,1,-1),(-2,-4)),
  ((1,0,1),(-1,-4)),
  ((1,0,0),(0,2)),
  ((0,1,0),(1,0)),
  ((0,0,1),(2,0)),
  ((1,1,0),(3,3)),
  ((1,1,1),(4,-7)),
  ((1,-1,0),(8,21)),
  ((1,1,-1),(11,-36)),
  ((0,2,0),(14,51)),
  ((0,0,2),(21,-96)),
  ((2,0,1),(37,-225)),
  ((1,-1,2),(52,374)),
  ((2,2,1),(93,896)),
  ((2,0,-1),(342,6324)),
  ((0,2,2),(406,8180)),
  ((1,3,-1),(816,-23310))]
/-- The other point above the same abscissa on this model. -/
public def inverse (z : ℤ × ℤ) : ℤ×ℤ := (z.1, -1 - z.2)
/-- The affine integral image of the coefficient cube. -/
public def image := cube.biUnion (fun v => (integral (point v)).toFinset)
private lemma witness : ∀ r∈reps,r.1∈cube ∧ integral (point r.1)=some r.2 := by decide +kernel
private def inList (v : Coeff) := (reps.map Prod.fst).contains v ||
    (reps.map Prod.fst).contains (-v)
private lemma exactCodes : ∀ v∈cube,(integral (point v)).isSome=inList v := by decide +kernel
private lemma opposite : ∀ r∈reps,-r.1∈cube ∧ integral (point (-r.1))=some (inverse r.2) := by
  decide +kernel
private lemma census : image=(reps.map Prod.snd).toFinset ∪ ((reps.map Prod.snd).map
    inverse).toFinset := by
  ext z; simp only [image,Finset.mem_biUnion,Option.mem_toFinset,List.mem_toFinset,
    List.mem_map,Finset.mem_union]
  constructor
  · rintro ⟨v,hv,eq⟩; have yes := exactCodes v hv; rw [eq] at yes
    have either : v∈reps.map Prod.fst ∨ -v∈reps.map Prod.fst := by simpa [inList] using yes.symm
    rcases either with l|l
    · obtain ⟨r,hr,er⟩ := List.mem_map.mp l; change integral (point v)=some z at eq
      rw [←er,(witness r hr).2] at eq; exact Or.inl ⟨r,hr,Option.some.inj eq⟩
    · obtain ⟨r,hr,er⟩ := List.mem_map.mp l; have hm := (opposite r hr).2
      change integral (point v)=some z at eq; rw [er,neg_neg,eq] at hm
      exact Or.inr ⟨r.2,⟨r,hr,rfl⟩,(Option.some.inj hm).symm⟩
  · rintro (⟨r,h,eq⟩|⟨w,⟨r,h,rfl⟩,rfl⟩)
    · exact ⟨r.1,(witness r h).1,eq ▸ (witness r h).2⟩
    · exact ⟨-r.1,(opposite r h).1,(opposite r h).2⟩
end Integral5077
open Integral5077

/-- **Thirty-six integral points from three generators at conductor 5077.**
On E: y²+y=x³−7x+6 put A=(0,2), B=(1,0), C=(2,0). Inside the coefficient cube
−3≤i,j,k≤3, exactly 36 distinct affine points iA+jB+kC have integral coordinates. Their
abscissas are −3,−2,−1,0,1,2,3,4,8,11,14,21,37,52,93,342,406,816. Above each abscissa
the two ordinates are y and −1−y. For example A+3B−C=(816,−23310), and its negative is
(816,23309). Infinity is not counted. The search is exhaustive only within this cube.

Source: B. H. Gross, *Lectures on the Conjecture of Birch and Swinnerton-Dyer*,
[Lecture 2 §6, (2.14), p. 20](https://people.math.harvard.edu/~gross/preprints/lectures-pcmi.pdf#page=22),
gives the model and generators. The bounded count uses the rational group law. -/
public theorem thirty_six_integral_points_from_three_generators_at_conductor_5077 :
    cube.card=343 ∧ (∀ r∈reps,r.1∈cube ∧ integral (point r.1)=some r.2) ∧
    image=(reps.map Prod.snd).toFinset ∪ ((reps.map Prod.snd).map inverse).toFinset ∧
      image.card=36 ∧
    integral (point (1,3,-1))=some (816,-23310) ∧ integral (point (-1,-3,1))=some (816,23309) := by
  rw [census]
  exact ⟨by decide +kernel,witness,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩
end MetaMathlibExt
