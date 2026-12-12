/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Four square progressions of common difference twenty-four -/

namespace MetaMathlibExt
open WeierstrassCurve.Affine
private abbrev W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-576,0⟩
private def xs : Fin 4 → ℚ := ![-12,25,-6348/1369,1442401/4900]
private def ys : Fin 4 → ℚ := ![72,-35,-2568456/50653,1726556399/343000]
private lemma smooth (j : Fin 4) : W.Nonsingular (xs j) (ys j) := by
  rw [nonsingular_iff,equation_iff]; revert j; decide +kernel
private noncomputable def point (j : Fin 4) : W.Point := Point.some _ _ (smooth j)
private lemma multiples : ∀ j : Fin 4, (j.val+1) • point 0=point j := by
  have d : point 0+point 0=point 1 := by
    rw [point,Point.add_self_of_Y_ne (by decide +kernel),point,Point.some.injEq]; decide +kernel
  have t : point 1+point 0=point 2 := by
    rw [point,point,Point.add_of_X_ne (by decide +kernel),point,Point.some.injEq]; decide +kernel
  have f : point 2+point 0=point 3 := by
    rw [point,point,Point.add_of_X_ne (by decide +kernel),point,Point.some.injEq]; decide +kernel
  intro j; fin_cases j
  · exact one_nsmul ..
  · exact (two_nsmul ..).trans d
  · change (2+1) • point 0=point 2; rw [succ_nsmul,two_nsmul,d,t]
  · change (2+1+1) • point 0=point 3; rw [succ_nsmul,succ_nsmul,two_nsmul,d,t,f]

/-- **Four multiples of one rational point give distinct progressions of common difference 24.**
The multiples are taken on $y^2=x^3-576x$ starting at $(-12,72)$. Applying the inverse
map to each multiple gives signed rational roots, not merely the three squared values.

Source: K. Conrad, [*Arithmetic progressions of three squares*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/3squarearithprog.pdf),
Corollary 3.3 and Example 3.8, pp. 4–6. The distinctness check is derived here. -/
public theorem four_multiples_giving_square_progressions_of_difference_twenty_four :
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-576,0⟩
    let x : Fin 4 → ℚ := ![-12,25,-6348/1369,1442401/4900]
    let y : Fin 4 → ℚ := ![72,-35,-2568456/50653,1726556399/343000]
    let A : Fin 4 → ℚ := ![1,1151/70,4319999/1319901,1727438169601/241717895860]
    let B : Fin 4 → ℚ := ![5,-1201/70,-7776485/1319901,2094350404801/241717895860]
    let C : Fin 4 → ℚ := ![7,1249/70,-10113607/1319901,-2405943600001/241717895860]
    ∃ h : ∀ j, W.Nonsingular (x j) (y j),
      (∀ j : Fin 4, (j.val+1) • Point.some _ _ (h 0)=Point.some _ _ (h j)) ∧
      (∀ j, (A j,B j,C j)=((x j^2-48*x j-576)/(2*y j),(x j^2+576)/(2*y j),
        (-x j^2-48*x j+576)/(2*y j)) ∧ B j^2-A j^2=24 ∧ C j^2-B j^2=24) ∧
      Function.Injective (fun j ↦ A j^2) := by
  refine ⟨smooth,multiples,?_⟩; decide +kernel

end MetaMathlibExt
