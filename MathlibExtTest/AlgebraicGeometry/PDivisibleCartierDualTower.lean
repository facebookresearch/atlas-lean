/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PDivisibleCartierDualTower

/-! # Checks on the canonical geometric Cartier dual tower -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PDivisibleGroupSchemes
open MathlibExt.AlgebraicGeometry.PDivisibleCartierTowerModels
open WantedExt.AlgebraicGeometry.PDivisibleCartierTower

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
  (G : PDivisibleGroup (Spec (.of R)) p)

-- At level zero the dual has rank one, including over a nonreduced base.
example (x : Spec (.of R)) :
    ((geometricCartierDualTower p R G).group.levels.obj 0).hom.finrank x = 1 := by
  simpa only [Nat.zero_mul, pow_zero] using (geometricCartierDualTower p R G).group.rank 0 x

-- Every transition, not just an adjacent one, is the finite dual of the specified division
-- after transporting along the two identifications.
example (n m : ℕ) (h : n ≤ m) :
    let D := geometricCartierDualTower p R G
    finiteInclusion (G := D.group) n m h =
      (D.finiteIso n).hom ≫ dualTransition p R G n m h ≫ (D.finiteIso m).inv := by
  dsimp only
  let D := geometricCartierDualTower p R G
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun f => f ≫ (D.finiteIso m).inv) (D.inclusions n m h)

-- In the opposite direction division recovers the dual of the original inclusion.
example (n m : ℕ) :
    let D := geometricCartierDualTower p R G
    finiteDivision (G := D.group) n m =
      (D.finiteIso (n + m)).hom ≫ dualDivision p R G n m ≫ (D.finiteIso m).inv := by
  dsimp only
  let D := geometricCartierDualTower p R G
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun f => f ≫ (D.finiteIso m).inv) (D.divisions n m)

-- The finite dual of the inclusion is flat on schemes, not just a surjection on points.
example (n m : ℕ) : Flat ((finiteForget R).map (dualDivision p R G n m)).left := by
  let D := geometricCartierDualTower p R G
  let F := finiteForget R ⋙ Over.forget _
  apply (MorphismProperty.arrow_mk_iso_iff (@Flat) (Arrow.isoMk'
    (F.map (finiteDivision (G := D.group) n m)) (F.map (dualDivision p R G n m))
    (F.mapIso (D.finiteIso (n + m))) (F.mapIso (D.finiteIso m)) ?_)).mp
  · exact D.group.divide_flat n m
  · simpa only [CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_comp] using
      congrArg F.map (D.divisions n m).symm

end
