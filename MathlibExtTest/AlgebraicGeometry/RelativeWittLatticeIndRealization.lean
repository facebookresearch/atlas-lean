/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RelativeWittIndRealizations

/-! Tests for `latticeIndRealization`. -/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
open MathlibExt.AlgebraicGeometry.RelativeWittSpaceStages
open MathlibExt.AlgebraicGeometry.RelativeWittIndRealizations
open WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

noncomputable section

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
  (B : Type) [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] (pi : B) (n : ℕ)
  (D : ScalarExtension p k B pi n)

/-- Every choice of increasing stages has its ind-realization. -/
example (S : IndLatticeStages p k B pi n D) : IndRealization S :=
  latticeIndRealization p k B pi n D S

/-- The colimit insertion of stage `N` is the bounded-lattice inclusion, through the stage's
point dictionary. -/
example (S : IndLatticeStages p k B pi n D) (N : ℕ) :
    colimit.ι (spaceSheafDiagram S) N ≫ (latticeIndRealization p k B pi n D S).comparison.hom =
      (sheafification p k).map (S.stage N).points.inv ≫ (boundedSheafCocone D).ι.app N :=
  (latticeIndRealization p k B pi n D S).normalized N

/-- The bounded lattice sheaves have the lattice sheaf as colimit. -/
example : IsColimit (boundedSheafCocone D) :=
  boundedSheafCoconeIsColimit p k B pi n D

end
