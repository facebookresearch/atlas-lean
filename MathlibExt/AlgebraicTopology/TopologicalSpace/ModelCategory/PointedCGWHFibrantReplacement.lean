/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHReplacements

/-!
# The horn small-object fibrant replacement of pointed CGWH spaces

The original fixed-cardinal CGWH trivial-cofibration–fibration factorization of
`CGWH.cofibrantGenerationData` (the realized-horn small-object argument) is read on underlying
maps of pointed arrows. The original replacement factory then gives a fibrant replacement of
`PointedCGWH = Under CGWH.point`, chosen independently of the identity replacement.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open CategoryTheory.MorphismProperty (FunctorialFactorizationData)
open scoped CGWH.modelCategory

namespace PointedCGWH

/-- The original fixed-cardinal CGWH horn factorization on pointed arrows. -/
def fibrantFactorizationData :
    FunctorialFactorizationData (trivialCofibrations PointedCGWH.{u, v})
      (fibrations PointedCGWH.{u, v}) :=
  Under.functorialFactorizationData CGWH.point.{u, v}
    CGWH.cofibrantGenerationData.{u, v}.fibrantFactorizationData

/-- The original replacement factory applied to the pointed horn factorization. -/
def hornFibrantReplacement : FibrantReplacementData (C := PointedCGWH.{u, v}) :=
  FibrantReplacementData.ofFunctorialFactorization fibrantFactorizationData

/-- The underlying unit of the horn fibrant replacement is the original small-object first
factor of the underlying map to the terminal pointed space. -/
theorem hornFibrantReplacement_r_app_right (X : PointedCGWH.{u, v}) :
    (hornFibrantReplacement.r.app X).right =
      CGWH.cofibrantGenerationData.{u, v}.fibrantFactorizationData.i.app
        ((Under.underlyingArrow CGWH.point.{u, v}).obj (Arrow.mk (terminal.from X))) :=
  rfl

end PointedCGWH
