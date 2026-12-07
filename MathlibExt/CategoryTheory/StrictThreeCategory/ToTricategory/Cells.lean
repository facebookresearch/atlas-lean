/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.LambdaRho
public import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.Mu
public import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.Pentagonator

/-!
# Canonical `TricategoryCells` assembly for the strict wrapper (X4 Cells)

For a strict 3-category `C`, this layer assembles the canonical
`TricategoryCells (AsTricategory C)` instance from the accepted
equality-induced components:

* `Pentagonator.pentagonator` and `Pentagonator.pentagonator_naturality`,
* `Mu.unitor` and `Mu.unitor_naturality`,
* `LambdaRho.leftUnitorComp` and `LambdaRho.leftUnitorComp_naturality`,
* `LambdaRho.rightUnitorComp` and `LambdaRho.rightUnitorComp_naturality`,

over the inherited `dataTricategoryData C`.

The single public declaration is `cellsTricategoryCells`. Every field is
transparent; no projection lemmas are provided.

Nonclaims: the three tricategory axioms and the final `Tricategory` instance
are not provided here; they belong to the later Axioms layer.
-/

@[expose] public section

namespace CategoryTheory
namespace StrictThreeCategory

universe u v w x

/-- Assembles the canonical strict-wrapper `TricategoryCells` on `AsTricategory C`
    from the pentagonator and three unitor modification families. -/
instance cellsTricategoryCells (C : StrictThreeCategory.{u, v, w, x}) :
    TricategoryCells (AsTricategory C) where
  __ := dataTricategoryData C
  pentagonator := Pentagonator.pentagonator (C := C)
  pentagonator_naturality := Pentagonator.pentagonator_naturality (C := C)
  unitor := Mu.unitor (C := C)
  unitor_naturality := Mu.unitor_naturality (C := C)
  leftUnitorComp := LambdaRho.leftUnitorComp (C := C)
  leftUnitorComp_naturality := LambdaRho.leftUnitorComp_naturality (C := C)
  rightUnitorComp := LambdaRho.rightUnitorComp (C := C)
  rightUnitorComp_naturality := LambdaRho.rightUnitorComp_naturality (C := C)

end StrictThreeCategory
end CategoryTheory
