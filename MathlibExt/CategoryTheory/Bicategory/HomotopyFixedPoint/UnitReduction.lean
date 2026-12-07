/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pasting.Unit

/-!
# Unit-square reduction

The unit, uniqueness, and naturality laws are the canonical
`Bicategory.unitNaturalityIso_unit`, `unitNaturalityIso_unique`, and
`unitNaturalityIso_inv_naturality` API. Fixed-point constructions use the
inverse of `Bicategory.unitNaturalityIso` directly.
-/
