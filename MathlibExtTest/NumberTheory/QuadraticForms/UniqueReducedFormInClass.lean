/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.UniqueReducedFormInClass

/-!
# Each class of positive definite binary forms contains exactly one reduced form: API checks
-/

@[expose] public section

open BinaryQuadraticForm MetaMathlibExt

/-- The form `2x² + 2xy + 3y²` (discriminant `-20`) has a unique reduced form in its class. -/
example : ∃! g : ℤ × ℤ × ℤ, ProperlyEquivalent (2, 2, 3) g ∧ IsGaussReduced g.1 g.2.1 g.2.2 :=
  existsUnique_gaussReduced_properlyEquivalent (2, 2, 3) (by norm_num) (by norm_num [discrim])

#check @existsUnique_gaussReduced_properlyEquivalent
