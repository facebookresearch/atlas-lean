/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ZeroDifferential

/-!
# The native homology chart of a zero-differential integer complex

The chart reuses the canonical zero-differential homology data. Its original
cycle-class projection formula and complex-map naturality are retained.
This is used on the actual row
homology complexes of a split CE resolution, without assuming exactness
of the coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The chart retains the actual cycle inclusion and class projection. -/
@[reassoc]
theorem zeroDifferentialHomologyIso_projection (K : ChainComplex C ℤ)
    (hd : ∀ i j : ℤ, K.d i j = 0) (p : ℤ) :
    K.homologyπ p ≫ (zeroDifferentialHomologyIso K p hd).hom = K.iCycles p :=
  HomologicalComplex.ZeroDifferential.projection_homologyIso hd p

end HomologicalComplex
