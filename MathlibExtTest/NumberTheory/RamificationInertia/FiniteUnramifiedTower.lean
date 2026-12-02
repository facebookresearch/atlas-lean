/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.RamificationInertia.FiniteUnramifiedTower

/-!
# Tests for towers of finite unramified intermediate fields
-/

open IntermediateField

variable {A K Ω : Type*} [CommRing A] [Field K] [Field Ω] [Algebra A K] [Algebra K Ω]
  [Algebra A Ω] [IsScalarTower A K Ω]

/-- A finite unramified extension of a finite unramified intermediate field is finite unramified
over the base. -/
example {E : IntermediateField K Ω} (hE : IsFiniteUnramified A E) {F : IntermediateField E Ω}
    (hF : IsFiniteUnramified (integralClosure A E) F) :
    IsFiniteUnramified A (F.restrictScalars K) :=
  hE.restrictScalars hF

/-- Such a tower lies in the maximal unramified subextension. -/
example {E : IntermediateField K Ω} (hE : IsFiniteUnramified A E) {F : IntermediateField E Ω}
    (hF : IsFiniteUnramified (integralClosure A E) F) :
    F.restrictScalars K ≤ maximalUnramifiedSubextension A K Ω :=
  le_maximalUnramifiedSubextension (hE.restrictScalars hF)

/-- The tower is finite over `K`. -/
example {E : IntermediateField K Ω} (hE : IsFiniteUnramified A E) {F : IntermediateField E Ω}
    (hF : IsFiniteUnramified (integralClosure A E) F) :
    FiniteDimensional K (F.restrictScalars K) :=
  (hE.restrictScalars hF).1
