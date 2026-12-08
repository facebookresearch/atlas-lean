/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramifiedGalois
import Mathlib.FieldTheory.IsSepClosed

/-!
# Tests for the maximal unramified subextension of a Galois extension

Type class inference finds that the maximal unramified subextension of a separable closure is
Galois, and that it is normal inside an algebraic closure.
-/

open IntermediateField

/-- The maximal unramified extension inside a separable closure is Galois over the base. -/
example (A K : Type*) [CommRing A] [Field K] [Algebra A K] :
    IsGalois K (maximalUnramifiedSubextension A K (SeparableClosure K)) :=
  inferInstance

/-- Inside an algebraic closure, the maximal unramified subextension is normal over the base. -/
example (A K : Type*) [CommRing A] [Field K] [Algebra A K] :
    Normal K (maximalUnramifiedSubextension A K (AlgebraicClosure K)) :=
  inferInstance
