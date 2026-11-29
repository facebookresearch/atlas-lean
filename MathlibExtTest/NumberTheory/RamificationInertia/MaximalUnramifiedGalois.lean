/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramifiedGalois
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Tests for the maximal unramified subextension of a Galois extension

The maximal unramified subextension of a separable closure is Galois, and it is normal inside an
algebraic closure.
-/

open IntermediateField

/-- The maximal unramified extension inside a separable closure is Galois over the base. -/
example (A K : Type*) [CommRing A] [Field K] [Algebra A K] :
    IsGalois K (maximalUnramifiedSubextension A K (SeparableClosure K)) :=
  isGalois_maximalUnramifiedSubextension A K (SeparableClosure K)

/-- Inside an algebraic closure, the maximal unramified subextension is normal over the base. -/
example (A K : Type*) [CommRing A] [Field K] [Algebra A K] :
    Normal K (maximalUnramifiedSubextension A K (AlgebraicClosure K)) :=
  normal_maximalUnramifiedSubextension A K (AlgebraicClosure K)
