/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.Cyclotomic.RealUnits

open NumberField NumberField.Units IsCyclotomicExtension.Rat

variable (K : Type*) [Field K] [NumberField K]

-- Conductor two is covered without a CM-field assumption.
example [IsCyclotomicExtension {2} ℚ K] (u : (𝓞 K)ˣ) :
    ∃ (ξ : torsion K) (v : (𝓞 (maximalRealSubfield K))ˣ),
      (u : 𝓞 K) = (ξ.val : 𝓞 K) * algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K) v :=
  exists_torsion_mul_realUnit (p := 2) (k := 0) u

-- The even prime is also covered at nontrivial conductor.
example [IsCyclotomicExtension {8} ℚ K] (u : (𝓞 K)ˣ) :
    ∃ (ξ : torsion K) (v : (𝓞 (maximalRealSubfield K))ˣ),
      (u : 𝓞 K) = (ξ.val : 𝓞 K) * algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K) v :=
  exists_torsion_mul_realUnit (p := 2) (k := 2) u

#print axioms IsCyclotomicExtension.Rat.exists_torsion_mul_realUnit
