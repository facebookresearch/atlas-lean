/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DeterministicFourierBucket

open BooleanCube Finset
open scoped BigOperators

-- Zero parity bias makes the paired-query estimate exact.
example {n : ℕ} {I : Type*} [Fintype I] [Nonempty I] (seed : I → BoolCube n)
    (h : ∀ A : Finset (Fin n), A.Nonempty → |𝔼 i, cubeChi n A (seed i)| ≤ 0)
    (J S : Finset (Fin n)) (sub : S ⊆ J) (f : BoolCube n → ℝ) :
    let mix := fun i z k => if k ∈ J then seed i k else seed z k
    let p := fun i z => f (mix i z) * cubeChi n S (mix i z)
    (𝔼 z, 𝔼 i, 𝔼 j, p i z * p j z) = ∑ U : Finset (Fin n) with U ∩ J = S,
      boolFourierCoeff n f U ^ 2 := by
  intro mix p; have q := estimate_fourier_bucket seed le_rfl h J S sub f
  simpa only [zero_mul,abs_nonpos_iff,sub_eq_zero] using q
