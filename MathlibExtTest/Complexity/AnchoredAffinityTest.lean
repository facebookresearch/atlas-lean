/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AnchoredAffinityTest

open BooleanCube Finset
open scoped BigOperators

-- Perfect anchored acceptance recovers the sign of the affine parity at the identity.
example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (pass : (𝔼 x, 𝔼 y, if f (fun _ => true) * f x * f y = f (cubeMul x y)
      then (1 : ℝ) else 0) = 1) :
    ∃ S, boolDist f (fun x => f (fun _ => true) * cubeChi n S x) ≤ 0 :=
  (anchored_affinity_test f hf).2 0 (by simpa using pass.ge)
