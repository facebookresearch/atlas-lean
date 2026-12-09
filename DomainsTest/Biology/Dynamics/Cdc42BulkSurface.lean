/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.Cdc42BulkSurface

/-! # Tests for the bulk-surface Cdc42 definitions -/

namespace DomainsTest.Biology.Dynamics.Cdc42BulkSurface

open Domains.Biology.Dynamics.Cdc42BulkSurface

-- A constant has zero surface Laplacian: all three terms vanish.
example (R c : ℝ) (x : Space) : surfaceLaplacian R (fun _ => c) x = 0 := by
  have h2 : iteratedFDeriv ℝ 2 (fun _ : Space => c) = 0 :=
    iteratedFDeriv_const_of_ne (by norm_num) c
  simp [surfaceLaplacian, h2, InnerProductSpace.laplacian_const]

-- With no cytosolic or membrane Cdc42, the total mass is zero.
example (R t : ℝ) : totalMass R (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) t = 0 := by
  simp [totalMass]

end DomainsTest.Biology.Dynamics.Cdc42BulkSurface
