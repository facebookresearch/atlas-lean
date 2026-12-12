/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DyadicCubeKernelInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Matrix

example :
    let K : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => if i=j then 0 else 1
    ¬(8:ℤ) ∣ (K^4) 0 1 := by
  intro K; obtain ⟨c,⟨b,hb⟩,eq⟩ := (dyadic_cube_kernel_inverse (R := ℤ) 0
    (fun _ => 1) (by simp)).2 1
  have v := eq 0 1; change (K^4) 0 1=_ at v; norm_num at v
  rw [v,hb]; omega
