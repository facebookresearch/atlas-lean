/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ConditionalCspRounding
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (w : Bool → ℚ) (J : Bool → Finset (Fin 2)) (h : Bool → (Fin 2 → Unit) → ℚ)
    (d : ∀ c, DependsOn (h c) (↑(J c) : Set (Fin 2))) :=
  conditional_csp_rounding (fun (_ : Fin 2) (_ : Unit) => (1:ℚ)) (by intros; norm_num)
    (by intro; simp) w J h d [0,1] (by decide) (fun _ => ())
