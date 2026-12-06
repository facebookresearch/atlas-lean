/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.MultiResourceChemostat
import Mathlib.Tactic.NormNum

/-! Tests for the multi-resource chemostat system. With one consumer and one resource, death rate
`1`, efficiency `1` and inflow `2`, the state `(u, R) = (1, 1)` is an equilibrium, `R = 1` is the
equilibrium resource for `u = 1`, and at the trivial state `(0, 2)` the consumer component
vanishes while the growth rate `-1 + 2 = 1` is positive. -/

@[expose] public section

namespace DomainsTest.Biology.Ecology.MultiResourceChemostat

open Domains.Biology.Ecology.MultiResourceChemostat

/-- With `d = 1`, `η = 1`, `g = 2`, the state `(1, 1)` is an equilibrium. -/
example : vectorField (E := Unit) (n := 1) (r := 1) (fun _ => 1) (fun _ _ => 1) (fun _ => 2)
    (fun _ => ()) (fun _ => 1, fun _ => 1) = 0 := by
  ext i <;> simp [vectorField] <;> norm_num

/-- The equilibrium resource for `u = 1` is `2 / (1 + 1) = 1`. -/
example : equilibriumResources (E := Unit) (n := 1) (r := 1) (fun _ _ => 1) (fun _ => 2)
    (fun _ => ()) (fun _ => 1) 0 = 1 := by
  simp [equilibriumResources]; norm_num

/-- At the consumer-free state `(0, 2)` both components vanish. -/
example : vectorField (E := Unit) (n := 1) (r := 1) (fun _ => 1) (fun _ _ => 1) (fun _ => 2)
    (fun _ => ()) (fun _ => 0, fun _ => 2) = 0 := by
  ext i <;> simp [vectorField]

/-- A nonzero resource component away from equilibrium: at `(1, 0)` it is the inflow `2`. -/
example : (vectorField (E := Unit) (n := 1) (r := 1) (fun _ => 1) (fun _ _ => 1) (fun _ => 2)
    (fun _ => ()) (fun _ => 1, fun _ => 0)).2 0 = 2 := by
  simp [vectorField]

end DomainsTest.Biology.Ecology.MultiResourceChemostat
