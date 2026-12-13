/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SingleSuccessHandoverProfiles
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Use actual stationary starting probabilities and success-epoch
-- transitions. The rescaled failure laws agree at every placement
-- in a five-bit single-success word after the boundary is normalized,
-- although the unconditional chance of a success changes.
example :
    let mass := fun (t : ℚ) (i : Bool) => if i then t else 1-t
    let fail := fun (u : ℚ) (i : Bool) => if i then u else 2*u
    let hop := fun (i j : Bool) => if i then mass (1/2) j else mass (1/3) j
    let raw := fun (u t : ℚ) (a b : ℕ) => ∑ i,∑ j,mass t i*(fail u i)^a*(1-fail u i)*
      hop i j*(fail u j)^b
    (∀ i : Fin 5,raw (1/4) (4/13) i.val (4-i.val)*raw (1/3) (1/4) 0 4=
      raw (1/3) (1/4) i.val (4-i.val)*raw (1/4) (4/13) 0 4) ∧
      raw (1/4) (4/13) 0 0≠raw (1/3) (1/4) 0 0 := by
  intro mass fail hop raw; constructor
  · intro i; fin_cases i <;> norm_num [raw,mass,fail,hop,Fintype.sum_bool]
  · norm_num [raw,mass,fail,hop,Fintype.sum_bool]
