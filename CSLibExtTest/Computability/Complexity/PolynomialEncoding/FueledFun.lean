/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.FueledFun

/-!
# Tests of the length bounds for fueled machines

Concrete encoding lengths and the fueled evaluation of a step function.
-/

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.Fueled

-- A list of bits has three bits per element.
example : (bitEncode [true, false]).length = 6 := length_bitEncode_listBool _

-- A list of two lists: `2 · 3 + 1` bits for `[true]` and `2 · 6 + 1` bits for `[false, false]`.
example : (bitEncode ([[true], [false, false]] : List (List Bool))).length = 20 := by decide

example (l₁ l₂ : List (List Bool)) :
    (bitEncode (l₁ ++ l₂)).length = (bitEncode l₁).length + (bitEncode l₂).length :=
  length_bitEncode_append l₁ l₂

-- Appending a constant list.
example : Rep (fun l : List Bool => l ++ [true, false]) := Rep.append_const _

-- Fueled evaluation of the identity step function.
example : IsPolyTime (fun l : List Bool =>
    (id : List Bool → List Bool)^[(bitEncode (id l)).length + 1] (id l)) :=
  isPolyTime_fueled (init := id) isPolyTime_id isPolyTime_id Polynomial.X (by simp) isPolyTime_id

-- A step function whose iterates do not grow has a polynomial orbit bound.
example : ∃ q : Polynomial ℕ, ∀ (b : List Bool) (i : ℕ), i ≤ (bitEncode b).length + 1 →
    (bitEncode ((id : List Bool → List Bool)^[i] b)).length ≤ q.eval (bitEncode b).length :=
  orbit_bound id (fun b => (bitEncode b).length) (fun _ => 0) 0 0 0 0 (fun _ => by simp)
    (fun _ => by simp) (fun b => by simp) (fun _ => le_rfl) (fun _ => Nat.zero_le _)
