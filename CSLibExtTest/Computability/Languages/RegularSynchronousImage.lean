/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.RegularSynchronousImage

open Cslib.Language

private abbrev x := [false, false, true, true]
private abbrev y := [false, true, false, true]

private theorem singleton_image (f : Bool → Bool → Bool) (u v : List Bool)
    (h : u.length = v.length) : synchronousImage f {u} {v} = {List.zipWith f u v} := by
  ext w
  change (∃ a, a = u ∧ ∃ b, b = v ∧ a.length = b.length ∧ List.zipWith f a b = w) ↔ w = _
  simp [h, eq_comm]

-- Test the entire output language for each operation, not just the intended word's membership.
example : synchronousImage Bool.and {x} {y} = {[false, false, false, true]} :=
  singleton_image Bool.and x y rfl

example : synchronousImage Bool.or {x} {y} = {[false, true, true, true]} :=
  singleton_image Bool.or x y rfl

example : synchronousImage Bool.xor {x} {y} = {[false, true, true, false]} :=
  singleton_image Bool.xor x y rfl

-- The empty word pairs with itself, but neither input may be silently shortened.
example : synchronousImage Bool.xor {[]} {[]} = {[]} :=
  singleton_image Bool.xor [] [] rfl

private theorem singleton_image_of_length_ne (f : Bool → Bool → Bool) (u v : List Bool)
    (h : u.length ≠ v.length) : synchronousImage f {u} {v} = 0 := by
  ext w
  change (∃ a, a = u ∧ ∃ b, b = v ∧ a.length = b.length ∧ List.zipWith f a b = w) ↔ False
  simp [h]

example (f : Bool → Bool → Bool) : synchronousImage f {[true]} {[true, false]} = 0 :=
  singleton_image_of_length_ne f _ _ (by decide)

example (f : Bool → Bool → Bool) : synchronousImage f {[true]} {[]} = 0 :=
  singleton_image_of_length_ne f _ _ (by decide)

-- The regularity API does not require finite alphabets or decidable membership.
example {L : Language ℕ} {K : Language ℤ} (hL : L.IsRegular) (hK : K.IsRegular) :
    (synchronousImage (fun n z => (n, z)) L K).IsRegular :=
  IsRegular.synchronousImage hL hK _
