/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NearlyOrthogonalParityAtomBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (p : BoolCube n → ℝ) (nn : ∀ x,0≤p x) (unit : ∑ x,p x=1)
    (F : Finset (Finset (Fin n))) (pair : F.card=2)
    (orth : ∀ S∈F,∀ T∈F,S≠T → (∑ y,p y*cubeChi n S y*cubeChi n T y)=0) (x : BoolCube n) :
    p x ≤ 1/2 := by
  have ne : F.Nonempty := card_pos.mp (by omega)
  have h := (nearly_orthogonal_parity_atom_bound p nn unit F ne 0
    (fun S hs T ht nt => by rw [orth S hs T ht nt,abs_zero])).1 x
  simpa [pair] using h
