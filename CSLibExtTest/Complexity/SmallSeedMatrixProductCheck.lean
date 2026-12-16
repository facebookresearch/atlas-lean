/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.SmallSeedMatrixProductCheck

open Cslib.Algorithms.Lean.Matrix Finset
open scoped BigOperators

-- A wrong product is rejected on at least a third of all field pairs.
example {n : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (bits : F ≃ₗ[ZMod 2] (Fin (Nat.clog 2 (16 * n)) → ZMod 2))
    (A B C : _root_.Vector (_root_.Vector (ZMod 2) n) n)
    (h : freivaldsMatrix A * freivaldsMatrix B ≠ freivaldsMatrix C) :
    let r := fun (u : F × F) (i : Fin n) => dotProduct (bits (u.1^i.val)) (bits u.2)
    3 * (univ.filter fun u : F × F => (freivaldsTrial A B C (r u)).ret = true).card ≤
      2 * Fintype.card F ^ 2 := by
  intro r; have bound := (small_seed_matrix_product_check bits A B C).2.2 h
  dsimp only [r] at bound ⊢; omega
