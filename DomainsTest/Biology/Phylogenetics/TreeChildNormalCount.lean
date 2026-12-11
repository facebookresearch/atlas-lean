/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TreeChildNormalCount
import Mathlib.Tactic.NormNum

@[expose] public section

open Domains.Biology.Phylogenetics.TreeChildNormalCount
open Domains.Biology.Phylogenetics.TreeOfBlobs Asymptotics Filter

-- The three vertex-labelled constants tabulated in Theorem 1.
example : vertexConstant 1 = Real.sqrt 2 / 4 ∧ vertexConstant 2 = Real.sqrt 2 / 32 ∧
    vertexConstant 3 = Real.sqrt 2 / 384 := by
  norm_num [vertexConstant, Nat.factorial]

-- Two leaves and one reticulation force five vertices, regardless of labelling.
example {n m : ℕ} (N : RootedBinaryNetwork (Fin 2) (Fin n) (Fin m))
    (h : Nat.card {v // Nat.card {e // N.tgt e = v} = 2} = 1) : n = 5 := by
  have hs := vertex_card_add_one N
  simp only [Nat.card_fin, h] at hs
  omega

-- The double-factorial coefficient for k = 3 is 2/3, not the vertex constant √2/384.
example : (fun n : ℕ => (2 / 3 : ℝ) * (n : ℝ) ^ 5 * Nat.doubleFactorial (2 * n - 1)) ~[atTop]
    (fun n : ℕ => (2 : ℝ) ^ 8 * vertexConstant 3 * (2 / Real.exp 1) ^ n *
      (n : ℝ) ^ (n + 6 - 1)) := by
  convert leaf_scale_equivalent 3 (by decide) using 1 <;> norm_num [Nat.factorial]
