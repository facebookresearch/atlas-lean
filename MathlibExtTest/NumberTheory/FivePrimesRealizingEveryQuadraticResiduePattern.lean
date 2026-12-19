/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FivePrimesRealizingEveryQuadraticResiduePattern

import Mathlib

open MetaMathlibExt

example :
    let qs (b : ℕ) := (List.range (b + 1)).filter fun p ↦ decide (p.Prime ∧ p % 4 = 1)
    let sq (p q : ℕ) := (List.range q).any fun x ↦ x * x % q == p % q
    let profile (s : List ℕ) :=
      (s.zipIdx.flatMap fun z ↦ (s.drop (z.2 + 1)).map (sq z.1)).foldl
        (fun n b ↦ 2 * n + if b then 1 else 0) 0
    let holds (k b v : ℕ) := ∃ s ∈ (qs b).sublistsLen k, profile s = v
    IsLeast {b : ℕ | ∀ j : Fin 1024, holds 5 b j} 229 :=
  five_primes_realizing_every_quadratic_residue_pattern.2.1
