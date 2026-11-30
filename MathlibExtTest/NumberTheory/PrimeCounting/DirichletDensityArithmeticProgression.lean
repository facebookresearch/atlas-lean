/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.DirichletDensityArithmeticProgression

open MetaMathlibExt.NumberTheory.PrimeCounting

-- The prime sum of a nontrivial Dirichlet character mod `4` stays bounded as `s → 1⁺`.
example (χ : DirichletCharacter ℂ 4) (hχ : χ ≠ 1) :
    (fun s : ℝ ↦ ∑' p : {p : ℕ // p.Prime}, χ p * (((p.val : ℝ) ^ (-s) : ℝ) : ℂ))
      =O[nhdsWithin 1 (Set.Ioi 1)] (fun _ ↦ (1 : ℝ)) :=
  prime_sums_near_one.2 4 χ hχ
