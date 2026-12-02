/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR

/-! # Affinity testing on the Boolean cube -/

@[expose] public section

namespace BooleanCube

open scoped BigOperators

/-- **Acceptance probability of the four-query affinity test.** For a sign-valued function `f`
on the Boolean cube, average over uniform independent `x`, `y`, and `z`. The test accepts if
`f x * f y * f z = f (cubeMul (cubeMul x y) z)`, the sign encoding of the affine identity in
R. O'Donnell, *Analysis of Boolean Functions*, Exercise 1.29(a–c). -/
noncomputable def affinityAcceptProb {n : ℕ} (f : BoolCube n → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, 𝔼 z, if f x * f y * f z = f (cubeMul (cubeMul x y) z) then (1 : ℝ) else 0

end BooleanCube
