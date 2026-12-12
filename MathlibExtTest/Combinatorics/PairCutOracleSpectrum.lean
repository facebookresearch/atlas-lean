/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PairCutOracleSpectrum
import Mathlib.Tactic

/-! # Recognizing a pair-cut value table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan defines graph cut size and asks for its maximum. The inverse recognition and coefficient formula for a signed cut table are proved here. -/

open MathlibExt.Combinatorics.PairCutOracleSpectrum
namespace PairCutOracleSpectrumTest
-- Every cut vanishes on the all-true coloring, independent of its signed weights.
example (w : Finset (Fin 3) → ℝ) : cut w (fun _ ↦ true)=0 := by
  simp [cut,BooleanCube.cubeChi,BooleanCube.cubeVal]
end PairCutOracleSpectrumTest
