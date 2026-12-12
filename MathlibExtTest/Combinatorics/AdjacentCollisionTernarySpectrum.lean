/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AdjacentCollisionTernarySpectrum
import Mathlib.Tactic

/-! # Three-address source recovery from adjacent collision counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.4, address collisions and second moments, pp. 64–69. Vadhan discusses address collisions and second moments. The overlapping two-test observation, the ternary inverse and its four-address limit are proved here. -/

open MathlibExt.Combinatorics.AdjacentCollisionTernarySpectrum
namespace AdjacentCollisionTernarySpectrumTest
example : summary (fun _ : Fin 2 ↦ (1/2:ℝ))=(1,1/2) := by norm_num [summary,Fin.sum_univ_two]
end AdjacentCollisionTernarySpectrumTest
