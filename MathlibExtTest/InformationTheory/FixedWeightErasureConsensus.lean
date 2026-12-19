/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedWeightErasureConsensus
import Mathlib.Tactic

/-! # Common constant-weight erasure completions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan defines fixed-length words and Hamming decoding. The erasure reports and their constant-weight intersections are studied here. -/

open MathlibExt.InformationTheory.FixedWeightErasureConsensus
namespace FixedWeightErasureConsensusTest
-- One required one and one required zero fix the other position at weight one.
example : (common ({0} : Finset (Fin 3)) {1} ∅ ∅ 1).card=1 ∧
    (common ({0} : Finset (Fin 3)) ∅ ∅ {0} 1).card=0 := by decide +kernel

-- With one forced one and two still free positions at residual weight one, reading neither
-- fails to distinguish the two possibilities, while reading either one suffices.
private def cand := common ({0} : Finset (Fin 3)) ∅ ∅ ∅ 2
example : cand.image (fun S ↦ S ∩ (∅ : Finset (Fin 3))) = {∅} ∧
    (cand.image (fun S ↦ S ∩ ({1} : Finset (Fin 3)))).card=2 := by decide +kernel
end FixedWeightErasureConsensusTest
