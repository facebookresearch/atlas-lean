/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReversibleTraceMirrorBit
import Mathlib.Tactic

/-! # Fair bits from mirrored walk arms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–36; §6.1.1, biased-source extraction, pp. 167–168. Vadhan motivates deterministic extraction from imperfect inputs. This finite trace calculation assumes detailed balance and uses neither independence of successive states nor a universal extractor for arbitrary Markov chains. -/

open MathlibExt.Probability.ReversibleTraceMirrorBit
namespace ReversibleTraceMirrorBitTest
-- Starting from a midpoint, two fair independent two-step arms coincide with
-- probability one quarter. In contrast, deterministic arms always coincide.
example (b : Bool) : ties (fun _ _ : Bool ↦ 1/2) 2 b=1/4 ∧
    ties (fun i j : Bool ↦ if i=j then 1 else 0) 2 b=1 := by
  cases b <;> norm_num [ties,Fintype.sum_bool]
end ReversibleTraceMirrorBitTest
