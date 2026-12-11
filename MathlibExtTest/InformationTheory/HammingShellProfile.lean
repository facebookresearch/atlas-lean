/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingShellProfile
import Mathlib.Tactic

open Filter MathlibExt.InformationTheory.HammingShellProfile
open scoped Topology

namespace MathlibExtTest.HammingShellProfile

/-- **Ternary radius one quarter.** At length eight the strict ball has 17 words, of which
16 are outermost. The closed ball has 129 words, of which 112 are outermost. Nevertheless
both conventions have outer-shell fraction tending to $5 / 6$ along increasing lengths.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §5.1, Definitions 5.2 and 5.6, pp. 133, 135, use an open relative
ball. This exact ternary calculation and the limiting shell fraction are derived here. -/
public theorem quarter : (volume 3 8 1, shell 3 8 1) = (17, 16) ∧
    (volume 3 8 2, shell 3 8 2) = (129, 112) ∧ ∀ strict : Bool,
      let r (n : ℕ) := if strict then ⌈(1 / 4 : ℝ) * n⌉₊ - 1 else ⌊(1 / 4 : ℝ) * n⌋₊
      Tendsto (fun n ↦ (shell 3 n (r n) : ℝ) / volume 3 n (r n)) atTop (𝓝 (5 / 6)) := by
  refine ⟨by decide, by decide, fun strict ↦ ?_⟩
  have h := (rounded (q := 3) (δ := 1 / 4) (by decide) (by norm_num) (by norm_num) strict).2.1
  convert h using 2; norm_num

end MathlibExtTest.HammingShellProfile
