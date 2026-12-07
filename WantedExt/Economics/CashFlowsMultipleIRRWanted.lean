/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Finance.InternalRateOfReturn

@[expose] public section

namespace MathlibExt.Economics.CashFlowsMultipleIRRWanted

open MathlibExt.Economics.Finance.InternalRateOfReturn

/-- **Cash flows with several internal rates of return.** The flows `(-1, 5, -6)` at dates
`0, 1, 2` have net present value `-1 + 5 / (1 + r) - 6 / (1 + r) ^ 2` and exactly two
internal rates of return, `1` and `2`. The flows `(-1, 4, -4)` at the same dates have net
present value `-((r - 1) ^ 2) / (1 + r) ^ 2` for `r > -1`, and their only internal rate
is `1`. Both streams change sign twice, so a single sign change is not necessary for
uniqueness. The streams are zero after date `2`; `IsIRR` requires `r > -1`.

Source: ATLAS roadmap, *Cash flows with several internal rates of return*, opening
paragraph, derived there from its definitions and linked results. -/
public theorem_wanted nonconventional_irr_examples (r : ℝ) :
    let c₁ : ℕ → ℝ := fun k => ([-1, 5, -6] : List ℝ).getD k 0
    let c₂ : ℕ → ℝ := fun k => ([-1, 4, -4] : List ℝ).getD k 0
    (IsIRR c₁ 2 r ↔ r = 1 ∨ r = 2) ∧
    (IsIRR c₂ 2 r ↔ r = 1) ∧
    npv c₁ 2 r = -1 + 5 / (1 + r) - 6 / (1 + r) ^ 2 ∧
    (-1 < r → npv c₂ 2 r = -((r - 1) ^ 2) / (1 + r) ^ 2) ∧
    c₁ 0 < 0 ∧ 0 < c₁ 1 ∧ c₁ 2 < 0 ∧ c₂ 0 < 0 ∧ 0 < c₂ 1 ∧ c₂ 2 < 0

end MathlibExt.Economics.CashFlowsMultipleIRRWanted
