/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.MechanismDesign.VCG

namespace MathlibExt.GameTheory.VCGBudgetBalanceWanted

open MathlibExt.GameTheory.MechanismDesign.VCG

@[expose] public section

/-- **Efficiency and truthfulness do not imply budget balance.** There exists a public-project
choice rule for two agents, represented by `Fin 2`, with `true` meaning build and `false`
meaning do not build. It maximizes welfare at every unrestricted real report profile and,
with Clarke pivot payments, is incentive compatible in dominant strategies. At build values
`2` and `-1` and no-build values `0`, welfare is respectively `1` and `0`, so it builds.
The payments are `1` and `0`, giving total revenue `1 ≠ 0` and failure of budget balance.
It also fails envy-freeness: the first agent's utility is `1`, while its utility for the
same public decision with the second agent's payment is `2`. Both utilities use the first
agent's own valuation. Finiteness and nonemptiness are supplied by `Fin 2` and `Bool`;
negative valuations are allowed.

Source: ATLAS, "Efficiency and truthfulness do not imply budget balance", public-project
example, derived there from its definitions and linked Clarke pivot and VCG truthfulness
results (`clarkePivot` and `isIncentiveCompatible_clarke`). -/
theorem_wanted exists_clarke_public_project_counterexample :
    ∃ f : (Fin 2 → Bool → ℝ) → Bool,
      let v : Fin 2 → Bool → ℝ := fun i a => if a then (if i = 0 then 2 else -1) else 0
      let p := grovesPayment f clarkePivot
      (∀ (w : Fin 2 → Bool → ℝ) (a : Bool), welfare w a ≤ welfare w (f w)) ∧
        IsIncentiveCompatible f p ∧
        welfare v false = 0 ∧ welfare v true = 1 ∧ f v = true ∧
        p v 0 = 1 ∧ p v 1 = 0 ∧
        (∑ i, p v i) = 1 ∧ (∑ i, p v i) ≠ 0 ∧
        v 0 (f v) - p v 0 = 1 ∧ v 0 (f v) - p v 1 = 2 ∧
        v 0 (f v) - p v 0 < v 0 (f v) - p v 1

end

end MathlibExt.GameTheory.VCGBudgetBalanceWanted
