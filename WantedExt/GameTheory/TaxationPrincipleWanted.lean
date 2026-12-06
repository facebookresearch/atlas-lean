/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.MechanismDesign.TaxationPrinciple

@[expose] public section

namespace MetaMathlibExt

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.Taxation

/-- **Taxation principle on valuation domains.** A direct quasilinear mechanism on
`V i ⊆ Ω → ℝ` is dominant-strategy incentive compatible if and only if, for every agent
and fixed profile of the other agents' reports, there are outcome prices shared by all
of that agent's admissible reports. Every realized payment equals the price of its
outcome, and the chosen outcome maximizes the true valuation minus price over the
attainable outcomes. No finiteness or nonemptiness assumptions are needed.

Source: Noam Nisan, "Introduction to mechanism design (for computer scientists)",
Algorithmic Game Theory, Cambridge University Press, 2007, §9.5.1,
Proposition 9.27, p. 226. -/
public theorem_wanted taxationPrinciple_iff (ι Ω : Type*) [DecidableEq ι]
    (V : ι → Set (Ω → ℝ)) (f : ((i : ι) → V i) → Ω)
    (p : ((i : ι) → V i) → ι → ℝ) :
    IsDominantStrategyIncentiveCompatible
        (quasilinearUtility (fun i (v : V i) => (v : Ω → ℝ)))
        (fun b => (f b, p b)) ↔
      ∀ (i : ι) (others : OtherReports (fun j => V j) i),
        ∃ price : Ω → ℝ, ∀ v : V i,
          p (reportProfile others v) i = price (f (reportProfile others v)) ∧
            ∀ a ∈ Set.range (fun w : V i => f (reportProfile others w)),
              (v : Ω → ℝ) a - price a ≤
                (v : Ω → ℝ) (f (reportProfile others v)) -
                  price (f (reportProfile others v))

end MetaMathlibExt
