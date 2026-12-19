/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.FairLossRegretLimit
import Mathlib.Tactic

/-! Binary cost orientation and an adaptive three-expert learner. -/

open MathlibExt.GameTheory.FairLossRegret MathlibExt.GameTheory.Regret Convexity
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

namespace MathlibExtTest.GameTheory.FairLossRegretLimit

private def losses (i : Fin 2) (_ : ℕ) : Bool := decide (i = 0)

-- Expert zero pays one each round, while expert one pays zero. Only the former incurs regret.
example : regretOn 3 (fun _ => StdSimplex.single 0) losses = 3 ∧
    regretOn 3 (fun _ => StdSimplex.single 1) losses = 0 := by
  norm_num [regretOn, externalRegret, cumulativeLoss, expectedLoss, losses, Fin.sum_univ_two,
    StdSimplex.weights_single, Finsupp.single_apply, Finset.univ_fin2, Finset.inf'_insert]

private noncomputable def learner : (t : ℕ) → (Fin t → Fin 3 → Bool) → StdSimplex ℝ (Fin 3)
  | 0, _ => StdSimplex.single 2
  | t + 1, h => StdSimplex.single (if h (Fin.last t) 2 then 0 else 1)

example : Tendsto (fun T : ℕ => (∫ b, regretOn T (fun t => learner t (fun s j => b j s.val)) b
    ∂lossLaw 3) / √T) atTop
    (𝓝 ((∫ x, ⨆ i : Fin 3, x i ∂Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)) / 2)) :=
  tendsto_causal_regret learner

#print axioms MathlibExt.GameTheory.FairLossRegret.tendsto_causal_regret

end MathlibExtTest.GameTheory.FairLossRegretLimit
