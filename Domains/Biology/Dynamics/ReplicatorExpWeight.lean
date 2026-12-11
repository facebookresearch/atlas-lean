/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorExpStep
public import MathlibExt.GameTheory.OptimisticHedgeFixedPoint

/-!
# The exponential fitness step as an exponential reweighting

`MathlibExt.GameTheory.OptimisticHedge.expWeight p g` reweights `p` by `exp (g i)` and
renormalizes, with `g` a gain. Hedge (`Cslib.MachineLearning.Hedge.update`) multiplies by
`exp (-η ℓ i)` for a loss `ℓ`, so normalized Hedge is `expWeight` with gain `-η ℓ`
(`hedge_div_total_eq_expWeight`). The exponential fitness step uses the loss `-f p`, so it is
`expWeight` with gain `η f p` (`expStep_eq_expWeight`). Neither statement needs `p` in the
simplex: both sides have the same denominator.
-/

@[expose] public section

open Real

namespace Domains.Biology.Dynamics.ReplicatorExpWeight

open Domains.Biology.Dynamics.ReplicatorExpStep

variable {n : ℕ}

/-- **Normalized Hedge is exponential reweighting by minus the scaled loss.** For every rate `η`
and all `w ℓ : Fin n → ℝ`, the Hedge weights `Cslib.MachineLearning.Hedge.update η w ℓ` divided
by their total equal `MathlibExt.GameTheory.OptimisticHedge.expWeight w (fun i => -η * ℓ i)`. -/
theorem hedge_div_total_eq_expWeight (η : ℝ) (w ℓ : Fin n → ℝ) :
    (fun i => Cslib.MachineLearning.Hedge.update η w ℓ i /
      Cslib.MachineLearning.Hedge.total (Cslib.MachineLearning.Hedge.update η w ℓ)) =
      MathlibExt.GameTheory.OptimisticHedge.expWeight w fun i => -η * ℓ i := by
  funext i
  simp only [Cslib.MachineLearning.Hedge.update, Cslib.MachineLearning.Hedge.total,
    MathlibExt.GameTheory.OptimisticHedge.expWeight]

/-- **The exponential fitness step is exponential reweighting by the scaled fitness.** For every
fitness function `f`, step `η` and state `p`,
`expStep f η p = MathlibExt.GameTheory.OptimisticHedge.expWeight p (fun i => η * f p i)`. -/
theorem expStep_eq_expWeight (f : (Fin n → ℝ) → Fin n → ℝ) (η : ℝ) (p : Fin n → ℝ) :
    expStep f η p = MathlibExt.GameTheory.OptimisticHedge.expWeight p fun i => η * f p i := by
  funext i
  rw [expStep_apply]
  simp only [MathlibExt.GameTheory.OptimisticHedge.expWeight]

end Domains.Biology.Dynamics.ReplicatorExpWeight
