/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.VCGTypeDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests: VCG on a private-type domain

The restriction keeps agent-specific type sets, agrees with `VCG.IsIncentiveCompatible` on the
full valuation domain, and needs nonnegative values for individual rationality.
-/

open Finset MathlibExt.GameTheory.MechanismDesign

namespace MathlibExtTest.GameTheory.MechanismDesign.VCGTypeDomain

/-! ### A public project with agent-specific type sets -/

/-- Agent `0` has two types and agent `1` has three. -/
private abbrev Θ : Fin 2 → Type
  | 0 => Bool
  | 1 => Fin 3

/-- Agent `0` values the project at `0` or `2`, agent `1` at `0`, `1` or `2`; not building is
worth `0`. -/
private noncomputable def val : ∀ i, Θ i → Bool → ℝ
  | 0, b, a => if a then (if b then 2 else 0) else 0
  | 1, k, a => if a then (k : ℕ) else 0

/-- Build the project exactly when its reported welfare is at least that of not building. -/
private noncomputable def build (v : Fin 2 → Bool → ℝ) : Bool :=
  if VCG.welfare v false ≤ VCG.welfare v true then true else false

private theorem build_max (v : Fin 2 → Bool → ℝ) (a : Bool) :
    VCG.welfare v a ≤ VCG.welfare v (build v) := by
  unfold build
  cases a <;> split_ifs with h <;> first | exact h | exact le_rfl | linarith

/-- The VCG theorem applies to the dependent type domain, for every report of either agent. -/
example :
    IsDominantStrategyIncentiveCompatible (Taxation.quasilinearUtility val)
      (VCG.direct build (VCG.grovesPayment build VCG.clarkePivot) val) :=
  VCG.isDominantStrategyIncentiveCompatible_groves build_max VCG.clarkePivot_independent val

/-- Values are nonnegative, so Clarke pivot payments are ex-post individually rational. -/
example :
    IsExPostIndividuallyRational (Taxation.quasilinearUtility val)
      (VCG.direct build (VCG.grovesPayment build VCG.clarkePivot) val) := by
  refine VCG.isExPostIndividuallyRational_clarke build_max fun i θi a => ?_
  fin_cases i
  · change 0 ≤ (if a then (if (θi : Bool) then (2 : ℝ) else 0) else 0)
    split_ifs <;> norm_num
  · change 0 ≤ (if a then (((θi : Fin 3) : ℕ) : ℝ) else 0)
    split_ifs <;> positivity

/-! ### Comparison with the valuation-domain predicate -/

/-- Through the comparison lemma, the Clarke mechanism is DSIC in the existing direct-mechanism
sense on the full valuation domain. -/
example :
    IsDominantStrategyIncentiveCompatible
      (Taxation.quasilinearUtility (V := fun _ : Fin 2 => Bool → ℝ) fun _ w => w)
      fun v => (build v, VCG.grovesPayment build VCG.clarkePivot v) :=
  VCG.isIncentiveCompatible_iff.1 (VCG.isIncentiveCompatible_clarke build_max)

/-- On the full domain, `direct` is the paired rule itself. -/
example (v : Fin 2 → Bool → ℝ) :
    VCG.direct build (VCG.grovesPayment build VCG.clarkePivot)
        (Θ := fun _ : Fin 2 => Bool → ℝ) (fun _ w => w) v =
      (build v, VCG.grovesPayment build VCG.clarkePivot v) := rfl

/-! ### Individual rationality needs nonnegative values -/

/-- A single agent whose only type values the only alternative at `-1` pays `0` under the
Clarke pivot rule and gets utility `-1`. -/
example :
    ¬ IsExPostIndividuallyRational (Taxation.quasilinearUtility (V := fun _ : Unit => Unit)
        (fun _ _ _ => (-1 : ℝ)))
      (VCG.direct (fun _ => ()) (VCG.grovesPayment (fun _ => ()) VCG.clarkePivot)
        (fun _ _ _ => (-1 : ℝ))) := by
  intro h
  have := h () fun _ => ()
  norm_num [Taxation.quasilinearUtility, VCG.direct, VCG.grovesPayment, VCG.clarkePivot,
    VCG.othersWelfare, VCG.ofTypes] at this

end MathlibExtTest.GameTheory.MechanismDesign.VCGTypeDomain
