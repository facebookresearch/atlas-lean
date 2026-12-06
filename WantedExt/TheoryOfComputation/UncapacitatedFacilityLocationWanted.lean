/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.OperationsResearch.FacilityLocation.FacilityLocationLP
public import MathlibExt.Analysis.Convex.LagrangeDuality

@[expose] public section

namespace Domains.OperationsResearch.FacilityLocationWanted

open Finset Domains.OperationsResearch.FacilityLocation

/-- The binary formulation of uncapacitated facility location encodes open facilities and
assignments with the same cost. With a nonempty finite customer type and no facilities it is
infeasible, with extended-real optimum `⊤`. For nonnegative opening and assignment costs,
fractional assignments with binary openings can be rounded without changing openings or
increasing cost, so the mixed and integral optima agree. The capped LP relaxation gives a lower
bound on the integral optimum; every dual feasible solution gives a lower bound on the LP
optimum and an upper bound on the suboptimality of any integral solution.

The dual includes nonnegative multipliers `z` for the opening caps `y ≤ 1`; `z = 0` recovers
the book's displayed dual. No metric assumption or approximation guarantee is required.

Source: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press, 2011, §4.5, https://www.designofapproxalgs.com/. Weak duality is provided by
`MathlibExt.Analysis.Convex.LagrangeDuality.dualValue_le_primalValue`. -/
public theorem_wanted uncapacitated_facility_location_lp_bounds
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [Nonempty J]
    (f : I → ℝ) (c : I → J → ℝ) (hf : ∀ i, 0 ≤ f i) (hc : ∀ i j, 0 ≤ c i j) :
    (∀ (y : I → ℝ) (x : I → J → ℝ), IntegralFeasible y x ↔
      ∃ (S : Finset I) (a : J → I),
        (∀ j, a j ∈ S) ∧ (∀ i, y i = if i ∈ S then 1 else 0) ∧
        (∀ i j, x i j = if i = a j then 1 else 0) ∧
        cost f c y x = (∑ i ∈ S, f i) + ∑ j, c (a j) j) ∧
    (IsEmpty I → (∀ (y : I → ℝ) (x : I → J → ℝ), ¬ RelaxedFeasible y x) ∧
      opt f c IntegralFeasible = ⊤) ∧
    (∀ (y : I → ℝ) (x : I → J → ℝ), MixedFeasible y x →
      ∃ xr : I → J → ℝ, IntegralFeasible y xr ∧ cost f c y xr ≤ cost f c y x) ∧
    opt f c MixedFeasible = opt f c IntegralFeasible ∧
    opt f c RelaxedFeasible ≤ opt f c IntegralFeasible ∧
    (∀ (v : J → ℝ) (w : I → J → ℝ) (z : I → ℝ),
      (∀ i j, 0 ≤ w i j) → (∀ i, 0 ≤ z i) →
      (∀ i j, v j - w i j ≤ c i j) → (∀ i, ∑ j, w i j ≤ f i + z i) →
      let d := (∑ j, v j) - ∑ i, z i
      (d : EReal) ≤ opt f c RelaxedFeasible ∧
        ∀ (y : I → ℝ) (x : I → J → ℝ), IntegralFeasible y x →
          opt f c IntegralFeasible ≤ (cost f c y x : EReal) ∧
          cost f c y x - (opt f c IntegralFeasible).toReal ≤ cost f c y x - d)

end Domains.OperationsResearch.FacilityLocationWanted
