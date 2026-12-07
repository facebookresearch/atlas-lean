/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Normed.Module.AsymptoticModuli

@[expose] public section

namespace WantedExt.Analysis.UnitDirectionAsymptoticModuliWanted

open MetaMathlibExt

/-- All three levels of unit-direction extrema have nonempty value sets bounded above and below.
The middle level ranges over closed finite-codimensional subspaces. -/
noncomputable def unitDirectionExtremaWellDefined
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : Seminorm ℝ E) (f : E → E → ℝ) : Prop :=
  let X := {x : E // N x = 1}
  let D := fun F : ClosedFiniteCodimensionalSubmodule E ↦
    {y : E // y ∈ F.val ∧ N y = 1}
  let values := fun (x : X) (F : ClosedFiniteCodimensionalSubmodule E) ↦
    Set.range (fun y : D F ↦ f x.val y.val)
  let inner := fun (x : X) (F : ClosedFiniteCodimensionalSubmodule E) ↦ sInf (values x F)
  let center := fun x : X ↦ sSup (Set.range (inner x))
  (∀ (x : X) (F : ClosedFiniteCodimensionalSubmodule E),
    (values x F).Nonempty ∧ BddBelow (values x F) ∧ BddAbove (values x F)) ∧
  (∀ x : X, (Set.range (inner x)).Nonempty ∧
    BddBelow (Set.range (inner x)) ∧ BddAbove (Set.range (inner x))) ∧
  (Set.range center).Nonempty ∧
    BddBelow (Set.range center) ∧ BddAbove (Set.range center)

/-- Unit-direction asymptotic moduli for a real seminorm equivalent to the ambient norm with
explicit constants `0 < α ≤ β`. The existing moduli use total real extrema, ordered as infimum
over `N`-unit centers, supremum over closed finite-codimensional subspaces, and infimum over
`N`-unit directions. The midpoint excess averages the two signed norms. In infinite dimension,
the value sets at all three levels are nonempty and bounded above and below; no such
nonemptiness is asserted in finite dimension. The ambient norm is the instance
`N = normSeminorm ℝ E`, `α = β = 1`.

Source: OpenAI, `ForestSpace/Moduli.lean`, revision
`3344da59991ed94f9ba711217b29c1d760badfa6`, lines 15–63:
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/ForestSpace/Moduli.lean.
-/
public theorem_wanted unitDirectionAsymptoticModuli
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : Seminorm ℝ E) (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (hLower : ∀ z : E, α * ‖z‖ ≤ N z) (hUpper : ∀ z : E, N z ≤ β * ‖z‖)
    (t : ℝ) :
    (asymptoticConvexityModulus N t =
      ⨅ x : {x : E // N x = 1}, ⨆ F : ClosedFiniteCodimensionalSubmodule E,
        ⨅ y : {y : E // y ∈ F.val ∧ N y = 1}, N (x.val + t • y.val) - 1) ∧
    (averagedAsymptoticMidpointModulus N t =
      ⨅ x : {x : E // N x = 1}, ⨆ F : ClosedFiniteCodimensionalSubmodule E,
        ⨅ y : {y : E // y ∈ F.val ∧ N y = 1},
          (N (x.val + t • y.val) + N (x.val - t • y.val)) / 2 - 1) ∧
    (¬ FiniteDimensional ℝ E →
      unitDirectionExtremaWellDefined E N (fun x y ↦ N (x + t • y) - 1) ∧
      unitDirectionExtremaWellDefined E N
        (fun x y ↦ (N (x + t • y) + N (x - t • y)) / 2 - 1))

end WantedExt.Analysis.UnitDirectionAsymptoticModuliWanted
