/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Hosios efficiency condition

This module fixes the random search and matching model of the labor market with free entry of
vacancies and Nash wage bargaining, and states the Hosios condition: equilibrium tightness is
constrained efficient exactly when the worker's bargaining share equals the elasticity of the
matching function with respect to unemployment.
-/

@[expose] public section

namespace WantedExt.Economics.HosiosEfficiencyConditionWanted

/-- **Matching function.** $M(u, v)$ is continuously differentiable, concave, homogeneous of
degree one and strictly increasing in both arguments on $(0, \infty)^2$, with partial derivatives
$M_u, M_v > 0$ there.

Source: Arthur J. Hosios, "On the Efficiency of Matching and Related Models of
Search and Unemployment", The Review of Economic Studies 57(2):279–298, 1990,
https://doi.org/10.2307/2297382. -/
def IsMatchingFunction (M : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry M) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
    ConcaveOn ℝ (Set.Ioi 0 ×ˢ Set.Ioi 0) (Function.uncurry M) ∧
    (∀ t u v : ℝ, 0 < t → 0 < u → 0 < v → M (t * u) (t * v) = t * M u v) ∧
    (∀ v : ℝ, 0 < v → StrictMonoOn (fun u => M u v) (Set.Ioi 0)) ∧
    (∀ u : ℝ, 0 < u → StrictMonoOn (fun v => M u v) (Set.Ioi 0)) ∧
    ∀ u v : ℝ, 0 < u → 0 < v →
      0 < deriv (fun u' => M u' v) u ∧ 0 < deriv (fun v' => M u v') v

/-- **Vacancy filling rate.** $q(\theta) = M(u, v)/v = M(1/\theta, 1)$ at tightness
$\theta = v/u$.

Source: Arthur J. Hosios, "On the Efficiency of Matching and Related Models of
Search and Unemployment", The Review of Economic Studies 57(2):279–298, 1990,
https://doi.org/10.2307/2297382. -/
noncomputable def fillRate (M : ℝ → ℝ → ℝ) (θ : ℝ) : ℝ :=
  M (1 / θ) 1

/-- **Matching elasticity.** $\eta(\theta) = -\theta q'(\theta) / q(\theta)$, the elasticity of
$M$ with respect to unemployment at $(u, v) = (1/\theta, 1)$.

Source: Arthur J. Hosios, "On the Efficiency of Matching and Related Models of
Search and Unemployment", The Review of Economic Studies 57(2):279–298, 1990,
https://doi.org/10.2307/2297382. -/
noncomputable def matchingElasticity (M : ℝ → ℝ → ℝ) (θ : ℝ) : ℝ :=
  -(θ * deriv (fillRate M) θ / fillRate M θ)

/-- **Equilibrium tightness.** A tightness $\theta > 0$ satisfying the job-creation condition
$(1 - \beta)(y - z) = \frac{c}{q(\theta)} (r + \delta + \beta \theta q(\theta))$, with worker
bargaining share $\beta$, productivity $y$, unemployment flow value $z$, vacancy cost $c$,
discount rate $r$ and separation rate $\delta$.

Source: Arthur J. Hosios, "On the Efficiency of Matching and Related Models of
Search and Unemployment", The Review of Economic Studies 57(2):279–298, 1990,
https://doi.org/10.2307/2297382. -/
noncomputable def IsEquilibriumTightness (M : ℝ → ℝ → ℝ) (β y z c r δ θ : ℝ) : Prop :=
  0 < θ ∧ (1 - β) * (y - z) = c / fillRate M θ * (r + δ + β * θ * fillRate M θ)

/-- **Constrained-efficient steady-state tightness.** A tightness $\theta > 0$ satisfying the
planner's steady-state first-order condition
$(1 - \eta(\theta))(y - z) = \frac{c}{q(\theta)} (r + \delta + \eta(\theta) \theta q(\theta))$.

Source: Arthur J. Hosios, "On the Efficiency of Matching and Related Models of
Search and Unemployment", The Review of Economic Studies 57(2):279–298, 1990,
https://doi.org/10.2307/2297382. -/
noncomputable def IsConstrainedEfficientTightness (M : ℝ → ℝ → ℝ) (y z c r δ θ : ℝ) : Prop :=
  0 < θ ∧ (1 - matchingElasticity M θ) * (y - z) =
    c / fillRate M θ * (r + δ + matchingElasticity M θ * θ * fillRate M θ)

/-- **Cobb–Douglas matching function.** $M(u, v) = A u^{\eta} v^{1 - \eta}$.

Source: Arthur J. Hosios, "On the Efficiency of Matching and Related Models of
Search and Unemployment", The Review of Economic Studies 57(2):279–298, 1990,
https://doi.org/10.2307/2297382. -/
noncomputable def cobbDouglas (A η : ℝ) (u v : ℝ) : ℝ :=
  A * u ^ η * v ^ (1 - η)

/-- **Hosios efficiency condition.** In the random search and matching model with a matching
function $M$ (continuously differentiable, concave, homogeneous of degree one and strictly
increasing in both arguments), $0 < \beta < 1$, $z < y$, $c, r, \delta > 0$, an equilibrium
tightness $\theta^* > 0$ is a constrained-efficient steady-state tightness if and only if
$\beta = \eta(\theta^*)$. For a Cobb–Douglas matching function $M(u, v) = A u^{\eta} v^{1-\eta}$
with $A > 0$ and $0 < \eta < 1$, equilibrium tightness and constrained-efficient tightness are
each unique, and they coincide if and only if $\beta = \eta$.

Source: Arthur J. Hosios, "On the Efficiency of Matching and Related Models of
Search and Unemployment", The Review of Economic Studies 57(2):279–298, 1990,
https://doi.org/10.2307/2297382. -/
public theorem_wanted hosios_efficiency (β y z c r δ : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hzy : z < y) (hc : 0 < c) (hr : 0 < r) (hδ : 0 < δ) :
    (∀ (M : ℝ → ℝ → ℝ) (θ : ℝ), IsMatchingFunction M → IsEquilibriumTightness M β y z c r δ θ →
      (IsConstrainedEfficientTightness M y z c r δ θ ↔ β = matchingElasticity M θ)) ∧
      ∀ A η : ℝ, 0 < A → 0 < η → η < 1 →
        (∃! θ : ℝ, IsEquilibriumTightness (cobbDouglas A η) β y z c r δ θ) ∧
        (∃! θ : ℝ, IsConstrainedEfficientTightness (cobbDouglas A η) y z c r δ θ) ∧
        ∀ θ₁ θ₂ : ℝ, IsEquilibriumTightness (cobbDouglas A η) β y z c r δ θ₁ →
          IsConstrainedEfficientTightness (cobbDouglas A η) y z c r δ θ₂ → (θ₁ = θ₂ ↔ β = η)

end WantedExt.Economics.HosiosEfficiencyConditionWanted
