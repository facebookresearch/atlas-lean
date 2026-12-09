/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.EarthScience.Overturning
public import PhyslibExt.EarthScience.StommelReducedDynamics
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section

namespace EarthScience

open Filter

/-- Bistability, the upper saddle-node and quasistatic hysteresis for the reduced Stommel
equation `y' = μ - y * (1 + λ * |1 - y|)` on `y ≥ 0`, with `λ > 0` and `μ ≥ 0`.
The equation and transport convention `qStar y = 1 - y` are those of
`stommel_nondimensional_reduced_dynamics` and `stommel_exchange_sign`.
All equilibrium counts, root formulas, stability classifications and fold derivatives
are included. A forward solution is continuous on `[0, ∞)` and satisfies the equation
there using `HasDerivWithinAt`; existence and nonnegative forward invariance are conclusions.
Stability is Lyapunov stability relative to nonnegative initial states. Local asymptotic
stability adds convergence of all sufficiently close forward solutions; global asymptotic
stability adds convergence of every forward solution with nonnegative initial state.
Hysteresis means quasistatic selection of the stable frozen equilibria: the upward selection
uses the lower thermal branch through the upper fold and the haline branch above it, while
the downward selection uses the haline branch above forcing one and the thermal branch at
and below one. The four one-sided limits specify the jumps. At the upper fold the selected
thermal equilibrium is marginal, and at the lower threshold the haline limit is stagnation.

Sources: H. Stommel, *Thermohaline convection with two stable regimes of flow*,
Tellus 13(2) (1961), 224–230, https://doi.org/10.3402/tellusa.v13i2.9491;
G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed. (2017), §21.3,
https://doi.org/10.1017/9781107588417. -/
public theorem_wanted stommel_bistability_saddle_node_hysteresis
    (lambda mu : ℝ) (hlambda : 0 < lambda) (hmu : 0 ≤ mu) :
    let f := fun y : ℝ => y * (1 + lambda * |1 - y|)
    let g := fun m y : ℝ => m - f y
    let qStar := fun y : ℝ => 1 - y
    let yc := (1 + lambda) / (2 * lambda)
    let muC := (1 + lambda) ^ 2 / (4 * lambda)
    let y1 := fun m : ℝ =>
      (1 + lambda - Real.sqrt ((1 + lambda) ^ 2 - 4 * lambda * m)) / (2 * lambda)
    let y2 := fun m : ℝ =>
      (1 + lambda + Real.sqrt ((1 + lambda) ^ 2 - 4 * lambda * m)) / (2 * lambda)
    let y3 := fun m : ℝ =>
      (lambda - 1 + Real.sqrt ((lambda - 1) ^ 2 + 4 * lambda * m)) / (2 * lambda)
    let solution := fun (m : ℝ) (z : ℝ → ℝ) =>
      ContinuousOn z (Set.Ici 0) ∧
      ∀ t ∈ Set.Ici 0, HasDerivWithinAt z (g m (z t)) (Set.Ici 0) t
    let stable := fun m e : ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ z : ℝ → ℝ, solution m z → 0 ≤ z 0 → |z 0 - e| < δ →
          ∀ t ∈ Set.Ici 0, |z t - e| < ε
    let locallyAsymptoticallyStable := fun m e : ℝ =>
      0 ≤ e ∧ g m e = 0 ∧ stable m e ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ → ℝ,
        solution m z → 0 ≤ z 0 → |z 0 - e| < δ → Tendsto z atTop (nhds e)
    let globallyAsymptoticallyStable := fun m e : ℝ =>
      0 ≤ e ∧ g m e = 0 ∧ stable m e ∧
      ∀ z : ℝ → ℝ, solution m z → 0 ≤ z 0 → Tendsto z atTop (nhds e)
    let upward := fun m : ℝ => if m ≤ muC then y1 m else y3 m
    let downward := fun m : ℝ => if 1 < m then y3 m else y1 m
    (∀ m : ℝ, 0 ≤ m → ∀ x : ℝ, 0 ≤ x →
      ∃ z : ℝ → ℝ, solution m z ∧ z 0 = x) ∧
    (∀ m : ℝ, 0 ≤ m → ∀ z : ℝ → ℝ, solution m z → 0 ≤ z 0 →
      ∀ t ∈ Set.Ici 0, 0 ≤ z t) ∧
    (∀ y : ℝ, (y < 1 ↔ 0 < qStar y) ∧ (1 < y ↔ qStar y < 0) ∧
      (y = 1 ↔ qStar y = 0)) ∧
    ((∃ a b : ℝ, a < 1 ∧ 1 < b ∧
      locallyAsymptoticallyStable mu a ∧ locallyAsymptoticallyStable mu b) ↔
      1 < lambda ∧ 1 < mu ∧ mu < muC) ∧
    (lambda ≤ 1 →
      (∀ y ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt f (1 + lambda - 2 * lambda * y) y ∧
        1 - lambda < 1 + lambda - 2 * lambda * y ∧ 0 ≤ 1 - lambda) ∧
      (∀ y ∈ Set.Ioi (1 : ℝ),
        HasDerivAt f (1 - lambda + 2 * lambda * y) y ∧
        1 + lambda < 1 - lambda + 2 * lambda * y ∧ 0 < 1 + lambda) ∧
      StrictMonoOn f (Set.Ici 0) ∧ f 0 = 0 ∧ Tendsto f atTop atTop ∧
      ∃ e : ℝ, globallyAsymptoticallyStable mu e ∧
        ∀ y : ℝ, 0 ≤ y → (g mu y = 0 ↔ y = e)) ∧
    (1 < lambda →
      (1 / 2 < yc ∧ yc < 1 ∧ f yc = muC ∧ 1 < muC) ∧
      (mu < 1 →
        0 ≤ y1 mu ∧ y1 mu < 1 / lambda ∧ 0 < qStar (y1 mu) ∧
        globallyAsymptoticallyStable mu (y1 mu) ∧
        ∀ y : ℝ, 0 ≤ y → (g mu y = 0 ↔ y = y1 mu)) ∧
      (mu = 1 →
        y1 mu = 1 / lambda ∧ 0 ≤ 1 / lambda ∧ 1 / lambda < yc ∧
        y2 mu = 1 ∧ y3 mu = 1 ∧ qStar 1 = 0 ∧
        locallyAsymptoticallyStable mu (1 / lambda) ∧
        ∀ y : ℝ, 0 ≤ y → (g mu y = 0 ↔ y = 1 / lambda ∨ y = 1)) ∧
      (1 < mu ∧ mu < muC →
        0 < y1 mu ∧ y1 mu < yc ∧ yc < y2 mu ∧ y2 mu < 1 ∧ 1 < y3 mu ∧
        (∀ y : ℝ, 0 ≤ y → (g mu y = 0 ↔ y = y1 mu ∨ y = y2 mu ∨ y = y3 mu)) ∧
        locallyAsymptoticallyStable mu (y1 mu) ∧
        ¬ stable mu (y2 mu) ∧ locallyAsymptoticallyStable mu (y3 mu) ∧
        0 < qStar (y1 mu) ∧ 0 < qStar (y2 mu) ∧ qStar (y3 mu) < 0 ∧
        HasDerivAt (g mu) (-(Real.sqrt ((1 + lambda) ^ 2 - 4 * lambda * mu))) (y1 mu) ∧
        HasDerivAt (g mu) (Real.sqrt ((1 + lambda) ^ 2 - 4 * lambda * mu)) (y2 mu) ∧
        HasDerivAt (g mu) (-(Real.sqrt ((lambda - 1) ^ 2 + 4 * lambda * mu))) (y3 mu) ∧
        deriv (g mu) (y1 mu) < 0 ∧ 0 < deriv (g mu) (y2 mu) ∧
        deriv (g mu) (y3 mu) < 0) ∧
      (mu = muC →
        y1 mu = yc ∧ y2 mu = yc ∧ g mu yc = 0 ∧
        HasDerivAt (g mu) 0 yc ∧ HasDerivAt (deriv (g mu)) (2 * lambda) yc ∧
        deriv (g mu) yc = 0 ∧ deriv (deriv (g mu)) yc = 2 * lambda ∧ 0 < 2 * lambda ∧
        1 < y3 mu ∧ locallyAsymptoticallyStable mu (y3 mu) ∧
        (∀ y : ℝ, 0 ≤ y → (g mu y = 0 ↔ y = yc ∨ y = y3 mu))) ∧
      (muC < mu →
        1 < y3 mu ∧ qStar (y3 mu) < 0 ∧
        globallyAsymptoticallyStable mu (y3 mu) ∧
        ∀ y : ℝ, 0 ≤ y → (g mu y = 0 ↔ y = y3 mu)) ∧
      ((∀ m ∈ Set.Ico (0 : ℝ) muC, locallyAsymptoticallyStable m (upward m)) ∧
        (∀ m ∈ Set.Ioi muC, locallyAsymptoticallyStable m (upward m)) ∧
        (∀ m ∈ Set.Ici (0 : ℝ), locallyAsymptoticallyStable m (downward m)) ∧
        (∀ m ∈ Set.Ioo (1 : ℝ) muC,
          upward m = y1 m ∧ downward m = y3 m ∧ upward m < 1 ∧ 1 < downward m) ∧
        upward muC = yc ∧ downward 1 = 1 / lambda ∧
        Tendsto upward (nhdsWithin muC (Set.Iio muC)) (nhds yc) ∧
        Tendsto upward (nhdsWithin muC (Set.Ioi muC)) (nhds (y3 muC)) ∧
        yc < 1 ∧ 1 < y3 muC ∧
        Tendsto downward (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) ∧
        Tendsto downward (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / lambda)) ∧
        1 / lambda < 1))

end EarthScience
