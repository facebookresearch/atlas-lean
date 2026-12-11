/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Dynamics.FixedPoints.Basic

@[expose] public section

namespace MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliersWanted

open Filter Topology

/-- For real $r$ and $x$, the discrete logistic map is $f_r(x)=rx(1-x)$. -/
noncomputable def logisticMap (r x : ℝ) : ℝ := r * x * (1 - x)

/-- For `0 ≤ r ≤ 4`, the logistic map preserves `[0, 1]`. Zero is fixed with multiplier `r`.
A nonzero fixed point in this interval exists exactly when `1 < r`; it equals `1 - 1 / r`
and has multiplier `2 - r`. It is locally asymptotically stable for `1 < r < 3` and repelling
for `3 < r ≤ 4`. Stability includes every natural-number iterate and convergence from a
relative neighborhood; repelling means every other start in some relative neighborhood
has an iterate outside it. All starting points are relative to `[0, 1]`.

Sources: R. M. May, “Simple mathematical models with very complicated dynamics”, Nature 261
(1976), p. 460, equations (3), (5), and (6); Y. Vorobets, Dynamical Systems and Chaos,
Lecture 3 (2014), “Classification of fixed points (continued)”,
https://people.tamu.edu/~yvorobets/MATH614-2014A/Lect1-03web.pdf.
-/
public theorem_wanted fixedPoints_and_multipliers (r : ℝ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4) :
    Set.MapsTo (logisticMap r) (Set.Icc 0 1) (Set.Icc 0 1) ∧
    Function.IsFixedPt (logisticMap r) 0 ∧
    HasDerivAt (logisticMap r) r 0 ∧
    ((∃ p ∈ Set.Icc (0 : ℝ) 1, p ≠ 0 ∧ Function.IsFixedPt (logisticMap r) p) ↔ 1 < r) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, p ≠ 0 → Function.IsFixedPt (logisticMap r) p →
      p = 1 - 1 / r ∧
      HasDerivAt (logisticMap r) (2 - r) p ∧
      ((1 < r ∧ r < 3) →
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - p| < δ →
            ∀ n : ℕ, |(logisticMap r)^[n] x - p| < ε) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - p| < δ →
          Tendsto (fun n : ℕ => (logisticMap r)^[n] x) atTop (𝓝 p))) ∧
      (3 < r → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ p → |x - p| < δ →
          ∃ n : ℕ, δ ≤ |(logisticMap r)^[n] x - p|))

end MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliersWanted
