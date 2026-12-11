/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Dynamics.PeriodicPts.Defs
public import MathlibExt.Dynamics.FixedPointStability
public import MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliers

@[expose] public section

namespace MathlibExt.Dynamics.LogisticMapFirstPeriodDoublingWanted

open Filter
open scoped Topology
open MathlibExt.Dynamics.FixedPointStability
open MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliersWanted (logisticMap)

noncomputable def twoCycleLower (r : ℝ) : ℝ :=
  (r + 1 - Real.sqrt ((r - 3) * (r + 1))) / (2 * r)

noncomputable def twoCycleUpper (r : ℝ) : ℝ :=
  (r + 1 + Real.sqrt ((r - 3) * (r + 1))) / (2 * r)

/-- **The first period doubling of the logistic map.** For $3 < r \le 4$, the logistic map
$f_r(x) = rx(1-x)$ has exactly one orbit of least period two in $[0,1]$. Its distinct points
$x_\pm = (r+1 \pm \sqrt{(r-3)(r+1)})/(2r)$ satisfy $x_- < x_+$ and are exchanged by $f_r$;
these are exactly the points of least period two in $[0,1]$. Both are fixed points of the
return map $g_r = f_r \circ f_r$, with derivative $g_r'(x_\pm) = 4 + 2r - r^2$.

For $3 < r < 1 + \sqrt{6}$, each point is locally asymptotically stable for $g_r$ relative to
$[0,1]$. For every initial state in $[0,1]$ sufficiently close to either member $p$, the even
iterates $f_r^{2n}(x)$ tend to $p$ and the odd iterates $f_r^{2n+1}(x)$ tend to $f_r(p)$.
For $1 + \sqrt{6} < r \le 4$, each member $p$ is repelling for $g_r$ relative to $[0,1]$:
there is $\delta > 0$ such that every $x \in [0,1]$ with $x \ne p$ and $|x-p| < \delta$
has some $n \in \mathbb{N}$ with $|g_r^n(x)-p| \ge \delta$. Both branches tend to $2/3$
as $r \to 3$ from the right. For $0 \le r \le 3$, there is no point of least period two
in $[0,1]$.

Sources: M. Leingang, *The Logistic Map*, “Two-cycles”, Harvard Math 118 (1999), pp. 4–5,
https://legacy-www.math.harvard.edu/archive/118r_spring_99/doc/proj/2/Logistic.nb.pdf#page=4;
R. M. May, “Simple mathematical models with very complicated dynamics”, *Nature* 261 (1976),
pp. 460–461, equations (7)–(10) and Figures 2–3,
https://genchanghsu.github.io/2021_Fall_Introduction_to_Theoretical_Ecology/Additional%20readings/May_1976_Nature.pdf#page=3.
-/
public theorem_wanted first_period_doubling :
    (∀ r : ℝ, 3 < r → r ≤ 4 →
      let f := logisticMap r
      let g := f ∘ f
      let xMinus := twoCycleLower r
      let xPlus := twoCycleUpper r
      xMinus ∈ Set.Icc (0 : ℝ) 1 ∧
      xPlus ∈ Set.Icc (0 : ℝ) 1 ∧
      xMinus < xPlus ∧
      f xMinus = xPlus ∧
      f xPlus = xMinus ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        Function.minimalPeriod f x = 2 ↔ x = xMinus ∨ x = xPlus) ∧
      (∀ p ∈ ({xMinus, xPlus} : Set ℝ),
        Function.IsFixedPt g p ∧
        HasDerivAt g (4 + 2 * r - r ^ 2) p ∧
        (r < 1 + Real.sqrt 6 →
          IsLocallyAsymptoticallyStableOn g (Set.Icc 0 1) p ∧
          ∃ δ : ℝ, 0 < δ ∧
            ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - p| < δ →
              Tendsto (fun n : ℕ => f^[2 * n] x) atTop (𝓝 p) ∧
              Tendsto (fun n : ℕ => f^[2 * n + 1] x) atTop (𝓝 (f p))) ∧
        (1 + Real.sqrt 6 < r →
          ∃ δ : ℝ, 0 < δ ∧
            ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ p → |x - p| < δ →
              ∃ n : ℕ, δ ≤ |g^[n] x - p|))) ∧
    Tendsto twoCycleLower (𝓝[>] (3 : ℝ)) (𝓝 (2 / 3 : ℝ)) ∧
    Tendsto twoCycleUpper (𝓝[>] (3 : ℝ)) (𝓝 (2 / 3 : ℝ)) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ 3 →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, Function.minimalPeriod (logisticMap r) x ≠ 2)

end MathlibExt.Dynamics.LogisticMapFirstPeriodDoublingWanted
