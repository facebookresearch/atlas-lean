/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted

/-!
# The law of a real process started at `x`

`levyProcessLaw` is the law $P_x$ of the shifted process $x + X$ under `P`, a measure on the path
space $\mathbb{R}_{\ge 0} \to \mathbb{R}$. The Lévy processes of
`WantedExt.Probability.LevyProcessWanted` use it for $P_x$ and $E_x$.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathlibExt.Probability

/-- **Law of a Lévy process started at $x$.**

For a real-valued process $X = (X_t)_{t \ge 0}$ on a measurable space $\Omega$, a measure $P$ on
$\Omega$ and a starting point $x \in \mathbb{R}$: the law $P_x$ of the shifted process $x + X$ under
$P$, that is, the pushforward of $P$ along $\omega \mapsto (t \mapsto x + X_t(\omega))$, as a
measure on path space $\mathbb{R}_{\ge 0} \to \mathbb{R}$. Expectation $E_x$ is integration against
this measure. -/
public noncomputable def levyProcessLaw {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (x : ℝ) : Measure (ℝ≥0 → ℝ) :=
  P.map fun ω t => x + X t ω

end MathlibExt.Probability

end
