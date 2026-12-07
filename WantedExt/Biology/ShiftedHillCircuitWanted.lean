/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ToggleSwitch
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Shifted Hill circuit model and its invariant box

A gene circuit in the RACIPE framework: each link carries a shifted Hill function,
and each gene's production rate is the product of its incoming links.
The box spanned by the extremal production rates is forward invariant and attracts
all trajectories from the nonnegative quadrant exponentially; every equilibrium lies
in it and at least one exists.
-/

@[expose] public section

namespace WantedExt.Biology.ShiftedHillCircuitWanted

open Filter Topology
open scoped BigOperators
open MathlibExt.Biology.Dynamics.ToggleSwitch (hill)

/-- The shifted Hill function of a regulatory link with maximal fold change `lam`,
threshold `x0` and Hill coefficient `n`:
`H^S(x) = lam + (1 - lam) / (1 + (x / x0) ^ n)`, for `x ≥ 0`.
With `lam > 1` the link is activating, with `0 ≤ lam < 1` it is inhibitory.
The formula is total: `x / x0` uses division by zero equal to zero, and `hill`
is `MathlibExt.Biology.Dynamics.ToggleSwitch.hill`. -/
noncomputable def shiftedHill (lam x0 : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  lam + hill (1 - lam) n (x / x0)

/-- The minimal production rate `m i = g i * ∏ j ∈ R i, min 1 (lam j i)` of gene `i`:
basal rate times the per-link minima over its regulator set `R i`. -/
noncomputable def minProduction {ι : Type*} (R : ι → Finset ι)
    (g : ι → ℝ) (lam : ι → ι → ℝ) (i : ι) : ℝ :=
  g i * ∏ j ∈ R i, min 1 (lam j i)

/-- The maximal production rate `G i = g i * ∏ j ∈ R i, max 1 (lam j i)` of gene `i`:
basal rate times the per-link saturation suprema over its regulator set `R i`.
Under the circuit hypotheses, `G i` is the least upper bound of gene `i`'s production
rates on the nonnegative quadrant; activating links need not attain saturation at
finite concentrations. RACIPE samples `G i` in a range common to all genes and sets
`g i` from it. -/
noncomputable def maxProduction {ι : Type*} (R : ι → Finset ι)
    (g : ι → ℝ) (lam : ι → ι → ℝ) (i : ι) : ℝ :=
  g i * ∏ j ∈ R i, max 1 (lam j i)

/-- The vector field of a shifted Hill circuit on genes `ι` with regulator sets `R`,
basal production rates `g`, degradation rates `k`, fold changes `lam`, thresholds `x0`
and Hill coefficients `n`:
`dX i = g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j) - k i * X i`. -/
noncomputable def circuitField {ι : Type*} (R : ι → Finset ι)
    (g k : ι → ℝ) (lam x0 : ι → ι → ℝ) (n : ι → ι → ℕ) (X : ι → ℝ) : ι → ℝ :=
  fun i ↦ g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j) - k i * X i

/-- The box `B = ∏ i, [m i / k i, G i / k i]` spanned by the extremal production
rates of `minProduction` and `maxProduction`, scaled by the degradation rates. -/
def invariantBox {ι : Type*} (R : ι → Finset ι)
    (g k : ι → ℝ) (lam : ι → ι → ℝ) : Set (ι → ℝ) :=
  {X | ∀ i, X i ∈ Set.Icc (minProduction R g lam i / k i) (maxProduction R g lam i / k i)}

/-- **Shifted Hill circuit model and its invariant box.** For a circuit on finitely many
genes with regulator sets `R i`, basal rates `g i > 0`, degradation rates `k i > 0`,
and per-link thresholds `x0 j i > 0`, Hill coefficients `n j i ≥ 1` and fold changes
`lam j i ≥ 0`: each shifted Hill function satisfies `H^S(0) = 1`, tends to its fold
change at infinity, and is monotone on `[0, ∞)` (increasing for activation,
decreasing for inhibition); on the nonnegative quadrant each gene's production rate
lies between `m i` and `G i`, and `G i` is the least upper bound of its production
rates. Here maximal production means a saturation supremum, which need not be
attained at finite concentrations. This sharpness is coordinatewise and does not
require a concentration vector simultaneously maximizing every gene's production.
Moreover, for forward solutions on `[0, ∞)`:
the box `B = ∏ i, [m i / k i, G i / k i]` is forward invariant; `B` attracts every
trajectory from the nonnegative quadrant exponentially, coordinatewise with rate
`k i`; and every equilibrium in the nonnegative quadrant lies in `B`, with at least
one equilibrium existing in `B`.

Solutions are curves with the circuit field as derivative within `[0, ∞)` at every
`t ≥ 0`, one-sided at `0`; equilibria are zeros of the circuit field. The toggle
switch is the two-gene circuit with both links inhibitory. The invariance, attraction
and equilibrium claims are the page's own comparison and fixed-point argument; the
source defines the model and makes no claim about invariant or attracting regions.

Source: B. Huang, M. Lu, D. Jia, E. Ben-Jacob, H. Levine, J. N. Onuchic,
"Interrogating the topological robustness of gene regulatory circuits by
randomization", PLoS Computational Biology 13(3) (2017) e1005456, Methods
(Equations (1)-(2), parameter randomization, the half-functional rule) and Results,
"RACIPE as an unbiased method to predict robust gene states for a gene circuit",
https://doi.org/10.1371/journal.pcbi.1005456 (PMC5391964). -/
theorem_wanted shiftedHill_invariant_box {ι : Type*} [Fintype ι]
    (R : ι → Finset ι) (g k : ι → ℝ) (lam x0 : ι → ι → ℝ) (n : ι → ι → ℕ)
    (hg : ∀ i, 0 < g i) (hk : ∀ i, 0 < k i)
    (hx0 : ∀ i, ∀ j ∈ R i, 0 < x0 j i)
    (hn : ∀ i, ∀ j ∈ R i, 1 ≤ n j i)
    (hlam : ∀ i, ∀ j ∈ R i, 0 ≤ lam j i) :
    (∀ i, ∀ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) 0 = 1)
    ∧ (∀ i, ∀ j ∈ R i,
      Tendsto (shiftedHill (lam j i) (x0 j i) (n j i)) atTop (𝓝 (lam j i)))
    ∧ (∀ i, ∀ j ∈ R i, 1 < lam j i →
      MonotoneOn (shiftedHill (lam j i) (x0 j i) (n j i)) (Set.Ici 0))
    ∧ (∀ i, ∀ j ∈ R i, lam j i < 1 →
      AntitoneOn (shiftedHill (lam j i) (x0 j i) (n j i)) (Set.Ici 0))
    ∧ (∀ i, ∀ X : ι → ℝ, (∀ j, 0 ≤ X j) →
      minProduction R g lam i
        ≤ g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j)
      ∧ g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j)
        ≤ maxProduction R g lam i)
    ∧ (∀ i, IsLUB
      {p : ℝ | ∃ X : ι → ℝ, (∀ j, 0 ≤ X j) ∧
        p = g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j)}
      (maxProduction R g lam i))
    ∧ (∀ X : ℝ → ι → ℝ,
      (∀ t, 0 ≤ t →
        HasDerivWithinAt X (circuitField R g k lam x0 n (X t)) (Set.Ici 0) t) →
      X 0 ∈ invariantBox R g k lam →
      ∀ t, 0 ≤ t → X t ∈ invariantBox R g k lam)
    ∧ (∀ X : ℝ → ι → ℝ,
      (∀ t, 0 ≤ t →
        HasDerivWithinAt X (circuitField R g k lam x0 n (X t)) (Set.Ici 0) t) →
      (∀ i, 0 ≤ X 0 i) →
      ∀ t, 0 ≤ t → ∀ i, Metric.infDist (X t i)
          (Set.Icc (minProduction R g lam i / k i) (maxProduction R g lam i / k i))
        ≤ Real.exp (-k i * t) * Metric.infDist (X 0 i)
          (Set.Icc (minProduction R g lam i / k i) (maxProduction R g lam i / k i)))
    ∧ (∀ e : ι → ℝ, (∀ i, 0 ≤ e i) → circuitField R g k lam x0 n e = 0 →
      e ∈ invariantBox R g k lam)
    ∧ (∃ e ∈ invariantBox R g k lam, circuitField R g k lam x0 n e = 0)

end WantedExt.Biology.ShiftedHillCircuitWanted
