/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ToggleSwitch
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Shifted Hill circuit model

A gene circuit in the RACIPE framework: each link carries a shifted Hill function, each gene's
production rate is the product of its incoming links, and the circuit's vector field adds linear
degradation. The extremal production rates bound every gene's production on the nonnegative
orthant.

Source: B. Huang, M. Lu, D. Jia, E. Ben-Jacob, H. Levine, J. N. Onuchic,
"Interrogating the topological robustness of gene regulatory circuits by randomization",
PLoS Computational Biology 13(3) (2017) e1005456, Methods, Equations (1)-(2),
https://doi.org/10.1371/journal.pcbi.1005456.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.ShiftedHillCircuit

open scoped BigOperators
open MathlibExt.Biology.Dynamics.ToggleSwitch (hill)

/-- **The shifted Hill function of a regulatory link.** The shifted Hill function with maximal
fold change `lam`,
threshold `x0` and Hill coefficient `n`:
`H^S(x) = lam + (1 - lam) / (1 + (x / x0) ^ n)`, for `x ≥ 0`.
With `lam > 1` the link is activating, with `0 ≤ lam < 1` it is inhibitory.
The formula is total: `x / x0` uses division by zero equal to zero, and `hill`
is `MathlibExt.Biology.Dynamics.ToggleSwitch.hill`. -/
noncomputable def shiftedHill (lam x0 : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  lam + hill (1 - lam) n (x / x0)

/-- **The minimal production rate of a gene.** The minimal production rate
`m i = g i * ∏ j ∈ R i, min 1 (lam j i)` of gene `i`:
basal rate times the per-link minima over its regulator set `R i`. -/
noncomputable def minProduction {ι : Type*} (R : ι → Finset ι)
    (g : ι → ℝ) (lam : ι → ι → ℝ) (i : ι) : ℝ :=
  g i * ∏ j ∈ R i, min 1 (lam j i)

/-- **The maximal production rate of a gene.** The maximal production rate
`G i = g i * ∏ j ∈ R i, max 1 (lam j i)` of gene `i`: basal rate times the per-link saturation
suprema over its regulator set `R i`. -/
noncomputable def maxProduction {ι : Type*} (R : ι → Finset ι)
    (g : ι → ℝ) (lam : ι → ι → ℝ) (i : ι) : ℝ :=
  g i * ∏ j ∈ R i, max 1 (lam j i)

/-- **The vector field of a shifted Hill circuit.** The vector field on genes `ι` with regulator
sets `R`,
basal production rates `g`, degradation rates `k`, fold changes `lam`, thresholds `x0`
and Hill coefficients `n`:
`dX i = g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j) - k i * X i`. -/
noncomputable def circuitField {ι : Type*} (R : ι → Finset ι)
    (g k : ι → ℝ) (lam x0 : ι → ι → ℝ) (n : ι → ι → ℕ) (X : ι → ℝ) : ι → ℝ :=
  fun i ↦ g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j) - k i * X i

end Domains.Biology.Dynamics.ShiftedHillCircuit
