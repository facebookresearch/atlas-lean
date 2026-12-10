/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PeriodicSquareLatticeLimit
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalNonAnalytic

/-!

# Onsager's phase transition for the two-dimensional Ising model

The free energy density of the zero-field square-lattice Ising model has a thermodynamic limit for
every real inverse temperature, and the limit is not real analytic at a positive critical point.

## i. Overview

For the periodic `L × L` square lattice, `log Z_L(β) / L²` converges, for every real `β`, to
Onsager's pressure at `|β|` (`tendsto_finiteIsingFreeEnergySeq`): for `β ≥ 0` this is Onsager's
formula, and a negative `β` changes `log Z_L` by at most `4 |β| L`. Onsager's pressure is not real
analytic at `β_c = ½ log (1 + √2)` (`ons_pressure_not_analyticAt`), and it agrees with the limit
near `β_c`.

## ii. Key results

- `ising_2d_phase_transition` : the limit exists for every `β` and is not analytic at `β_c > 0`

## iii. Table of contents

- A. The phase transition

## iv. References

- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*,
  Phys. Rev. 65 (1944) 117-149
- O. Knill, *Some fundamental theorems in mathematics*, arXiv:1807.08416, §158

-/

@[expose] public section

open Filter
open scoped Topology

namespace StatMech.Onsager.SquareLattice

/-! ## A. The phase transition -/

/-- **Onsager's phase transition for the two-dimensional Ising model** (L. Onsager, *Crystal
statistics. I. A two-dimensional model with an order-disorder transition*, Phys. Rev. 65, 1944).
For a positive integer `L` and real `β`, let `Z_L(β)` be the partition function of the zero-field
ferromagnetic Ising model with unit couplings on the periodic `L × L` square lattice at inverse
temperature `β`. There exist a function `F : ℝ → ℝ` and a real number `β_c > 0` such that, for
every real `β`, `log Z_{n+1}(β) / (n+1)²` converges to `F(β)` as `n → ∞`, and `F` is not real
analytic at `β_c`.

Here `F β = ons_pressure |β|`, Onsager's pressure at `|β|`, and `β_c = ons_betaC = ½ log (1 + √2)`.
-/
theorem ising_2d_phase_transition :
    ∃ (F : ℝ → ℝ) (βc : ℝ),
      0 < βc ∧
        (∀ β : ℝ,
          Tendsto (fun n : ℕ => finiteIsingFreeEnergySeq n β) atTop (𝓝 (F β))) ∧
        ¬ AnalyticAt ℝ F βc := by
  refine ⟨fun β => ons_pressure |β|, ons_betaC, ons_betaC_pos,
    tendsto_finiteIsingFreeEnergySeq, fun h => ons_pressure_not_analyticAt (h.congr ?_)⟩
  filter_upwards [lt_mem_nhds ons_betaC_pos] with β hβ
  rw [abs_of_pos hβ]

end StatMech.Onsager.SquareLattice
