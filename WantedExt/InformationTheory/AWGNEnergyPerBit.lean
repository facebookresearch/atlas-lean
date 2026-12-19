/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.AWGNEnergyPerBit
public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace InformationTheory.EnergyLimitedCode

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Minimum energy per information bit for real AWGN.** Each real channel use adds independent
zero-mean Gaussian noise of variance $N_0/2>0$. For uniform $k$-bit messages, let $E^*(k,\epsilon)$
be the least total energy sufficient for average decoding error at most $\epsilon$, with the
energy budget enforced on each codeword and no limit on duration. Taking first the limsup as
$k\to\infty$ and then the limit as $\epsilon\downarrow0$, the energy per bit divided by $N_0$
is $\ln 2$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §21.1, Definition 21.1 and Theorem 21.2, (21.2), p. 411. This is the operational
energy-per-bit target, with noise variance N₀/2 and energy normalized by N₀.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem_wanted awgn_min_energy_per_bit (N : ℝ≥0) (hN : 0 < N) :
    Tendsto (fun ε : ℝ => limsup (fun k : ℕ => leastEnergy N k ε / (k * (2 * (N : ℝ≥0∞)))) atTop)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.log 2)))

/-- **Capacity per unit cost with a zero-cost symbol.** For a stationary memoryless channel with
nonnegative symbol costs and a zero-cost input $x_0$, capacity per unit cost in nats is the
supremum of $D(W_x\Vert W_{x_0})/c(x)$ over $x\ne x_0$. Capacity is operational: at each
positive error tolerance take the liminf of the best log message size divided by the available
cost as the budget tends to infinity, and then send the error tolerance to zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §21.2, Definition 21.3, (21.8)–(21.9), and Theorem 21.4, p. 414. This is the
capacity-per-unit-cost target for a stationary memoryless channel with a zero-cost symbol; the
logarithm and divergence here are in nats.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem_wanted capacity_per_unit_cost (W : Kernel X Y) [IsMarkovKernel W] (cost : X → ℝ≥0)
    (x₀ : X) (free : cost x₀ = 0) :
    Tendsto (fun ε : ℝ => liminf (fun E : ℝ≥0 => bestLogSize W cost E ε / E) atTop)
      (𝓝[>] 0) (𝓝 (⨆ x : {x // x ≠ x₀}, klDiv (W x) (W x₀) / (cost x : ℝ≥0∞)))

end InformationTheory.EnergyLimitedCode
