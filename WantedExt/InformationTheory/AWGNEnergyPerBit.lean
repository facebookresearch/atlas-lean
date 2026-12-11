/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.AWGNEnergyPerBit
public import Mathlib.Probability.ProductMeasure
public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace InformationTheory.EnergyLimitedCode

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Unlimited-duration code.** An encoder assigns an infinite input word to each of $M$
messages. A measurable decoder maps the entire output sequence to a message.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Definitions 21.1 and 21.3. -/
structure Code (X Y : Type*) [MeasurableSpace Y] (M : ℕ) where
  encode : Fin M → ℕ → X
  decode : (ℕ → Y) → Fin M
  measurable_decode : Measurable decode

/-- **Average decoding error.** For $M>0$ equiprobable messages, average the probability that
the decoder returns an incorrect message under the product of the one-use output laws. The
channel is required to be Markov so that these laws are probabilities; the formula can be
evaluated without that assumption. For $M=0$ the empty average is zero by convention.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Definitions 21.1 and 21.3. -/
noncomputable def Code.error {M : ℕ} (C : Code X Y M) (W : Kernel X Y)
    [_hW : IsMarkovKernel W] : ℝ :=
  (∑ m, (Measure.infinitePi fun j => W (C.encode m j)).real {y | C.decode y ≠ m}) / M

/-- **Per-codeword cost budget.** Every message has total cost at most $E$, where total cost
is the extended nonnegative sum of the individual costs over all uses.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Definition 21.3. -/
def Code.within {M : ℕ} (C : Code X Y M) (cost : X → ℝ≥0) (E : ℝ≥0) : Prop :=
  ∀ m, (∑' j, (cost (C.encode m j) : ℝ≥0∞)) ≤ E

/-- **Minimum energy for a Gaussian code.** For noise variance $N$, take the infimum of
per-codeword energy budgets allowing $k$ bits to be decoded with average error at most
$\epsilon$. Energy is the sum of squared input amplitudes. An empty feasible set has infinite
infimum.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Definition 21.1. -/
noncomputable def leastEnergy (N : ℝ≥0) (k : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (E : ℝ≥0) (_ : ∃ C : Code ℝ ℝ (2 ^ k), C.within (fun x => (x ^ 2).toNNReal) E ∧
    C.error (MathlibExt.InformationTheory.AWGNCapacityValue.awgnKernel N) ≤ ε), (E : ℝ≥0∞)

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

/-- **Log message size at a cost budget.** Take the supremum of $\ln M$ over codes of positive
size $M$ whose every codeword meets budget $E$ and whose average error is at most $\epsilon$.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Definition 21.3. -/
noncomputable def bestLogSize (W : Kernel X Y) [IsMarkovKernel W] (cost : X → ℝ≥0)
    (E : ℝ≥0) (ε : ℝ) : ℝ≥0∞ := ⨆ (M : ℕ) (_ : 0 < M) (C : Code X Y M)
      (_ : C.within cost E) (_ : C.error W ≤ ε), ENNReal.ofReal (Real.log M)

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
