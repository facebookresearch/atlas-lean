/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.AWGNCapacityValue
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open Filter Topology
open scoped NNReal
open MathlibExt.InformationTheory.AWGNCapacityValue

namespace MathlibExt.InformationTheory.EnergyPerBit

/-- **Low-power energy per bit of the scalar Gaussian channel.** With independent noise of
variance $N_0/2>0$, the input power divided by the single-use capacity in bits, normalized by
$N_0$, tends to $\ln 2$ as power decreases to zero.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §21.1, equation (21.3) in the proof of Theorem 21.2. -/
theorem normalized_low_power_limit (N : ℝ≥0) (hN : 0 < N) :
    Tendsto (fun P : ℝ => P / ((2 * (N : ℝ)) * (awgnCapacity P N).toReal))
      (𝓝[>] 0) (𝓝 (Real.log 2)) := by
  have hn : (0 : ℝ) < N := hN
  have hd : HasDerivAt (fun P : ℝ => Real.log (1 + P / N)) (1 / N) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).div_const (N : ℝ)).const_add 1).log (by simp) using 1 <;> simp
  have hl : Tendsto (fun P : ℝ => Real.log (1 + P / N) / P) (𝓝[>] 0) (𝓝 (1 / N)) := by
    simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have ht := (hl.inv₀ (ne_of_gt (one_div_pos.mpr hn))).mul_const (Real.log 2 / N)
  apply Tendsto.congr' (f₁ := fun P : ℝ => (Real.log (1 + P / N) / P)⁻¹ * (Real.log 2 / N)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with P hP
    have hp : 0 < P := hP
    have hlog : 0 < Real.log (1 + P / (N : ℝ)) := Real.log_pos (by linarith [div_pos hp hn])
    rw [awgnCapacity_eq_ofReal_log hp.le hN, ENNReal.toReal_ofReal (div_nonneg hlog.le
      (mul_nonneg zero_le_two (Real.log_nonneg one_le_two)))]
    field_simp
  · convert ht using 1; field_simp

end MathlibExt.InformationTheory.EnergyPerBit

namespace InformationTheory.EnergyLimitedCode

open MeasureTheory ProbabilityTheory
open scoped ENNReal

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
channel is required to be Markov so that these laws are probabilities. For $M=0$ the empty
average is zero by convention.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Definitions 21.1 and 21.3. -/
noncomputable def Code.error {M : ℕ} (C : Code X Y M) (W : Kernel X Y)
    [IsMarkovKernel W] : ℝ :=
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

/-- **Log message size at a cost budget.** Take the supremum of $\ln M$ over codes of positive
size $M$ whose every codeword meets budget $E$ and whose average error is at most $\epsilon$.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Definition 21.3. -/
noncomputable def bestLogSize (W : Kernel X Y) [IsMarkovKernel W] (cost : X → ℝ≥0)
    (E : ℝ≥0) (ε : ℝ) : ℝ≥0∞ := ⨆ (M : ℕ) (_ : 0 < M) (C : Code X Y M)
      (_ : C.within cost E) (_ : C.error W ≤ ε), ENNReal.ofReal (Real.log M)

end InformationTheory.EnergyLimitedCode
