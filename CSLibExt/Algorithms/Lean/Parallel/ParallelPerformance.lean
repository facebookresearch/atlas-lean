/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Basic

/-!
# Speedup and parallel efficiency

A timing table records positive elapsed wall-clock times by total input size and positive
processor count. Strong scaling keeps total input size fixed; weak scaling grows total input
size in proportion to the processor count. The ratios describe the chosen runs and reference
implementation, not an intrinsic property of the algorithm. No upper bound on measured speedup
is assumed.

## References

- V. Weaver, *ECE 574: Cluster Computing*, Lecture 3, University of Maine, 4 February 2021,
  slides “Scalability”, “Strong vs Weak Scaling”, “Strong Scaling”, and “Weak Scaling”.
  <https://web.eece.maine.edu/~vweaver/classes/ece574_2021s/ece574_lec03.pdf>
  The efficiencies here are dimensionless fractions, rather than percentages.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Parallel

/-- **Parallel timing table.** `elapsed n p` is the measured wall-clock time to solve the
problem of total input size `n` on `p` processors. Every recorded elapsed time is strictly
positive. The table fixes the benchmarking setup, including the choice of one-processor
reference run. -/
structure ParallelTiming where
  /-- Elapsed time at a total input size and a positive processor count. -/
  elapsed : ℕ → ℕ+ → ℝ
  /-- Every recorded elapsed time is strictly positive. -/
  elapsed_pos : ∀ n p, 0 < elapsed n p

namespace ParallelTiming

variable (timing : ParallelTiming) (n : ℕ) (p : ℕ+)

/-- **Measured speedup.** At fixed total input size `n`, divide the one-processor reference
time by the elapsed time on `p` processors.

Source: V. Weaver, *ECE 574: Cluster Computing*, Lecture 3, University of Maine, 4 February 2021,
slides “Scalability” and “Strong Scaling”.
<https://web.eece.maine.edu/~vweaver/classes/ece574_2021s/ece574_lec03.pdf> -/
noncomputable def speedup : ℝ := timing.elapsed n 1 / timing.elapsed n p

/-- **Strong-scaling efficiency.** At fixed total input size `n`, divide the measured speedup
by the number of processors. This is a fraction, not a percentage.

Source: V. Weaver, *ECE 574: Cluster Computing*, Lecture 3, University of Maine, 4 February 2021,
slide “Strong Scaling”.
<https://web.eece.maine.edu/~vweaver/classes/ece574_2021s/ece574_lec03.pdf> -/
noncomputable def strongEfficiency : ℝ := timing.speedup n p / (p : ℕ)

/-- **Weak-scaling efficiency.** At fixed input size `n` per processor, divide the
one-processor time at total input size `n` by the time on `p` processors at total input
size `p * n`. There is no additional division by the processor count.

Source: V. Weaver, *ECE 574: Cluster Computing*, Lecture 3, University of Maine, 4 February 2021,
slide “Weak Scaling”.
<https://web.eece.maine.edu/~vweaver/classes/ece574_2021s/ece574_lec03.pdf> -/
noncomputable def weakEfficiency : ℝ := timing.elapsed n 1 / timing.elapsed ((p : ℕ) * n) p

/-- **Strong efficiency in terms of times.** Divide the reference time by the product of
processor count and parallel elapsed time, both runs at total input size `n`. -/
theorem strongEfficiency_eq_div_mul :
    timing.strongEfficiency n p = timing.elapsed n 1 / ((p : ℕ) * timing.elapsed n p) := by
  rw [strongEfficiency, speedup, div_div, mul_comm (timing.elapsed n p)]

/-- **Speedup is positive.** Both runs use strictly positive times. -/
theorem speedup_pos : 0 < timing.speedup n p :=
  div_pos (timing.elapsed_pos n 1) (timing.elapsed_pos n p)

/-- **Strong-scaling efficiency is positive.** The speedup and processor count are positive. -/
theorem strongEfficiency_pos : 0 < timing.strongEfficiency n p :=
  div_pos (timing.speedup_pos n p) (Nat.cast_pos.mpr p.pos)

/-- **Weak-scaling efficiency is positive.** The reference and scaled runs have positive times. -/
theorem weakEfficiency_pos : 0 < timing.weakEfficiency n p :=
  div_pos (timing.elapsed_pos n 1) (timing.elapsed_pos ((p : ℕ) * n) p)

/-- **One-processor speedup.** At one processor, the speedup is `1` because the reference
run is compared with itself. -/
@[simp] theorem speedup_one : timing.speedup n 1 = 1 := by
  exact div_self (timing.elapsed_pos n 1).ne'

/-- **One-processor strong-scaling efficiency.** At one processor, the strong-scaling
efficiency is `1`: the reference speedup is `1` and the processor count is `1`. -/
@[simp] theorem strongEfficiency_one : timing.strongEfficiency n 1 = 1 := by
  simp [strongEfficiency]

/-- **One-processor weak-scaling efficiency.** At one processor, the weak-scaling efficiency
is `1`: the total input size is unchanged, so the reference run is compared with itself. -/
@[simp] theorem weakEfficiency_one : timing.weakEfficiency n 1 = 1 := by
  simpa [weakEfficiency, speedup] using timing.speedup_one n

/-- **Ideal strong speedup.** The speedup equals the processor count exactly when elapsed
time at fixed total input size drops by that factor. -/
theorem speedup_eq_count_iff :
    timing.speedup n p = (p : ℕ) ↔
      timing.elapsed n p = timing.elapsed n 1 / (p : ℕ) := by
  have hp : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.pos
  rw [speedup, div_eq_iff (timing.elapsed_pos n p).ne', eq_div_iff hp.ne', mul_comm]
  exact eq_comm

/-- **Ideal strong-scaling efficiency.** Efficiency is `1` exactly when elapsed time
at fixed total input size is the reference time divided by the processor count. -/
theorem strongEfficiency_eq_one_iff :
    timing.strongEfficiency n p = 1 ↔
      timing.elapsed n p = timing.elapsed n 1 / (p : ℕ) := by
  have hp : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.pos
  rw [strongEfficiency, div_eq_iff hp.ne', one_mul, speedup_eq_count_iff]

/-- **Ideal weak-scaling efficiency.** Efficiency is `1` exactly when the scaled input on
`p` processors takes the same time as the base input on one processor. -/
theorem weakEfficiency_eq_one_iff :
    timing.weakEfficiency n p = 1 ↔ timing.elapsed ((p : ℕ) * n) p = timing.elapsed n 1 := by
  rw [weakEfficiency, div_eq_iff (timing.elapsed_pos ((p : ℕ) * n) p).ne', one_mul]
  exact eq_comm

end ParallelTiming
end Cslib.Algorithms.Lean.Parallel
