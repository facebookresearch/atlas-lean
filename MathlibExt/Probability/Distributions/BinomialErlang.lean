/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erlang laws and their binomial mixtures

For `k ∈ ℕ` and a rate `r`, `erlangMeasure k r` is the image of the product of `k` copies of the
exponential law of rate `r` under the sum of the coordinates. For `z ∈ ℕ`, a success probability
`p` and a rate `r`, `binomialErlangMeasure z p r` is the mixture
`∑_{k=0}^{z} C(z, k) p^k (1 - p)^{z-k} · erlangMeasure k r` of these laws with binomial weights.
Nicholson and Antal describe the law of the limit `W` of a growing branching population as that
of a sum of `K` independent exponential variables, with `K` binomial (their Theorem 3).

## Main results

* `ProbabilityTheory.isProbabilityMeasure_erlangMeasure`: for every rate `r > 0`,
  `erlangMeasure k r` is a probability measure.
* `ProbabilityTheory.isProbabilityMeasure_binomialErlangMeasure`: for every success probability
  `0 ≤ p ≤ 1` and every rate `r > 0`, `binomialErlangMeasure z p r` is a probability measure.

## References

* M. D. Nicholson, T. Antal, "Competing evolutionary paths in growing populations with
  applications to multidrug resistance", *PLoS Computational Biology* 15(4) (2019) e1006866,
  Materials and methods, Theorem 3, <https://doi.org/10.1371/journal.pcbi.1006866>.
-/

open MeasureTheory Finset

namespace ProbabilityTheory

@[expose] public section

noncomputable section

/-- **Erlang law.** For `k ∈ ℕ` and a rate `r`, the law of the sum of `k` independent
exponential random variables of rate `r`: the image of the product of `k` copies of
`expMeasure r` under `x ↦ ∑ i, x i`. For `k = 0` it is the image of the one-point product
measure under the zero map.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Materials and methods, Theorem 3 (`W` is a sum of independent exponential variables). -/
def erlangMeasure (k : ℕ) (r : ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin k => expMeasure r).map fun x => ∑ i, x i

/-- **Binomial–Erlang mixture.** For `z ∈ ℕ`, a success probability `p` and a rate `r`, the
mixture `∑_{k=0}^{z} C(z, k) p^k (1 - p)^{z-k} · erlangMeasure k r` of Erlang laws with binomial
weights. Each weight enters through `ENNReal.ofReal`, so a negative weight counts as `0`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Materials and methods, Theorem 3 (`W` is a sum of `K` independent exponential variables with
parameter `λ/α`, where `K` is binomial with `z` trials and success probability `λ/α`). -/
def binomialErlangMeasure (z : ℕ) (p r : ℝ) : Measure ℝ :=
  ∑ k ∈ range (z + 1),
    ENNReal.ofReal ((z.choose k : ℝ) * p ^ k * (1 - p) ^ (z - k)) • erlangMeasure k r

/-- **Erlang laws are probability measures.** For every `k ∈ ℕ` and every rate `r > 0`, the law
of the sum of `k` independent exponential variables of rate `r` is a probability measure.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Materials and methods, Theorem 3 (`W` is a sum of independent exponential variables). -/
theorem isProbabilityMeasure_erlangMeasure (k : ℕ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (erlangMeasure k r) := by
  have := isProbabilityMeasure_expMeasure hr
  unfold erlangMeasure
  infer_instance

/-- **The binomial–Erlang mixture is a probability measure.** For every `z ∈ ℕ`, every success
probability `0 ≤ p ≤ 1` and every rate `r > 0`, the mixture
`∑_{k=0}^{z} C(z, k) p^k (1 - p)^{z-k} · erlangMeasure k r` has total mass `1`.

Source: M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866,
Materials and methods, Theorem 3 (the law of `W`). -/
theorem isProbabilityMeasure_binomialErlangMeasure (z : ℕ) {p r : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hr : 0 < r) : IsProbabilityMeasure (binomialErlangMeasure z p r) := by
  constructor
  have hq : 0 ≤ 1 - p := by linarith
  have hw : ∀ k ∈ range (z + 1), 0 ≤ (z.choose k : ℝ) * p ^ k * (1 - p) ^ (z - k) :=
    fun k _ => by positivity
  have hsum : ∑ k ∈ range (z + 1), (z.choose k : ℝ) * p ^ k * (1 - p) ^ (z - k) = 1 := by
    calc ∑ k ∈ range (z + 1), (z.choose k : ℝ) * p ^ k * (1 - p) ^ (z - k)
        = ∑ m ∈ range (z + 1), p ^ m * (1 - p) ^ (z - m) * (z.choose m : ℝ) :=
          Finset.sum_congr rfl fun k _ => by ring
      _ = (p + (1 - p)) ^ z := (add_pow p (1 - p) z).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hE : ∀ k, erlangMeasure k r Set.univ = 1 := fun k => by
    have := isProbabilityMeasure_erlangMeasure k hr
    exact measure_univ
  simp only [binomialErlangMeasure, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hE, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hw, hsum, ENNReal.ofReal_one]

end

end

end ProbabilityTheory
