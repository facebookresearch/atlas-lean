/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonRace
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Tests for Poisson races and Poisson-sampled cell counts

Concrete instances of the race bounds, including the boundary case where the Chernoff bound is
attained and a case showing that its hypothesis `b ≤ a` cannot be dropped, and instances of the
two splitting theorems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace MathlibExtTest.Probability.Distributions.PoissonRace

/-- **Race of two zero-rate counts.** Both counts are `0`, so `X ≤ Y` surely.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Appendix A (Poisson races). -/
theorem race_zero_rates :
    ((poissonMeasure 0).prod (poissonMeasure 0)) {z : ℕ × ℕ | z.1 ≤ z.2} = 1 := by
  rw [poissonMeasure_zero, Measure.dirac_prod_dirac,
    Measure.dirac_apply_of_mem (show ((0 : ℕ), (0 : ℕ)) ∈ {z : ℕ × ℕ | z.1 ≤ z.2} from
      le_refl (0 : ℕ))]

/-- **The race bound at zero rates.** At `a = b = 0` the bound `exp (-(√a - √b)²) = 1` is
attained.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Appendix A (Poisson races). -/
theorem poissonRace_le_zero :
    ((poissonMeasure 0).prod (poissonMeasure 0)) {z : ℕ × ℕ | z.1 ≤ z.2} ≤
      ENNReal.ofReal (exp (-(√((0 : NNReal) : ℝ) - √((0 : NNReal) : ℝ)) ^ 2)) :=
  poissonRace_le le_rfl

example : ENNReal.ofReal (exp (-(√((0 : NNReal) : ℝ) - √((0 : NNReal) : ℝ)) ^ 2)) = 1 := by
  simp

/-- **The race bound needs `b ≤ a`.** With `a = 0` and `b = 1`, `P(X ≤ Y) = 1 > e⁻¹`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Appendix A (Poisson races). -/
theorem race_bound_fails_without_hypothesis :
    ¬ ((poissonMeasure 0).prod (poissonMeasure 1)) {z : ℕ × ℕ | z.1 ≤ z.2} ≤
      ENNReal.ofReal (exp (-(√((0 : NNReal) : ℝ) - √((1 : NNReal) : ℝ)) ^ 2)) := by
  have h1 : ((poissonMeasure 0).prod (poissonMeasure 1)) {z : ℕ × ℕ | z.1 ≤ z.2} = 1 := by
    rw [poissonMeasure_zero, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left
      (Set.to_countable _).measurableSet]
    have : (Prod.mk (0 : ℕ)) ⁻¹' {z : ℕ × ℕ | z.1 ≤ z.2} = Set.univ := by
      ext y
      simp
    rw [this, measure_univ]
  rw [h1, NNReal.coe_zero, NNReal.coe_one, Real.sqrt_zero, Real.sqrt_one]
  intro h
  have h2 : ENNReal.ofReal (exp (-(0 - 1) ^ 2)) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    norm_num
  exact absurd (h.trans_lt h2) (lt_irrefl 1)

/-- **The tie bound at zero rates.** At `a = b = 0` the tie bound is `e⁻⁴`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Appendix A (Poisson races). -/
theorem le_poissonTie_zero :
    ENNReal.ofReal (exp (-4)) ≤
      ((poissonMeasure 0).prod (poissonMeasure 0)) {z : ℕ × ℕ | z.1 = z.2} := by
  have h := le_poissonTie 0 0
  simp only [NNReal.coe_zero, Real.sqrt_zero, sub_zero, mul_zero, zero_add, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [show -(0 : ℝ) ^ 2 = 0 by norm_num, exp_zero, exp_neg, one_div]

/-- **The tie bound at unit rates.** At `a = b = 1` the tie bound is `1 / (2 e⁴)`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Appendix A (Poisson races). -/
theorem le_poissonTie_one :
    ENNReal.ofReal (1 / (exp 4 * 2)) ≤
      ((poissonMeasure 1).prod (poissonMeasure 1)) {z : ℕ × ℕ | z.1 = z.2} := by
  have h := le_poissonTie 1 1
  simp only [NNReal.coe_one, Real.sqrt_one, sub_self, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  norm_num

/-- **Group totals over `Bool`.** The `true` coordinate against the `false` coordinate.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section IV-A, proof of Theorem 4.1. -/
theorem map_sums_bool (r : Bool → NNReal) :
    (Measure.pi fun i => poissonMeasure (r i)).map
        (fun N : Bool → ℕ => (∑ i with i = true, N i, ∑ i with ¬ i = true, N i)) =
      (poissonMeasure (∑ i with i = true, r i)).prod
        (poissonMeasure (∑ i with ¬ i = true, r i)) :=
  map_sums_pi_poissonMeasure r (· = true)

example (r : Bool → NNReal) : ∑ i with i = true, r i = r true := by
  rw [Finset.sum_filter, Fintype.sum_bool]
  simp

/-- **Poisson sampling of a point mass.** A `Po(2)` number of points all equal to `true`; the
`false` count has rate `0`.

Source: G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput
mate-pair reads*, arXiv:1502.01975 (2015), Section III. -/
theorem bind_histogram_dirac :
    (poissonMeasure 2).bind
        (fun N => (Measure.pi fun _ : Fin N => Measure.dirac true).map
          (fun (x : Fin N → Bool) c => Finset.card {j | x j = c})) =
      Measure.pi fun c => poissonMeasure (2 * ((Measure.dirac true).real {c}).toNNReal) :=
  poissonMeasure_bind_histogram 2 _

example : (2 : NNReal) * ((Measure.dirac true).real {false}).toNNReal = 0 := by
  simp

example : (2 : NNReal) * ((Measure.dirac true).real {true}).toNNReal = 2 := by
  simp

end MathlibExtTest.Probability.Distributions.PoissonRace
