/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.PoissonWeakConvergence
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Algebra.InfiniteSum.Ring


/-! # Poisson equilibrium of multiplicative mutation–selection balance

In an infinite, strictly asexual haploid population with discrete, non-overlapping
generations, multiplicative fitness `(1 - s)^k` with `0 < s < 1`, and independent
Poisson mutation of mean `U > 0` after selection, the Poisson law of mean `U / s`
is an equilibrium of the census taken after mutation and before selection.

This module provides the fitness function `fitness`, the selection reweighting
`select`, the one-generation operator `generation`, and the main result
`poisson_mutation_selection_equilibrium`: the Poisson law of mean `U / s` is a
fixed point of `generation`, the mean fitness is `exp (-U)` independently of `s`,
and the mutation-free class has frequency `exp (-(U / s))`.

Sources: T. Johnson, "The approach to mutation–selection balance in an infinite asexual
population, and the evolution of mutation rates", Proc. R. Soc. Lond. B 266 (1999),
2389–2397, Sections 2(a)–(c), 3(a)(i), and 4(a), DOI 10.1098/rspb.1999.0936;
M. Kimura and T. Maruyama, "The mutational load with epistatic gene interactions in fitness",
Genetics 54 (1966), 1337–1351, Section 3, DOI 10.1093/genetics/54.6.1337.
-/

@[expose] public section

namespace WantedExt.Biology.PoissonMutationSelectionWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.PoissonWeakConvergence
open scoped NNReal ENNReal

/-- Multiplicative fitness `(1 - s)^k` of a haploid individual carrying `k` deleterious mutations: each mutation multiplies fitness by `1 - s`. -/
noncomputable def fitness (s : ℝ) (k : ℕ) : ℝ := (1 - s) ^ k

/-- Selection reweights the census law by fitness divided by its mean.
The equilibrium statement ensures that this mean is positive and the fitness is integrable. -/
noncomputable def select (s : ℝ) (μ : Measure ℕ) : Measure ℕ :=
  μ.withDensity (fun k => ENNReal.ofReal (fitness s k / ∫ j, fitness s j ∂μ))

/-- One generation: selection, then independent Poisson additions of mean `U`.
The product measure makes the new mutations independent of the selected count;
natural-number addition retains every existing mutation. The census is after mutation. -/
noncomputable def generation (U s : ℝ) (μ : Measure ℕ) : Measure ℕ :=
  Measure.map (fun p : ℕ × ℕ => p.1 + p.2)
    ((select s μ).prod (poissonMeasure (Real.toNNReal U)))

/-- Unfolding equation for `fitness`. -/
private lemma fitness_eq (s : ℝ) (k : ℕ) : fitness s k = (1 - s) ^ k := rfl

/-- The fitness-weighted Poisson series sums to `exp (-U)`. -/
private lemma hasSum_fitness_poisson (U s : ℝ) (hs : 0 < s) :
    HasSum (fun n : ℕ => Real.exp (-(U / s)) * (U / s) ^ n / Nat.factorial n * (1 - s) ^ n)
      (Real.exp (-U)) := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hmul0 : s * (U / s) = U := by
    rw [mul_comm]
    exact div_mul_cancel₀ U hs0
  have hbase := NormedSpace.expSeries_div_hasSum_exp ((1 - s) * (U / s) : ℝ)
  simp only [← Real.exp_eq_exp_ℝ] at hbase
  have hval : Real.exp (-(U / s)) * Real.exp ((1 - s) * (U / s)) = Real.exp (-U) := by
    rw [← Real.exp_add]
    congr 1
    linear_combination -hmul0
  have hmul := hbase.mul_left (Real.exp (-(U / s)))
  rw [hval] at hmul
  refine HasSum.congr_fun hmul (fun n => ?_)
  rw [mul_pow]
  ring

/-- The norm of fitness is fitness itself, since `1 - s > 0`. -/
private lemma norm_fitness (s : ℝ) (hs1 : s < 1) (n : ℕ) :
    ‖fitness s n‖ = (1 - s) ^ n := by
  have h1s : (0 : ℝ) ≤ 1 - s := by linarith
  rw [fitness_eq, norm_pow, Real.norm_eq_abs, abs_of_nonneg h1s]

/-- In an infinite, strictly asexual haploid population with discrete, non-overlapping
generations, multiplicative fitness `(1 - s)^k` with `0 < s < 1`, and independent Poisson
mutation of mean `U > 0` after selection, the Poisson law of mean `U / s` is an equilibrium.
The census is after mutation and before selection. Selection is normalized, mean fitness
is `exp (-U)` independently of `s`, and mutation-free frequency is `exp (-(U / s))`.

The natural-count census law is connected to `poissonProbMeasure` by pushforward along
`Nat.cast`. Selection maps `Po(U / s)` to `Po((1 - s) U / s)`, and the sum with an independent
`Po(U)` is `Po(U / s)` by `ProbabilityTheory.IndepFun.hasLaw_add_poissonMeasure`.

Sources: T. Johnson, "The approach to mutation–selection balance in an infinite asexual
population, and the evolution of mutation rates", Proc. R. Soc. Lond. B 266 (1999),
2389–2397, Sections 2(a)–(c), 3(a)(i), and 4(a), DOI 10.1098/rspb.1999.0936;
M. Kimura and T. Maruyama, "The mutational load with epistatic gene interactions in fitness",
Genetics 54 (1966), 1337–1351, Section 3, DOI 10.1093/genetics/54.6.1337. -/
public theorem poisson_mutation_selection_equilibrium
    (U s : ℝ) (hU : 0 < U) (hs : 0 < s) (hs_one : s < 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hpoisson : Measure.map (Nat.cast : ℕ → ℝ) μ =
      (poissonProbMeasure (Real.toNNReal (U / s)) : Measure ℝ)) :
    Integrable (fitness s) μ ∧
    0 < (∫ k, fitness s k ∂μ) ∧
    IsProbabilityMeasure (select s μ) ∧
    generation U s μ = μ ∧
    Measure.map (Nat.cast : ℕ → ℝ) (generation U s μ) =
      (poissonProbMeasure (Real.toNNReal (U / s)) : Measure ℝ) ∧
    (∫ k, fitness s k ∂μ) = Real.exp (-U) ∧
    μ.real {0} = Real.exp (-(U / s))
    := by
  have hUspos : (0 : ℝ) < U / s := by positivity
  have hUscoe : ((Real.toNNReal (U / s) : ℝ≥0) : ℝ) = U / s :=
    Real.coe_toNNReal _ (le_of_lt hUspos)
  have h1s : (0 : ℝ) < 1 - s := by linarith
  have hSelnn : (0 : ℝ) ≤ (1 - s) * (U / s) := mul_nonneg (le_of_lt h1s) (le_of_lt hUspos)
  have hSelcoe : ((Real.toNNReal ((1 - s) * (U / s)) : ℝ≥0) : ℝ) = (1 - s) * (U / s) :=
    Real.coe_toNNReal _ hSelnn
  have hU' : ((Real.toNNReal U : ℝ≥0) : ℝ) = U := Real.coe_toNNReal _ (le_of_lt hU)
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hmul0 : s * (U / s) = U := by
    rw [mul_comm]
    exact div_mul_cancel₀ U hs0
  have hrfl : (poissonProbMeasure (Real.toNNReal (U / s)) : Measure ℝ) =
      Measure.map (Nat.cast : ℕ → ℝ) (poissonMeasure (Real.toNNReal (U / s))) := rfl
  have hMuEq : μ = poissonMeasure (Real.toNNReal (U / s)) :=
    (MeasurableEmbedding.natCast (α := ℝ)).map_injective (by rw [hpoisson, hrfl])
  have hHasSum := hasSum_fitness_poisson U s hs
  have hmeanP : ∫ j, fitness s j ∂poissonMeasure (Real.toNNReal (U / s)) = Real.exp (-U) := by
    rw [integral_poissonMeasure]
    simp_rw [hUscoe, smul_eq_mul]
    exact hHasSum.tsum_eq
  have hmean : (∫ k, fitness s k ∂μ) = Real.exp (-U) := by
    rw [hMuEq]
    exact hmeanP
  have hInt : Integrable (fitness s) μ := by
    rw [hMuEq, integrable_poissonMeasure_iff]
    simp_rw [hUscoe, norm_fitness s hs_one]
    exact hHasSum.summable
  have hk : ∀ k : ℕ, ((Nat.factorial k : ℕ) : ℝ) ≠ 0 := fun k => ne_of_gt (by
    exact_mod_cast Nat.factorial_pos k)
  have heU : Real.exp (-U) ≠ 0 := (Real.exp_pos _).ne'
  have hselect : select s μ = poissonMeasure (Real.toNNReal ((1 - s) * (U / s))) := by
    rw [Measure.ext_iff_singleton]
    intro k
    unfold select
    rw [hMuEq, hmeanP]
    simp only [poissonMeasure]
    simp_rw [withDensity_sum, withDensity_smul_measure, dirac_withDensity, ← mul_smul,
      Measure.sum_smul_dirac_singleton]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp_rw [hUscoe, hSelcoe, fitness_eq]
    have hexp : (-((1 - s) * (U / s)) : ℝ) = -(U / s) + U := by
      linear_combination hmul0
    rw [hexp, Real.exp_add, mul_pow, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (hk k) heU) (hk k)]
    have hee : Real.exp U * Real.exp (-U) = 1 := by
      rw [← Real.exp_add]
      simp
    linear_combination (-(Real.exp (-(U / s)) * (U / s) ^ k * (1 - s) ^ k *
      (Nat.factorial k : ℝ))) * hee
  have hselectP : IsProbabilityMeasure (select s μ) := by
    rw [hselect]
    infer_instance
  have hadd : Real.toNNReal ((1 - s) * (U / s)) + Real.toNNReal U =
      Real.toNNReal (U / s) := by
    rw [← NNReal.coe_inj]
    push_cast [hSelcoe, hU', hUscoe]
    linear_combination -hmul0
  have hindep : IndepFun Prod.fst Prod.snd
      ((select s μ).prod (poissonMeasure (Real.toNNReal U))) := by
    rw [hselect]
    exact indepFun_prod measurable_id measurable_id
  have hX : HasLaw Prod.fst (poissonMeasure (Real.toNNReal ((1 - s) * (U / s))))
      ((select s μ).prod (poissonMeasure (Real.toNNReal U))) :=
    ⟨measurable_fst.aemeasurable, by simp [hselect]⟩
  have hY : HasLaw Prod.snd (poissonMeasure (Real.toNNReal U))
      ((select s μ).prod (poissonMeasure (Real.toNNReal U))) :=
    ⟨measurable_snd.aemeasurable, by simp [hselect]⟩
  have hsumLaw := hindep.hasLaw_add_poissonMeasure hX hY
  have hgen : generation U s μ = μ := by
    have hmap := hsumLaw.map_eq
    rw [hadd] at hmap
    change Measure.map (fun p : ℕ × ℕ => p.1 + p.2)
      ((select s μ).prod (poissonMeasure (Real.toNNReal U))) = μ
    conv_rhs => rw [hMuEq]
    exact hmap
  have hzero : μ.real {0} = Real.exp (-(U / s)) := by
    have hfact : Nat.factorial 0 = 1 := rfl
    rw [hMuEq, poissonMeasure_real_singleton, hUscoe, pow_zero, mul_one, hfact, Nat.cast_one,
      div_one]
  exact ⟨hInt, by rw [hmean]; exact Real.exp_pos _, hselectP, hgen,
    by rw [hgen]; exact hpoisson, hmean, hzero⟩

end WantedExt.Biology.PoissonMutationSelectionWanted
