/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.PoissonWeakConvergence
public import MathlibExt.Probability.Distributions.PoissonKernel
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Poisson equilibrium of multiplicative mutation–selection balance -/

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

/-- In an infinite, strictly asexual haploid population with discrete, non-overlapping
generations, multiplicative fitness `(1 - s)^k`, and independent Poisson mutation of
mean `U > 0` after selection, the Poisson law of mean `U / s` is an equilibrium.
The census is after mutation and before selection. Selection is normalized, mean fitness
is `exp (-U)` independently of `s`, and mutation-free frequency is `exp (-(U / s))`.

The natural-count census law is connected to `poissonProbMeasure` by pushforward along
`Nat.cast`. Independent Poisson addition is covered by
`ProbabilityTheory.iIndepFun.hasLaw_sum_poissonMeasure`; no prerequisite is assumed.

Sources: T. Johnson, "The approach to mutation–selection balance in an infinite asexual
population, and the evolution of mutation rates", Proc. R. Soc. Lond. B 266 (1999),
2389–2397, Sections 2(a)–(c), 3(a)(i), and 4(a), DOI 10.1098/rspb.1999.0936;
M. Kimura and T. Maruyama, "The mutational load with epistatic gene interactions in fitness",
Genetics 54 (1966), 1337–1351, Section 3, DOI 10.1093/genetics/54.6.1337. -/
theorem_wanted poisson_mutation_selection_equilibrium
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

end WantedExt.Biology.PoissonMutationSelectionWanted
