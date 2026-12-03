/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ImmigrationDeath
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Immigration–death model of mosquito abundance and its fadeout probability

The number `M(t)` of adult mosquitoes in an area is modelled as an immigration–death chain on
`ℕ`: adults are recruited at rate `λ(R, T) > 0`, which depends on the rainfall `R` and the
temperature `T`, and each adult dies at rate `μ(T) > 0`, so `M → M + 1` at rate `λ` and
`M → M - 1` at rate `μ M`. The chain enters through its one-dimensional laws: `P t` is a
probability law on `ℕ`, the law of `M(t)`, and the masses `P t {n}` solve the Kolmogorov forward
equations of the chain started at `M(0) = m₀` (`ProbabilityTheory.IsImmigrationDeathForward`).
`MathlibExt.Probability.Process.ImmigrationDeath` solves these equations and proves that, for
`μ > 0`, their solution is unique among the bounded ones.

## Main result

* `immigrationDeath_fadeout`: under these hypotheses, the generating function
  `E z^{M(t)} = (1 + (z - 1) e^{-μ t})^{m₀} exp ((λ / μ)(z - 1)(1 - e^{-μ t}))` for every `t ≥ 0`
  and every complex `z` with `|z| ≤ 1`; `P t` converges weakly, that is `M(t)` converges in
  distribution, to the Poisson law with mean `λ / μ`, whatever `m₀`; the probability `P t {0}` of
  no adult mosquitoes tends to `e^{-λ/μ}`; and, for every factor `κ(T)` that does not depend on
  rainfall, a Ross–Macdonald-type `R₀ = κ(T) M` evaluated at the mean `λ(R, T) / μ(T)` of the
  limit law is `(κ(T) / μ(T)) λ(R, T)`, at every rainfall `R` and temperature `T`.

## References

* P. E. Parham and E. Michael, *Modeling the effects of weather and climate change on malaria
  transmission*, Environ. Health Perspect. 118 (2010), 620–626, Materials and Methods
  (Equation 1) and Results, "Anopheles mosquito population dynamics" and "R0 under static
  environmental conditions".
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal Nat

namespace Domains.Biology.Epidemiology.MosquitoAbundance

-- On `ℕ`, convergence of the mass of every state gives weak convergence of probability measures.
private lemma tendsto_of_tendsto_singleton {μs : ℝ → ProbabilityMeasure ℕ}
    {μ : ProbabilityMeasure ℕ} (h : ∀ n, Tendsto (fun t => μs t {n}) atTop (𝓝 (μ {n}))) :
    Tendsto μs atTop (𝓝 μ) := by
  refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
    (S := {s : Set ℕ | s.Subsingleton}) (fun s hs u _ _ => hs.anti Set.inter_subset_left)
    (fun s _ => MeasurableSet.of_discrete)
    (fun u _ x hx => ⟨{x}, Set.subsingleton_singleton, by simp [nhds_discrete], by simpa using hx⟩)
    fun s hs => ?_
  rcases hs.eq_empty_or_singleton with rfl | ⟨n, rfl⟩
  · simp
  · exact h n

/-- **Immigration–death model of mosquito abundance and its fadeout probability.** Let the
recruitment rate `λ(R, T) > 0` (`lam R T`) of adult mosquitoes depend on the rainfall `R` and the
temperature `T`, and their per-capita mortality `μ(T) > 0` (`mu T`) on the temperature. Fix `R`,
`T` and an initial number `m₀` of adults, and write `λ = λ(R, T)` and `μ = μ(T)`. Let `P t`, for
real `t`, be probability laws on `ℕ`, the laws of the number `M(t)` of adults, whose masses solve
the Kolmogorov forward equations of the immigration–death chain with transitions `M → M + 1` at
rate `λ` and `M → M - 1` at rate `μ M`, started at `m₀` (`IsImmigrationDeathForward`): `P 0` is
the point mass at `m₀` and, for every state `n` and every `t ≥ 0`,
`d/dt P t {n} = λ P t {n - 1} + μ (n + 1) P t {n + 1} - (λ + μ n) P t {n}`, with no first term at
`n = 0` and a right derivative at `t = 0`. Then:

1. for every `t ≥ 0` and every complex `z` with `|z| ≤ 1`, the generating function is
   `E z^{M(t)} = ∫ z^n dP t = (1 + (z - 1) e^{-μ t})^{m₀} exp ((λ / μ)(z - 1)(1 - e^{-μ t}))`;
2. as `t → ∞`, `P t` converges weakly to the Poisson law with mean `λ / μ`, that is `M(t)`
   converges in distribution to it, whatever `m₀`;
3. the probability of no adult mosquitoes tends to `e^{-λ(R, T)/μ(T)}`: `P t {0} → e^{-λ/μ}`;
4. at every rainfall `R'` and temperature `T'`, put the climatic equilibrium mean of `M`, the mean
   of the Poisson law with mean `λ(R', T') / μ(T')`, into a Ross–Macdonald-type basic
   reproduction number `R₀ = κ(T') M`, proportional to the vector abundance `M` with a factor
   `κ(T')` that does not depend on rainfall: then `R₀ = (κ(T') / μ(T')) λ(R', T')`, so `R₀`
   depends on rainfall only through `λ`.

Source: P. E. Parham and E. Michael, *Modeling the effects of weather and climate change on
malaria transmission*, Environ. Health Perspect. 118 (2010), 620–626: Results, "Anopheles mosquito
population dynamics", for the chain with birth rate `λ(R, T)` and per-capita death rate `μ(T)`,
the Poisson limit with mean `λ(R, T)/μ(T)` independent of the initial condition (item 2) and the
probability `exp[-λ(R, T)/μ(T)]` of extinction, used as the fadeout probability (item 3); Results,
"R0 under static environmental conditions", with Equation 1 of Materials and Methods, for
`R₀ ∝ M ∝ λ` at the equilibrium `λ(R, T)/μ(T)` (item 4). The generating function (item 1) is not
stated in the main text, which refers to its Supplemental Material for its stochastic population
model; describing the chain by the forward equations of its laws is original to this
formalization. -/
public theorem immigrationDeath_fadeout {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ}
    (hlam : ∀ R T, 0 < lam R T) (hmu : ∀ T, 0 < mu T) (R T : ℝ) (m₀ : ℕ)
    (P : ℝ → ProbabilityMeasure ℕ)
    (hP : IsImmigrationDeathForward (lam R T) (mu T) m₀ fun t n => (P t {n} : ℝ)) :
    (∀ t, 0 ≤ t → ∀ z : ℂ, ‖z‖ ≤ 1 →
      ∫ n, z ^ n ∂(P t : Measure ℕ) =
        (1 + (z - 1) * Real.exp (-(mu T * t))) ^ m₀ *
          Complex.exp (lam R T / mu T * (z - 1) * (1 - Real.exp (-(mu T * t))))) ∧
    Tendsto P atTop (𝓝 ⟨poissonMeasure (lam R T / mu T).toNNReal, inferInstance⟩) ∧
    Tendsto (fun t => (P t {0} : ℝ)) atTop (𝓝 (Real.exp (-(lam R T / mu T)))) ∧
    ∀ (κ : ℝ → ℝ) (R' T' : ℝ),
      κ T' * ∫ n, (n : ℝ) ∂poissonMeasure (lam R' T' / mu T').toNNReal =
        κ T' / mu T' * lam R' T' := by
  have hγ : 0 < mu T := hmu T
  have hr : 0 ≤ lam R T / mu T := div_nonneg (hlam R T).le hγ.le
  have hmass : ∀ t, 0 ≤ t → ∀ n, (P t {n} : ℝ) = immigrationDeathLaw (lam R T) (mu T) m₀ t n :=
    fun t ht n => congr_fun (hP.eq_immigrationDeathLaw hγ (C := 1)
      (fun s k _ => by simp) ht) n
  have hlim : ∀ n, Tendsto (fun t => (P t {n} : ℝ)) atTop
      (𝓝 (Real.exp (-(lam R T / mu T)) * (lam R T / mu T) ^ n / n !)) := fun n =>
    (tendsto_immigrationDeathLaw hγ (lam R T) m₀ n).congr'
      ((eventually_ge_atTop 0).mono fun t ht => (hmass t ht n).symm)
  refine ⟨fun t ht z hz => ?_, ?_, ?_, fun κ R' T' => ?_⟩
  · have hint : Integrable (fun n : ℕ => z ^ n) (P t : Measure ℕ) := by
      refine Integrable.of_bound (.of_discrete) 1 (ae_of_all _ fun n => ?_)
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg z) hz
    rw [integral_countable hint, ← (hasSum_immigrationDeathLaw_mul_pow _ _ m₀ t z).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [ProbabilityMeasure.measureReal_eq_coe_coeFn, hmass t ht n, Complex.real_smul]
  · refine tendsto_of_tendsto_singleton fun n => ?_
    rw [← NNReal.tendsto_coe]
    convert hlim n using 2
    rw [ProbabilityMeasure.mk_apply, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def,
      poissonMeasure_real_singleton, Real.coe_toNNReal _ hr]
  · simpa using hlim 0
  · rw [integral_natCast_poissonMeasure,
      Real.coe_toNNReal _ (div_nonneg (hlam R' T').le (hmu T').le)]
    ring

end Domains.Biology.Epidemiology.MosquitoAbundance
