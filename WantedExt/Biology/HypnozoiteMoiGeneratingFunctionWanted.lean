/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Hypnozoite burden and multiplicity of infection

The within-host countable-state model and its joint probability generating function.
-/

@[expose] public section

namespace WantedExt.Biology.HypnozoiteMoiGeneratingFunctionWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-- **Hypnozoite batch law.** The hypnozoite batch deposited by one bite has geometric law
of mean `ν`: its mass at `k` is `1 / (ν + 1) * (ν / (ν + 1)) ^ k`, including a zero batch.
At `ν = 0` this is the point mass at zero. -/
noncomputable def batchLaw (ν : ℝ≥0) : Measure ℕ :=
  geometricMeasure ⟨1 / ((ν : ℝ) + 1),
    div_nonneg zero_le_one (add_nonneg ν.property zero_le_one),
    (div_le_one (add_pos_of_nonneg_of_pos ν.property zero_lt_one)).2
      (le_add_of_nonneg_left ν.property)⟩

/-- **Dormant-hypnozoite probability.** `dormantProb α μ s = Real.exp (-(α + μ) * s)`:
the probability that a hypnozoite is still dormant after elapsed time `s ≥ 0`,
with nonnegative activation and death rates `α` and `μ`. -/
noncomputable def dormantProb (α μ s : ℝ) : ℝ :=
  Real.exp (-(α + μ) * s)

/-- **Ongoing-relapse probability.**
`relapseProb α μ γ s = α / (α + μ - γ) * (Real.exp (-γ * s) - Real.exp (-(α + μ) * s))`:
the probability that a hypnozoite has produced an ongoing relapse after elapsed time
`s ≥ 0`, for nonnegative rates and `α + μ ≠ γ`. When `α + μ = γ`, Lean's division by
zero makes this value `0`; the probability reading needs `α + μ ≠ γ`. -/
noncomputable def relapseProb (α μ γ s : ℝ) : ℝ :=
  α / (α + μ - γ) * (Real.exp (-γ * s) - Real.exp (-(α + μ) * s))

/-- **Single-bite joint generating function.**
`bitePGF ν α μ γ s x y = (1 + (y - 1) * Real.exp (-γ * s)) / (1 + ν * (1 - x) * dormantProb α μ s +
ν * (1 - y) * relapseProb α μ γ s)`:
the joint generating function of dormant hypnozoites and ongoing blood infections
from one bite, for elapsed time `s ≥ 0`, `x,y ∈ [0,1]`, nonnegative rates and `α + μ ≠ γ`.
The primary infection is independent of the geometric batch and its stage transitions. -/
noncomputable def bitePGF (ν : ℝ≥0) (α μ γ s x y : ℝ) : ℝ :=
  (1 + (y - 1) * Real.exp (-γ * s)) /
    (1 + ν * (1 - x) * dormantProb α μ s + ν * (1 - y) * relapseProb α μ γ s)

/-- **Single-bite blood-infection probability.**
`biteBloodProb ν α μ γ s = 1 - (1 - Real.exp (-γ * s)) * ∫ k : ℕ, (1 - relapseProb α μ γ s) ^ k
∂batchLaw ν`:
the probability that one bite still causes blood-stage infection after `s ≥ 0`.
Conditional on batch size `k`, absence of blood infection has probability
`(1 - exp (-γ * s)) * (1 - relapseProb α μ γ s) ^ k`, by independence.
The probability interpretation requires nonnegative rates and `α + μ ≠ γ`. -/
noncomputable def biteBloodProb (ν : ℝ≥0) (α μ γ s : ℝ) : ℝ :=
  1 - (1 - Real.exp (-γ * s)) *
    ∫ k : ℕ, (1 - relapseProb α μ γ s) ^ k ∂batchLaw ν

/-- **Joint PGF of hypnozoite burden and MOI.**
`jointPGF H t x y = ∑' ij : ℕ × ℕ, H ij.1 ij.2 t * x ^ ij.1 * y ^ ij.2`:
the joint probability generating function for a normalized nonnegative host law `H`
at nonnegative time `t`, evaluated at `x,y ∈ [0,1]`. The pair indexes liver burden
and multiplicity of ongoing primary infections plus relapses. -/
noncomputable def jointPGF (H : ℕ → ℕ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  ∑' ij : ℕ × ℕ, H ij.1 ij.2 t * x ^ ij.1 * y ^ ij.2

/-- **Blood-stage infection probability.**
`bloodInfectionProb H t = 1 - ∑' i : ℕ, H i 0 t`:
the current blood-stage infection probability, the complement of the zero-MOB marginal
of a normalized nonnegative host law at nonnegative time `t`. -/
noncomputable def bloodInfectionProb (H : ℕ → ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - ∑' i : ℕ, H i 0 t

/-- **Forward-equation right-hand side.**
`forwardRHS a ν α μ γ IM H i j t = a * IM t * ((if j = 0 then 0 else ∑ k ∈ Finset.range (i + 1),
(batchLaw ν).real {k} * H (i - k) (j - 1) t) - H i j t) + γ * (j + 1) * H i (j + 1) t -
γ * j * H i j t + μ * (i + 1) * H (i + 1) j t - μ * i * H i j t +
(if j = 0 then 0 else α * (i + 1) * H (i + 1) (j - 1) t) - α * i * H i j t`:
the Kolmogorov forward right-hand side of Eq. (20), inflow minus outflow, with the bite
inflow a convolution against `batchLaw ν`. For liver burden `i` and blood multiplicity `j`,
bites have Poisson intensity `a * IM t` and add an independent geometric batch and
one primary infection. Each dormant hypnozoite independently activates at rate `α`
or dies at rate `μ`; each primary infection or relapse clears at rate `γ`.
Incoming transitions from a negative blood multiplicity are absent. -/
noncomputable def forwardRHS (a : ℝ) (ν : ℝ≥0) (α μ γ : ℝ)
    (IM : ℝ → ℝ) (H : ℕ → ℕ → ℝ → ℝ) (i j : ℕ) (t : ℝ) : ℝ :=
  a * IM t *
      ((if j = 0 then 0 else
        ∑ k ∈ Finset.range (i + 1), (batchLaw ν).real {k} * H (i - k) (j - 1) t) -
        H i j t) +
    γ * (j + 1) * H i (j + 1) t - γ * j * H i j t +
    μ * (i + 1) * H (i + 1) j t - μ * i * H i j t +
    (if j = 0 then 0 else α * (i + 1) * H (i + 1) (j - 1) t) - α * i * H i j t

/-- **Generating function of hypnozoite burden and multiplicity of infection.**
For an initially uninfected host, infective bites arrive with Poisson intensity
`a * IM t`. Each bite deposits a geometric batch of mean `ν` and starts one primary
infection; independent hypnozoites activate at rate `α` or die at rate `μ`, and all
blood infections clear at rate `γ`. The normalized host probabilities `H` are specified
by the integral forward equations `hforward` of this countable-state model.

Hypotheses: `a`, `α`, `μ`, `γ` are nonnegative with `α + μ ≠ γ`; the forcing `IM`
is measurable and locally integrable on nonnegative time with values in `[0,1]`;
`H` is a normalized nonnegative law at each nonnegative time, initially concentrated
at `(0, 0)`, evolving by the integral forward equations.

For `t ≥ 0` and `x,y ∈ [0,1]`, their joint PGF is
`exp (-a * ∫ τ in 0..t, IM τ * (1 - bitePGF ν α μ γ (t - τ) x y))`.
The blood-infection marginal has the corresponding exponential formula with the
single-bite blood-infection probability `z`, whose two closed forms are stated below.
The same probabilities satisfy the population forward equations almost everywhere
on positive time. At `ν = 0` liver burden vanishes and the blood count follows the
classical superinfection immigration–death model, with its Poisson law.

Measurable, locally integrable forcing on nonnegative time is made explicit by
`hIMmeas` and `hIMint`. Integral dynamics permit discontinuous forcing and impose
no two-sided derivative at the initial time or probability constraints at negative times.

Source: S. Mehra, J. M. McCaw and P. G. Taylor, "Superinfection and the hypnozoite
reservoir for Plasmodium vivax: a general framework", Journal of Mathematical Biology
88 (2024), article 7, Eqs. (2)–(6), (20)–(24),
https://doi.org/10.1007/s00285-023-02014-3. -/
theorem_wanted hypnozoite_moi_pgf (a : ℝ) (ν : ℝ≥0) (α μ γ : ℝ)
    (IM : ℝ → ℝ) (H : ℕ → ℕ → ℝ → ℝ)
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hγ : 0 ≤ γ)
    (hne : α + μ ≠ γ)
    (hIMmeas : Measurable (fun t : Set.Ici (0 : ℝ) => IM t))
    (hIMrange : ∀ t : ℝ, 0 ≤ t → IM t ∈ Set.Icc 0 1)
    (hIMint : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable IM volume 0 t)
    (hprob : ∀ t : ℝ, 0 ≤ t →
      (∀ i j : ℕ, 0 ≤ H i j t) ∧ HasSum (fun ij : ℕ × ℕ => H ij.1 ij.2 t) 1)
    (hinit : ∀ i j : ℕ, H i j 0 = if i = 0 ∧ j = 0 then 1 else 0)
    (hforward : ∀ (i j : ℕ) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (forwardRHS a ν α μ γ IM H i j) volume 0 t ∧
      H i j t = H i j 0 + ∫ s in 0..t, forwardRHS a ν α μ γ IM H i j s) :
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      jointPGF H t x y = Real.exp
        (-a * ∫ τ in 0..t, IM τ * (1 - bitePGF ν α μ γ (t - τ) x y))) ∧
    (∀ t : ℝ, 0 ≤ t → bloodInfectionProb H t =
      1 - Real.exp (-a * ∫ τ in 0..t, IM τ * biteBloodProb ν α μ γ (t - τ))) ∧
    (∀ s : ℝ, 0 ≤ s →
      biteBloodProb ν α μ γ s =
        (Real.exp (-γ * s) + ν * relapseProb α μ γ s) /
          (1 + ν * relapseProb α μ γ s) ∧
      biteBloodProb ν α μ γ s =
        1 - (1 - Real.exp (-γ * s)) * (1 / (1 + ν * relapseProb α μ γ s))) ∧
    (∀ i j : ℕ, ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      HasDerivAt (H i j) (forwardRHS a ν α μ γ IM H i j t) t) ∧
    (ν = 0 → ∀ t : ℝ, 0 ≤ t →
      (∀ i j : ℕ, 0 < i → H i j t = 0) ∧
      (∀ j : ℕ, H 0 j t =
        (poissonMeasure (Real.toNNReal
          (a * ∫ τ in 0..t, IM τ * Real.exp (-γ * (t - τ))))).real {j}) ∧
      (∀ j : ℕ, H 0 j t = H 0 j 0 + ∫ s in 0..t,
        a * IM s * ((if j = 0 then 0 else H 0 (j - 1) s) - H 0 j s) +
          γ * (j + 1) * H 0 (j + 1) s - γ * j * H 0 j s))

end WantedExt.Biology.HypnozoiteMoiGeneratingFunctionWanted
