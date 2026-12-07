/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary

/-!
# Monotone dwell-time densities under detailed balance

Stationary entry-jump dwell times of a finite irreducible chain and their equilibrium bound.
-/

@[expose] public section

namespace WantedExt.Biology.MonotoneDwellTimeWanted

open Finset Matrix ProbabilityTheory Filter
open scoped Topology

/-- Stationary incoming flux across the boundary of `A`, counting jumps from `Aᶜ` into `A`. -/
noncomputable def entryFlux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ Aᶜ, π j * Q j i

/-- Distribution of the first state in a visit to `A`, sampled at a stationary entry jump.
Division is totalized; the theorem asserts positive flux for a nonempty proper mesostate. -/
noncomputable def entryDistribution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (i : A) : ℝ :=
  (∑ j ∈ Aᶜ, π j * Q j i) / entryFlux Q π A

/-- Survival of a visit sampled at a stationary entry jump, represented by the killed
semigroup on `A`. Restricting the original generator retains its diagonal and exit rates. -/
noncomputable def dwellSurvival {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (t : ℝ) : ℝ :=
  ∑ i : A, entryDistribution Q π A i *
    ∑ j : A, ctmcTransition (Q.submatrix (fun i : A => i.val) (fun j : A => j.val)) t i j

/-- Dwell-time density `-S'`, using the smooth real extension of the killed-semigroup survival.
Only nonnegative times have the dwell-time interpretation. -/
noncomputable def dwellDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι) (t : ℝ) : ℝ :=
  -deriv (dwellSurvival Q π A) t

/-- Stationary entropy production in units with Boltzmann's constant equal to one:
`(1/2) ∑ᵢⱼ (πᵢ Qᵢⱼ - πⱼ Qⱼᵢ) log(πᵢ Qᵢⱼ / (πⱼ Qⱼᵢ))` over distinct states.
An edge with zero flux in both directions contributes zero; a one-way edge contributes
infinity, the limiting convention for irreversible jumps. -/
noncomputable def entropyProduction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) : ENNReal :=
  ∑ i, ∑ j, if i = j then 0 else
    let a := π i * Q i j
    let b := π j * Q j i
    if a = 0 ∧ b = 0 then 0 else if a = 0 ∨ b = 0 then ⊤ else
      ENNReal.ofReal ((a - b) * Real.log (a / b) / 2)

/-- **Monotone dwell-time densities under detailed balance.** For a finite irreducible
continuous-time Markov chain with stationary probability vector `π`, sample a visit to a
mesostate `A` at a stationary jump from its complement. Require `A` and its complement to be
nonempty, so entry flux is positive and a visit ends almost surely. Strict positivity of `π`
is the standard finite irreducible stationary-law condition. Irreducibility is imposed on the
matrix of off-diagonal jump rates, allowing missing edges.

Under detailed balance, the density is a finite sum `∑ₖ cₖ exp(-μₖ t)` with `cₖ ≥ 0` and
`μₖ > 0`, normalized by `∑ₖ cₖ / μₖ = 1`. It is smooth and completely monotone on `t ≥ 0`,
hence non-increasing with its maximum at zero; the survival is convex. A non-monotone density,
a peak above its value at zero, or a survival curve with a strictly concave portion rules out
detailed balance and entails positive stationary entropy production. The concavity test
`S''(t) < 0` is the curvature obstruction supplied by a sigmoidal survival curve. These are
forms of the equilibrium (Hopfield) barrier. A singleton mesostate has exponential survival
and density with rate equal to its total exit rate, without a detailed-balance assumption.

Sources: R. Shelansky, S. Abrahamsson, C. R. Brown, M. Doody, T. L. Lenstra, D. R. Larson and
H. Boeger, "Single gene analysis in yeast suggests nonequilibrium regulatory dynamics for
transcription", Nature Communications 15 (2024), 6226, Results (Figs. 2–3) and Supplementary
Information (Corollary 1, Theorem 4), https://doi.org/10.1038/s41467-024-50419-5;
Y. Tu, "The nonequilibrium mechanism for ultrasensitivity in a biological switch: sensing by
Maxwell's demons", PNAS 105 (2008), 11737–11741, https://doi.org/10.1073/pnas.0804641105. -/
public theorem_wanted dwellDensity_completelyMonotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (π : ι → ℝ) (A : Finset ι)
    (hQ : IsRateMatrix Q)
    (hirreducible : Matrix.IsIrreducible (fun i j => if i = j then 0 else Q i j))
    (hπpos : ∀ i, 0 < π i) (hπsum : ∑ i, π i = 1)
    (hstationary : π ᵥ* Q = 0) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    let S := dwellSurvival Q π A
    let f := dwellDensity Q π A
    0 < entryFlux Q π A ∧
    (∀ i : A, 0 ≤ entryDistribution Q π A i) ∧
    (∑ i : A, entryDistribution Q π A i = 1) ∧
    S 0 = 1 ∧ Tendsto S atTop (𝓝 0) ∧ ContDiff ℝ ⊤ S ∧
    (∀ t : ℝ, HasDerivAt S (-f t) t) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ f t) ∧
    (IsDetailedBalance π Q →
      (∃ (n : ℕ) (c μ : Fin n → ℝ),
        (∀ k, 0 ≤ c k ∧ 0 < μ k) ∧ (∑ k, c k / μ k = 1) ∧
        ∀ t : ℝ, 0 ≤ t → f t = ∑ k, c k * Real.exp (-μ k * t)) ∧
      ContDiff ℝ ⊤ f ∧
      (∀ (m : ℕ) (t : ℝ), 0 ≤ t → 0 ≤ (-1 : ℝ) ^ m * iteratedDeriv m f t) ∧
      AntitoneOn f (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → f t ≤ f 0) ∧
      ConvexOn ℝ (Set.Ici 0) S) ∧
    ((¬AntitoneOn f (Set.Ici 0) ∨ f 0 < sSup (f '' Set.Ici 0) ∨
        ∃ t : ℝ, 0 ≤ t ∧ iteratedDeriv 2 S t < 0) →
      ¬IsDetailedBalance π Q ∧ 0 < entropyProduction Q π) ∧
    (∀ i : ι, A = {i} →
      let r := ∑ j ∈ univ.erase i, Q i j
      0 < r ∧ ∀ t : ℝ, 0 ≤ t →
        S t = Real.exp (-r * t) ∧ f t = r * Real.exp (-r * t))

end WantedExt.Biology.MonotoneDwellTimeWanted
