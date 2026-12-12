/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure

/-! # Random killing in the kill-the-least-fit model of influenza evolution -/

@[expose] public section

namespace WantedExt.Biology.KillLeastFitRandomKillingWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- A noise sample assigns a number `u (n, c) ∈ [0, 1]` to every index `n` and coordinate
`c ∈ {0, …, 4}`. Jump `n` of the model uses coordinate `0` for its holding time, `1` to choose
between a birth and a death, `3` to choose between a random killing and the death of the least fit
type, and `4` to choose the type killed at random. Coordinate `2` of index `i` is the fitness of
type `i`. -/
abbrev Noise := (ℕ × Fin 5) → unitInterval

/-- Independent uniform `[0, 1]` coordinates. -/
noncomputable def noiseLaw : Measure Noise :=
  Measure.infinitePi (fun _ : ℕ × Fin 5 => (volume : Measure unitInterval))

instance : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

/-- The fitness `u (i, 2)` of type `i`, uniform on `[0, 1]` under `noiseLaw` and independent of
every other coordinate. -/
def fitness (u : Noise) (i : ℕ) : ℝ := u (i, 2)

/-- The total jump rate of the model with `n` living types and mutation rate `λ`: births at rate
`n λ`, plus deaths at rate `n` when `n ≥ 2`. A single type does not die. -/
noncomputable def totalRate (lam : ℝ) (n : ℕ) : ℝ :=
  n * lam + if 2 ≤ n then (n : ℝ) else 0

/-- Remove a type of minimum fitness, or leave an empty set empty. Ties may be resolved
arbitrarily; under `noiseLaw` they have probability zero, which the definition does not use. -/
noncomputable def removeLeastFit (s : Finset ℕ) (fit : ℕ → ℝ) : Finset ℕ := by
  classical
  exact if hs : s.Nonempty then s.erase (s.exists_min_image fit hs).choose else s

/-- Remove the type at position `min ⌊v k⌋ (k - 1)`, counted from `0`, of the `k` types of `s`
listed in increasing order. For `v` uniform on `[0, 1]` each type is removed with probability
`1 / k`. -/
noncomputable def removeRandom (s : Finset ℕ) (v : ℝ) : Finset ℕ :=
  s.erase ((s.sort (· ≤ ·)).getD (min ⌊v * s.card⌋₊ (s.card - 1)) 0)

/-- The set of living types after `n` jumps, for mutation rate `λ`, random-killing probability `r`
and the noise sample `u`. It starts with type `0`. At jump `n`, with `k` living types, a birth
happens when `k = 1` or `u (n, 1) < λ / (λ + 1)`, and adds type `n + 1`; otherwise a death happens,
which removes a type chosen uniformly at random when `u (n, 3) < r`, and the least fit type
otherwise. So with `k ≥ 2` types a jump is a birth with probability `k λ / (k λ + k)`, as the rates
`k λ` of births and `k` of deaths require. -/
noncomputable def population (lam r : ℝ) (u : Noise) : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 =>
      if (population lam r u n).card = 1 ∨ (u (n, 1) : ℝ) < lam / (lam + 1) then
        insert (n + 1) (population lam r u n)
      else if (u (n, 3) : ℝ) < r then removeRandom (population lam r u n) (u (n, 4))
      else removeLeastFit (population lam r u n) (fitness u)

/-- The time `Tₙ` of the `n`-th jump: `T₀ = 0` and `Tₙ₊₁ = Tₙ - log (u (n, 0)) / q`, where `q` is
the total rate (`totalRate`) with the types living after `n` jumps. Since `-log` of a uniform
variable is a mean-one exponential variable, the holding times are exponential with these rates.
Type `i ≥ 1`, when it exists, is born at time `Tᵢ`, and type `0` at time `T₀ = 0`. -/
noncomputable def jumpTime (lam r : ℝ) (u : Noise) : ℕ → ℝ
  | 0 => 0
  | n + 1 => jumpTime lam r u n - Real.log (u (n, 0)) / totalRate lam (population lam r u n).card

/-- The number of jumps by time `t`: the largest `n` with `Tₙ ≤ t`. The jump times increase to
infinity almost surely; on the null event where they do not, `sSup` on `ℕ` gives `0`. -/
noncomputable def jumpCount (lam r : ℝ) (u : Noise) (t : ℝ) : ℕ :=
  sSup {n | jumpTime lam r u n ≤ t}

/-- The set of types alive at time `t`. -/
noncomputable def livingAt (lam r : ℝ) (u : Noise) (t : ℝ) : Finset ℕ :=
  population lam r u (jumpCount lam r u t)

/-- The living type of maximal fitness at time `t`. Ties may be resolved arbitrarily; under
`noiseLaw` they have probability zero, which the definition does not use. -/
noncomputable def fittest (lam r : ℝ) (u : Noise) (t : ℝ) : ℕ := by
  classical
  exact if hs : (livingAt lam r u t).Nonempty then
    ((livingAt lam r u t).exists_max_image (fitness u) hs).choose else 0

/-- `φₜ`, the maximal fitness of the types alive at time `t`. -/
noncomputable def maxFitness (lam r t : ℝ) (u : Noise) : ℝ :=
  fitness u (fittest lam r u t)

/-- `aₜ`, the age at time `t` of the type achieving `φₜ`: `t` minus its birth time. -/
noncomputable def ageOfFittest (lam r t : ℝ) (u : Noise) : ℝ :=
  t - jumpTime lam r u (fittest lam r u t)

/-- **Random killing in the kill-the-least-fit model of influenza evolution** (Cox and
Schinazi). Fix a mutation rate `λ > 0` and a random-killing probability `r ∈ [0, 1]`. The number of
virus types is a birth–death chain on `{1, 2, …}` with jumps `n → n + 1` at rate `n λ` (`n ≥ 1`)
and `n → n - 1` at rate `n` (`n ≥ 2`). Each new type gets a fitness drawn from the uniform
distribution on `(0, 1)`, independently of everything else. At a death the type removed is, with
probability `r`, chosen uniformly among the living types and, with probability `1 - r`, the type of
minimal fitness. The process starts from a single type with uniform fitness and age `0`; `φₜ` is
the maximal fitness of the types alive at time `t` and `aₜ` the age of the type achieving it. The
model is realized by the jump chain and exponential holding times of `population` and `jumpTime`
under `noiseLaw`.

1. If `r = 0`: `φₜ → 1` almost surely. If moreover `λ > 1`, `aₜ` converges in distribution to the
   exponential law of rate `λ - 1`, that of `𝓔 / (λ - 1)` for a mean-one exponential variable `𝓔`.
   If instead `λ ≤ 1`, `aₜ / t` converges in distribution to the uniform law on `[0, 1]`.
2. If `r > 0` and `λ < 1`: `φₜ` and `aₜ` each converge in distribution, as `t → ∞`, to a law that
   is not a point mass.
3. If `r > 0` and `λ ≥ 1`: `φₜ → 1` in probability.

Item 1 is the source's Theorem 2 together with its Theorem 1(a), item 2 its Theorem 3 and item 3
its Theorem 4. The source does not prove the clause on `aₜ / t` for `r = 0` and `λ ≤ 1`: its
Theorem 1(a) restates it from T. M. Liggett and R. B. Schinazi, *A stochastic model for
phylogenetic trees*, J. Appl. Probab. 46 (2009), 601–607.

Source: J. T. Cox and R. B. Schinazi, *A stochastic model for the evolution of the influenza
virus*, Markov Processes and Related Fields 20 (2014), 155–166, preprint arXiv:1302.2362,
Section 1, Theorems 1–4, https://doi.org/10.48550/arXiv.1302.2362. -/
theorem_wanted maxFitness_ageOfFittest_limits (lam r : ℝ) (hlam : 0 < lam) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) :
    (r = 0 →
      (∀ᵐ u ∂noiseLaw, Tendsto (fun t => maxFitness lam r t u) atTop (𝓝 1)) ∧
      (1 < lam → ∃ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) = expMeasure (lam - 1) ∧
        TendstoInDistribution (ageOfFittest lam r) atTop id (fun _ => noiseLaw) ν) ∧
      (lam ≤ 1 → ∃ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) = volume.restrict (Set.Icc 0 1) ∧
        TendstoInDistribution (fun t u => ageOfFittest lam r t u / t) atTop id
          (fun _ => noiseLaw) ν)) ∧
    (0 < r → lam < 1 →
      (∃ ν : ProbabilityMeasure ℝ, (∀ x : ℝ, (ν : Measure ℝ) ≠ Measure.dirac x) ∧
        TendstoInDistribution (maxFitness lam r) atTop id (fun _ => noiseLaw) ν) ∧
      (∃ ν : ProbabilityMeasure ℝ, (∀ x : ℝ, (ν : Measure ℝ) ≠ Measure.dirac x) ∧
        TendstoInDistribution (ageOfFittest lam r) atTop id (fun _ => noiseLaw) ν)) ∧
    (0 < r → 1 ≤ lam → TendstoInMeasure noiseLaw (maxFitness lam r) atTop (fun _ => 1))

end WantedExt.Biology.KillLeastFitRandomKillingWanted
