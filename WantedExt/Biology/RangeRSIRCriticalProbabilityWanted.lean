/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ProductBondPercolation
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Lower bound for the critical probability of range-`R` SIR epidemics
-/

@[expose] public section

namespace WantedExt.Biology.RangeRSIRCriticalProbabilityWanted

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

/-- The range-`R` graph on `ℤ^d`: distinct vertices are adjacent when every coordinate
of their difference has absolute value at most `R`. -/
def rangeGraph (d : ℕ) (R : ℤ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := x ≠ y ∧ ∀ i, |x i - y i| ≤ R
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, fun i => by simpa only [abs_sub_comm] using h.2 i⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

/-- `p_c(R)V(R) - 1`, with `V(R) = (2R+1)^d - 1` for nonnegative integer ranges, where
`p_c(R)` is the critical probability for an infinite open cluster in independent Bernoulli
bond percolation on the range-`R` graph. Background, not proved here: on this countable
translation-invariant lattice `p_c(R)` is also the critical point for an infinite cluster at
the origin, hence (Hong, Section 2.1) the survival threshold of the discrete-time SIR epidemic
with one initial infective, in which each infective tries each susceptible neighbour once,
independently with probability `p`, then is removed. -/
noncomputable def criticalCorrection (d : ℕ) (R : ℤ) : ℝ :=
  MathlibExt.Probability.ProductBondPercolation.criticalProb (rangeGraph d R) *
    ((2 * (R : ℝ) + 1) ^ d - 1) - 1

/-- The probability that `Y₀ + ⋯ + Y_{k-1}`, the sum of the first `k` of the random vectors
`Y₀, Y₁, …` in `ℝ^d`, lies in `[-1,1]^d`. No law or independence of the `Yⱼ` is assumed. -/
noncomputable def returnProbability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℕ → Ω → (Fin d → ℝ)) (k : ℕ) : ℝ :=
  P.real {ω | (∑ j ∈ Finset.range k, Y j ω) ∈ Set.Icc (-1) 1}

/-- Term `k+1` of the series defining Hong's constant: `⌊(k+3)/2⌋` times the probability that
the sum of the first `k+1` increments lies in `[-1,1]^d`, for any random increments in any
dimension `d`. Hong's series (1.5) has `U_k = Y_1 + ⋯ + Y_k` with `Y_i` i.i.d. uniform on
`[-1,1]^d`, for `d ≥ 5`. -/
noncomputable def collisionTerm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℕ → Ω → (Fin d → ℝ)) (k : ℕ) : ℝ :=
  (((k + 3) / 2 : ℕ) : ℝ) * returnProbability P Y (k + 1)

/-- `9/(2π²)` in dimension four; in any other dimension `d`, `2⁻ᵈ` times the sum of the series
terms above, starting with one step, for any random increments. Hong defines `b_d` by (1.5)
for `d ≥ 5`, with i.i.d. increments uniform on `[-1,1]^d`, and sets `b₄ = 9/(2π²)`. For such
increments the series converges in dimensions five and six; this is not proved here, and is
the first conclusion of the wanted lower bound. -/
noncomputable def collisionConstant {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) (P : Measure Ω) (Y : ℕ → Ω → (Fin d → ℝ)) : ℝ :=
  if d = 4 then 9 / (2 * Real.pi ^ 2)
  else ((2 : ℝ) ^ d)⁻¹ * ∑' k : ℕ, collisionTerm P Y k

/-- **Lower bound on the critical infection probability of range-`R` SIR epidemics.**
For `4 ≤ d ≤ 6`, the increments `Y` are independent and each is uniform on the continuous
cube `[-1,1]^d` with respect to Lebesgue measure. Writing `Uₖ` for their first `k`-step sum,
`b₄ = 9/(2π²)` and, for `d = 5,6`,
`b_d = 2⁻ᵈ ∑_{k≥1} floor((k+2)/2) P(Uₖ ∈ [-1,1]^d)`.
The latter series is summable. Every real `θ < b_d` admits a positive cutoff `c` such that
for every integer `R > c`, `p_c(R)V(R)-1 ≥ θ log R/R⁴` in dimension four and
`p_c(R)V(R)-1 ≥ θ/Rᵈ` in dimensions five and six.
The corresponding rescaled liminf is at least `b_d`. The liminf is taken in `EReal` to allow
an infinite value; nonpositive ranges are irrelevant to the filter `atTop`.

Source: Jieliang Hong, "A lower bound for pc in range-R bond percolation in four, five and
six dimensions", Stochastic Processes and their Applications 185 (2025), 104637,
https://doi.org/10.1016/j.spa.2025.104637; preprint https://doi.org/10.48550/arXiv.2307.01466,
Theorem 1.1, equations (1.5)–(1.8). The probability-space, uniform-law and independence
hypotheses spell out the source's i.i.d. increments. -/
theorem_wanted critical_probability_lower_bound
    (d : ℕ) (hd4 : 4 ≤ d) (hd6 : d ≤ 6)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → (Fin d → ℝ))
    (huniform : ∀ j, pdf.IsUniform (Y j) (Set.Icc (-1 : Fin d → ℝ) 1) P volume)
    (hindependent : iIndepFun Y P) :
    (d ≠ 4 → Summable (collisionTerm P Y)) ∧
    (∀ θ : ℝ, θ < collisionConstant d P Y →
      ∃ c : ℝ, 0 < c ∧ ∀ R : ℤ, c < (R : ℝ) →
        (if d = 4 then θ * Real.log (R : ℝ) / (R : ℝ) ^ 4
         else θ / (R : ℝ) ^ d) ≤ criticalCorrection d R) ∧
    (collisionConstant d P Y : EReal) ≤
      liminf (fun R : ℤ =>
        ((if d = 4 then criticalCorrection d R * (R : ℝ) ^ 4 / Real.log (R : ℝ)
          else criticalCorrection d R * (R : ℝ) ^ d) : EReal)) atTop

end WantedExt.Biology.RangeRSIRCriticalProbabilityWanted
