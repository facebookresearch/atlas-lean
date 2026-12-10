/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FloatingPoint.StochasticRounding

open MeasureTheory ProbabilityTheory

/-- The greatest representable value below an input and the least one above it. -/
def IsRoundingPair (F : Set ℝ) (x lower upper : ℝ) : Prop :=
  IsGreatest (F ∩ Set.Iic x) lower ∧ IsLeast (F ∩ Set.Ici x) upper

/-- The proportional upward probability, clipped to the unit interval outside valid pairs. -/
noncomputable def probabilityUp (x lower upper : ℝ) : ↥(Set.Icc (0 : ℝ) 1) :=
  ⟨max 0 (min 1 ((x - lower) / (upper - lower))),
    le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Return `upper` if `sample < probabilityUp x lower upper`, and `lower` otherwise. -/
noncomputable def round (x lower upper sample : ℝ) : ℝ :=
  if sample < (probabilityUp x lower upper : ℝ) then upper else lower

/-- The two-point law of proportional stochastic rounding, including coincident endpoints. -/
noncomputable def law (x lower upper : ℝ) : Measure ℝ :=
  bernoulliMeasure upper lower (probabilityUp x lower upper)

/-- Independent uniform samples, one coordinate for each operation of a finite computation. -/
noncomputable def seeds (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) 1))

/-- **Proportional stochastic rounding.** For an input with greatest and least representable
neighbors, rounding selects the upper neighbor with probability `(x - lower) / (upper - lower)`
and the lower neighbor with complementary probability. Representable inputs round exactly,
and the expectation is the input. `seeds n` provides independent uniform coordinates for use by
a computation.

For binary precision `t ≥ 1`, every endpoint satisfies `r = x * (1 + δ)` with
`|δ| ≤ 2 * 2^(-t)` for unbounded exponents, and within the normal range of a bounded format.
At half the smallest positive subnormal, both outcomes have relative error magnitude one
(exceeding that bound when `t ≥ 2`). Equal-probability endpoint rounding is unbiased precisely
at the midpoint of a nontrivial gap. Neighbor existence is explicit for arbitrary sets;
bounded formats have `qmin ≤ qmax`, with last-place exponents as in `IsFloatIn`.

Source: generalising M. P. Connolly, N. J. Higham and T. Mary, *Stochastic rounding and its
probabilistic backward error analysis*, SIAM J. Sci. Comput. 43(1):A566–A585 (2021), §1,
(1.1)–(1.2) (proportional mode 2), and §2, (2.4a)–(2.4b), stated there for a binary
floating-point system; the subnormal example and the midpoint criterion are not in the source,
https://eprints.maths.manchester.ac.uk/2763/1/paper.pdf. -/
public theorem_wanted stochastic_rounding_specification :
    (∀ (F : Set ℝ) (x lower upper : ℝ), IsRoundingPair F x lower upper →
      (probabilityUp x lower upper : ℝ) = (x - lower) / (upper - lower) ∧
      IsProbabilityMeasure (law x lower upper) ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map (round x lower upper) =
        law x lower upper ∧
      (∀ᵐ r ∂law x lower upper, r ∈ F ∧ (r = lower ∨ r = upper)) ∧
      (x ∉ F →
        (law x lower upper).real {upper} = (x - lower) / (upper - lower) ∧
        (law x lower upper).real {lower} = 1 - (x - lower) / (upper - lower)) ∧
      (x ∈ F → law x lower upper = Measure.dirac x) ∧
      (∫ r, r ∂law x lower upper) = x) ∧
    (∀ n : ℕ, IsProbabilityMeasure (seeds n) ∧
      iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ) => ω i) (seeds n) ∧
      ∀ i : Fin n, (seeds n).map (fun ω => ω i) =
        volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∀ (t : ℕ) (_ht : 1 ≤ t) (x : ℝ),
      (∃ δ : ℝ, fl t x = x * (1 + δ) ∧ |δ| ≤ (2 : ℝ) ^ (-(t : ℤ))) ∧
      ∃ lower upper : ℝ,
      IsRoundingPair {r : ℝ | IsFloat t r} x lower upper ∧
      ∀ r : ℝ, r = lower ∨ r = upper →
        ∃ δ : ℝ, r = x * (1 + δ) ∧ |δ| ≤ 2 * (2 : ℝ) ^ (-(t : ℤ))) ∧
    (∀ (t : ℕ) (_ht : 1 ≤ t) (qmin qmax : ℤ) (_hq : qmin ≤ qmax) (x : ℝ),
      (2 : ℝ) ^ (qmin + ((t : ℤ) - 1)) ≤ |x| →
      |x| ≤ ((2 : ℝ) ^ t - 1) * (2 : ℝ) ^ qmax →
      ∃ lower upper : ℝ,
        IsRoundingPair {r : ℝ | IsFloatIn t qmin qmax r} x lower upper ∧
        ∀ r : ℝ, r = lower ∨ r = upper →
          ∃ δ : ℝ, r = x * (1 + δ) ∧ |δ| ≤ 2 * (2 : ℝ) ^ (-(t : ℤ))) ∧
    (∀ (t : ℕ) (_ht : 1 ≤ t) (qmin qmax : ℤ) (_hq : qmin ≤ qmax),
      let η : ℝ := (2 : ℝ) ^ qmin
      IsLeast {r : ℝ | IsFloatIn t qmin qmax r ∧ 0 < r} η ∧
      IsRoundingPair {r : ℝ | IsFloatIn t qmin qmax r} (η / 2) 0 η ∧
      (law (η / 2) 0 η).real {0} = 1 / 2 ∧
      (law (η / 2) 0 η).real {η} = 1 / 2 ∧
      (∀ r : ℝ, r = 0 ∨ r = η → ∃ δ : ℝ, r = (η / 2) * (1 + δ) ∧ |δ| = 1) ∧
      (2 ≤ t → 2 * (2 : ℝ) ^ (-(t : ℤ)) < 1)) ∧
    (∀ (F : Set ℝ) (x lower upper : ℝ), IsRoundingPair F x lower upper →
      lower < upper →
      ((∫ r : ℝ, r ∂bernoulliMeasure upper lower ⟨(1 : ℝ) / 2, by norm_num⟩) = x ↔
        x = (lower + upper) / 2))

end Cslib.Algorithms.Lean.FloatingPoint.StochasticRounding
