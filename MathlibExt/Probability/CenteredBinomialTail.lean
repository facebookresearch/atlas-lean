/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Probability.HoeffdingBounded

/-!
# Tail bound for the centered binomial distribution

For a positive natural number `η`, take two blocks of `η` jointly independent fair bits
on a probability space. The bits are real-valued, are almost everywhere measurable, take
values in `{0, 1}` almost surely, and have mean `1/2`. Their two sums, subtracted in block
order, give the centered binomial variable before any modular reduction. For a real threshold
`B > 0`, the probability that its absolute value is at least `B` is at most
`4 * exp (-B² / (2η))`.

The event is covered by two deviations: one of the block sums is at least `B / 2` away
from its mean. Apply the two-sided Hoeffding bound to each block and use a union bound.

## References

* Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*,
  Journal of the American Statistical Association 58(301) (1963), 13–30, Theorem 2.
* National Institute of Standards and Technology, *Module-Lattice-Based Key-Encapsulation
  Mechanism Standard*, FIPS 203 (2024), §4.2.2, Algorithm 8, lines 2–5 (bit sums and their
  difference before reduction modulo `q`).
-/

public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

/-- **Tail bound for the centered binomial distribution.** Let `η` be a positive natural
number and `X` a jointly independent family of real random variables indexed by `Fin 2 × Fin η`
on a probability space with measure `μ`. Suppose every `X i` is almost everywhere measurable,
is almost surely `0` or `1`, and has mean `1/2`. Then for every real `B > 0`, the probability
that the absolute difference of the two block sums is **at least** `B` is bounded by
`4 * exp (-B² / (2η))`, with the exponent computed in `ℝ` and no modular reduction.

The bound follows from Wassily Hoeffding, *Probability Inequalities for Sums of Bounded
Random Variables*, Theorem 2. The fair-bit difference is the one in NIST FIPS 203, §4.2.2,
Algorithm 8, lines 2–5, before the modular reduction. -/
theorem measureReal_abs_sub_bit_sums_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : ℕ} (hη : 0 < η)
    {X : Fin 2 × Fin η → Ω → ℝ} (hind : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ) (hbit : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 1 / 2) {B : ℝ} (hB : 0 < B) :
    μ.real {ω | B ≤ |(∑ i, X (0, i) ω) - ∑ i, X (1, i) ω|} ≤
      4 * Real.exp (-B ^ 2 / (2 * η)) := by
  have hηR : 0 < (η : ℝ) := Nat.cast_pos.mpr hη
  let t : ℝ := B / (2 * η)
  have ht : 0 ≤ t := div_nonneg hB.le (by positivity)
  let d (j : Fin 2) (ω : Ω) : ℝ :=
    (1 / η : ℝ) * (∑ i, X (j, i) ω) - (1 / η : ℝ) * ∑ i, ∫ x, X (j, i) x ∂μ
  let dev (j : Fin 2) : Set Ω := {ω | t ≤ |d j ω|}
  have hblock (j : Fin 2) : iIndepFun (fun i : Fin η => X (j, i)) μ :=
    hind.precomp (g := fun i : Fin η => (j, i)) (fun _ _ h => congrArg Prod.snd h)
  have hrange (i : Fin 2 × Fin η) : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hbit i] with ω h
    rcases h with h | h <;> simp [h]
  have hexp : (-2 * (η : ℝ) * t ^ 2 / (1 - 0) ^ 2) = -B ^ 2 / (2 * η) := by
    dsimp [t]
    field_simp
    ring
  open MathlibExt.Probability.HoeffdingBounded in
  have hdev (j : Fin 2) : μ.real (dev j) ≤ 2 * Real.exp (-B ^ 2 / (2 * η)) := by
    simpa only [hexp] using measureReal_abs_avg_sub_ge_le
      (hblock j) (fun i => hmeas (j, i)) (fun i => hrange (j, i)) ht
  have hcover : {ω | B ≤ |(∑ i, X (0, i) ω) - ∑ i, X (1, i) ω|} ⊆ dev 0 ∪ dev 1 := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hd : d 0 ω - d 1 ω = ((∑ i, X (0, i) ω) - ∑ i, X (1, i) ω) / (η : ℝ) := by
      simp only [d, hmean]
      ring
    have hlarge : 2 * t ≤ |d 0 ω - d 1 ω| := by
      have hscale : 2 * t = B / (η : ℝ) := by dsimp [t]; ring
      rw [hd, abs_div, abs_of_pos hηR, hscale]
      exact div_le_div_of_nonneg_right hω hηR.le
    by_contra h
    simp only [Set.mem_union, dev, Set.mem_ofPred_eq, not_or, not_le] at h
    linarith [abs_sub (d 0 ω) (d 1 ω)]
  calc
    _ ≤ μ.real (dev 0 ∪ dev 1) := measureReal_mono hcover
    _ ≤ μ.real (dev 0) + μ.real (dev 1) := measureReal_union_le _ _
    _ ≤ _ := (add_le_add (hdev 0) (hdev 1)).trans_eq (by ring)

end ProbabilityTheory
