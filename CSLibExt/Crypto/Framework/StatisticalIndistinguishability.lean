/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Negligible
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import MathlibExt.Probability.TotalVariationDistance
import MathlibExt.InformationTheory.MeasurePinsker

/-!
# Statistical indistinguishability of distribution ensembles

The two ensembles are indexed by natural numbers and take values in the probability measures on
`List Bool` with its discrete measurable space. One negligible error bound works simultaneously for
all events and all indices. Applying the same bound to an event and its complement bounds the
absolute difference of their probabilities and hence the total variation distance.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  §3.11, Definitions 3.5–3.6 and Theorem 3.10 (https://toc.cryptobook.us/book.pdf).
  We use the event supremum in place of the finite maximum and allow arbitrary support on bit
  strings.
-/

public section

namespace Cslib.Crypto.Framework

open MeasureTheory MathlibExt.Probability.TotalVariationDistance
open Cslib.Complexity.Classes (Negligible)

local instance : MeasurableSpace (List Bool) := ⊤

local notation "BitStringLaw" => @ProbabilityMeasure (List Bool) ⊤

/-- **Statistical indistinguishability of distribution ensembles.** Two families $X$ and $Y$ of
probability measures on finite bit strings, with every subset measurable, are statistically
indistinguishable if there is one real negligible advantage $\varepsilon$ such that
$X_n(E) \le Y_n(E) + \varepsilon(n)$ for every $n \in \mathbb{N}$ and every set $E$ of bit strings.
There is no restriction on the size of the supports or the lengths of the strings in them.

This is the event-bound form of Dan Boneh and Victor Shoup, *A Graduate Course in Applied
Cryptography*, v0.6, §3.11, Definition 3.6 and Theorem 3.10, without the finite sample-space
restriction. -/
def StatisticalIndistinguishable (X Y : ℕ → BitStringLaw) : Prop :=
  ∃ ε : ℕ → ℝ, NegligibleAdv ε ∧
    ∀ n (E : Set (List Bool)), (X n).toMeasure.real E ≤ (Y n).toMeasure.real E + ε n

/-- **Rational error bounds for statistical indistinguishability.** For ensembles of probability
measures on discrete bit strings, the single negligible error bound on $X_n(E)-Y_n(E)$ for all
indices $n$ and all events $E$ can equivalently be chosen to be rational-valued. -/
theorem statisticalIndistinguishable_iff_exists_rat_bound {X Y : ℕ → BitStringLaw} :
    StatisticalIndistinguishable X Y ↔
      ∃ e : ℕ → ℚ, Negligible e ∧
        ∀ n (E : Set (List Bool)), (X n).toMeasure.real E ≤ (Y n).toMeasure.real E + (e n : ℝ) := by
  constructor
  · rintro ⟨ε, ⟨e, he, hle⟩, hE⟩
    exact ⟨e, he, fun n E => (hE n E).trans (add_le_add_right (hle n) _)⟩
  · rintro ⟨e, he, hE⟩
    exact ⟨fun n => (e n : ℝ), negligibleAdv_ratCast_iff.mpr he, hE⟩

/-- **Statistical indistinguishability and total variation.** Two natural-number-indexed ensembles
of probability measures on discrete bit strings are statistically indistinguishable exactly when
$n \mapsto d_{TV}(X_n,Y_n)$ is a negligible advantage. Here $d_{TV}$ is the supremum of the
absolute probability difference over all sets of bit strings. This is the ensemble form of Dan
Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, v0.6, §3.11, Definition 3.6
and Theorem 3.10, without assuming a finite sample space. -/
theorem statisticalIndistinguishable_iff_totalVariation {X Y : ℕ → BitStringLaw} :
    StatisticalIndistinguishable X Y ↔
      NegligibleAdv (fun n => totalVariationDist (X n).toMeasure (Y n).toMeasure) := by
  constructor
  · rintro ⟨ε, hε, hE⟩
    refine hε.mono fun n => ciSup_le fun E => ?_
    change |(X n).toMeasure.real E.1 - (Y n).toMeasure.real E.1| ≤ ε n
    have hc := hE n E.1ᶜ
    rw [probReal_compl_eq_one_sub E.2, probReal_compl_eq_one_sub E.2] at hc
    exact abs_sub_le_iff.mpr ⟨by linarith only [hE n E.1], by linarith only [hc]⟩
  · intro h
    refine ⟨_, h, fun n E => ?_⟩
    have hE := MathlibExt.InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist
      (μ := (X n).toMeasure) (ν := (Y n).toMeasure) (B := E) MeasurableSpace.measurableSet_top
    linarith only [(le_abs_self _).trans hE]

end Cslib.Crypto.Framework
