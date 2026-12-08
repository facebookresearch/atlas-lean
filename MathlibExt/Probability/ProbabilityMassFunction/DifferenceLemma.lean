/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The difference lemma for events under a probability mass function

If two events `W₀` and `W₁` differ only inside a third event `Z`, in that `W₀ \ Z = W₁ \ Z`,
then their probabilities differ by at most the probability of `Z`. This is the difference
lemma (Shoup, Lemma 1; Boneh and Shoup, Theorem 4.7), stated here for a probability mass
function `μ`, whose events are measured by `μ.toOuterMeasure`, so the outcome type needs no
measurable structure:

* `PMF.toOuterMeasure_le_add_of_sdiff_eq`: the one-sided form in `ℝ≥0∞`;
* `PMF.abs_toReal_toOuterMeasure_sub_le_of_sdiff_eq`: `|Pr[W₀] - Pr[W₁]| ≤ Pr[Z]` in `ℝ`;
* `PMF.abs_toReal_toOuterMeasure_map_sub_le_of_eqOn_compl`: two experiments that compute their
  outcomes from the same random value and agree outside a bad event `Bad` give every event of
  outcomes probabilities at most `Pr[Bad]` apart.

## References

* V. Shoup, *Sequences of games: a tool for taming complexity in security proofs*, IACR ePrint
  2004/332, Lemma 1.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, Theorem 4.7.
-/

@[expose] public section

namespace PMF

/-- Every `PMF` outer measure is finite, since it is bounded by `1`. -/
private theorem toOuterMeasure_ne_top {Ω : Type*} (μ : PMF Ω) (s : Set Ω) :
    μ.toOuterMeasure s ≠ ⊤ := by
  have hpt : s.indicator ⇑μ ≤ ⇑μ := by
    intro x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  have hle : μ.toOuterMeasure s ≤ 1 :=
    calc μ.toOuterMeasure s = ∑' x, s.indicator ⇑μ x := PMF.toOuterMeasure_apply μ s
      _ ≤ ∑' x, μ x := tsum_le_tsum hpt
      _ = 1 := PMF.tsum_coe μ
  exact (lt_of_le_of_lt hle ENNReal.one_lt_top).ne

/-- The one-sided, `ℝ≥0∞` form of the difference lemma: for a probability mass function `μ`
on `Ω`, if `W₀ \ Z = W₁ \ Z`, then `Pr[W₀] ≤ Pr[W₁] + Pr[Z]`, probabilities read under
`μ.toOuterMeasure`. -/
theorem toOuterMeasure_le_add_of_sdiff_eq {Ω : Type*} (μ : PMF Ω) {W₀ W₁ Z : Set Ω}
    (h : W₀ \ Z = W₁ \ Z) :
    μ.toOuterMeasure W₀ ≤ μ.toOuterMeasure W₁ + μ.toOuterMeasure Z := by
  calc μ.toOuterMeasure W₀
      ≤ μ.toOuterMeasure (W₀ ∩ Z) + μ.toOuterMeasure (W₀ \ Z) :=
        MeasureTheory.measure_le_inter_add_sdiff _ _ _
    _ ≤ μ.toOuterMeasure Z + μ.toOuterMeasure W₁ := by
        rw [h]
        exact add_le_add (MeasureTheory.measure_mono Set.inter_subset_right)
          (MeasureTheory.measure_mono Set.sdiff_subset)
    _ = μ.toOuterMeasure W₁ + μ.toOuterMeasure Z := add_comm _ _

/-- **The difference lemma for events** (Shoup, Lemma 1; Boneh and Shoup, Theorem 4.7). Let
`W₀`, `W₁` and `Z` be sets of outcomes of a probability mass function `μ` on `Ω` such that
`W₀ ∧ ¬Z` occurs exactly when
`W₁ ∧ ¬Z` does, that is `W₀ \ Z = W₁ \ Z`. Then `|Pr[W₀] - Pr[W₁]| ≤ Pr[Z]`. -/
theorem abs_toReal_toOuterMeasure_sub_le_of_sdiff_eq {Ω : Type*} (μ : PMF Ω) {W₀ W₁ Z : Set Ω}
    (h : W₀ \ Z = W₁ \ Z) :
    |(μ.toOuterMeasure W₀).toReal - (μ.toOuterMeasure W₁).toReal| ≤
      (μ.toOuterMeasure Z).toReal := by
  have h01 := toOuterMeasure_le_add_of_sdiff_eq μ h
  have h10 := toOuterMeasure_le_add_of_sdiff_eq μ h.symm
  have n0 : μ.toOuterMeasure W₀ ≠ ⊤ := toOuterMeasure_ne_top μ W₀
  have n1 : μ.toOuterMeasure W₁ ≠ ⊤ := toOuterMeasure_ne_top μ W₁
  have nZ : μ.toOuterMeasure Z ≠ ⊤ := toOuterMeasure_ne_top μ Z
  rw [abs_sub_le_iff]
  constructor
  · have hle := (ENNReal.toReal_le_toReal n0 (ENNReal.add_ne_top.mpr ⟨n1, nZ⟩)).mpr h01
    rw [ENNReal.toReal_add n1 nZ] at hle
    linarith
  · have hle := (ENNReal.toReal_le_toReal n1 (ENNReal.add_ne_top.mpr ⟨n0, nZ⟩)).mpr h10
    rw [ENNReal.toReal_add n0 nZ] at hle
    linarith

/-- **The difference lemma for two experiments on the same random value.** The experiments `X₀`
and `X₁` compute their outcomes from one value drawn from the PMF `μ` and agree on every
value outside
the bad event `Bad`. Then every event `E` of outcomes has
`|Pr[X₀ ∈ E] - Pr[X₁ ∈ E]| ≤ Pr[Bad]`. -/
theorem abs_toReal_toOuterMeasure_map_sub_le_of_eqOn_compl {Ω α : Type*} (μ : PMF Ω)
    {X₀ X₁ : Ω → α} {Bad : Set Ω} (h : Set.EqOn X₀ X₁ Badᶜ) (E : Set α) :
    |((μ.map X₀).toOuterMeasure E).toReal - ((μ.map X₁).toOuterMeasure E).toReal| ≤
      (μ.toOuterMeasure Bad).toReal := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  refine abs_toReal_toOuterMeasure_sub_le_of_sdiff_eq μ ?_
  ext ω
  simp only [Set.mem_sdiff, Set.mem_preimage]
  by_cases hω : ω ∈ Bad
  · simp [hω]
  · rw [h ((Set.mem_compl_iff Bad ω).mpr hω)]

end PMF
