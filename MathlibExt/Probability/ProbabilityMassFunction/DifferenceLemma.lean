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
* `PMF.toOuterMeasure_eq_of_eqOn_compl` and
  `PMF.abs_toReal_toOuterMeasure_sub_le_of_eqOn_compl`: two probability mass functions whose
  point masses agree outside a set `B` give `B` the same probability, and give every event
  probabilities at most that common probability apart.

## References

* V. Shoup, *Sequences of games: a tool for taming complexity in security proofs*, IACR ePrint
  2004/332, Lemma 1.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6, Theorem 4.7.
-/

@[expose] public section

namespace PMF

/-- **Outer measures of a probability mass function are finite.** For a probability mass
function `μ` on a type `Ω` and every set `s ⊆ Ω`, the outer measure of `s` under `μ` is finite: it
is at most `1`.

Source: derived here: the outer measure of `s` is `∑_{x ∈ s} μ(x) ≤ ∑_x μ(x) = 1`. -/
theorem toOuterMeasure_ne_top {Ω : Type*} (μ : PMF Ω) (s : Set Ω) :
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

private theorem toOuterMeasure_eq_of_eqOn {Ω : Type*} {μ ν : PMF Ω} {S : Set Ω}
    (h : Set.EqOn μ ν S) : μ.toOuterMeasure S = ν.toOuterMeasure S := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    exact h hz
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]

private theorem toOuterMeasure_add_compl {Ω : Type*} (μ : PMF Ω) (S : Set Ω) :
    μ.toOuterMeasure S + μ.toOuterMeasure Sᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  refine (tsum_congr fun z => ?_).trans μ.tsum_coe
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz, Set.indicator_of_notMem (by simpa using hz), add_zero]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_mem (by simpa using hz), zero_add]

private theorem toOuterMeasure_le_add_of_eqOn_compl {Ω : Type*} {μ ν : PMF Ω} {B : Set Ω}
    (h : Set.EqOn μ ν Bᶜ) (A : Set Ω) :
    μ.toOuterMeasure A ≤ ν.toOuterMeasure A + μ.toOuterMeasure B := by
  have hgood : μ.toOuterMeasure (A \ B) = ν.toOuterMeasure (A \ B) :=
    toOuterMeasure_eq_of_eqOn fun _ hz => h hz.2
  calc μ.toOuterMeasure A
      ≤ μ.toOuterMeasure (A ∩ B) + μ.toOuterMeasure (A \ B) :=
        MeasureTheory.measure_le_inter_add_sdiff _ _ _
    _ ≤ μ.toOuterMeasure B + ν.toOuterMeasure A := by
        rw [hgood]
        exact add_le_add (MeasureTheory.measure_mono Set.inter_subset_right)
          (MeasureTheory.measure_mono Set.sdiff_subset)
    _ = ν.toOuterMeasure A + μ.toOuterMeasure B := add_comm _ _

/-- **Two probability mass functions that agree outside a set give it the same probability.**
If the point masses of `μ` and `ν` on `Ω` agree at every point outside `B`, then their
`PMF.toOuterMeasure` probabilities of `B`, in `ℝ≥0∞`, are equal. The outcome type need not be
finite and needs no measurable structure. This two-distribution common-mass statement is
derived here from normalization, for the difference lemma of Shoup, Lemma 1, and Boneh and
Shoup, Theorem 4.7. -/
theorem toOuterMeasure_eq_of_eqOn_compl {Ω : Type*} {μ ν : PMF Ω} {B : Set Ω}
    (h : Set.EqOn μ ν Bᶜ) : μ.toOuterMeasure B = ν.toOuterMeasure B := by
  have hgood : μ.toOuterMeasure Bᶜ = ν.toOuterMeasure Bᶜ := toOuterMeasure_eq_of_eqOn h
  have hμ := toOuterMeasure_add_compl μ B
  have hν := toOuterMeasure_add_compl ν B
  rw [hgood] at hμ
  exact (ENNReal.add_left_inj (toOuterMeasure_ne_top _ _)).mp (hμ.trans hν.symm)

/-- **The difference lemma for two probability mass functions.** If the point masses of `μ`
and `ν` on `Ω` agree at every point outside `B`, then every event `E` has real probabilities
under `μ.toOuterMeasure` and `ν.toOuterMeasure` at most the real probability of `B` under `μ`
apart. The outcome type need not be finite and needs no measurable structure. This
two-distribution form is derived here from normalization; Shoup, Lemma 1, and Boneh and
Shoup, Theorem 4.7, state the difference lemma on a common probability space. -/
theorem abs_toReal_toOuterMeasure_sub_le_of_eqOn_compl {Ω : Type*} {μ ν : PMF Ω} {B : Set Ω}
    (h : Set.EqOn μ ν Bᶜ) (E : Set Ω) :
    |(μ.toOuterMeasure E).toReal - (ν.toOuterMeasure E).toReal| ≤
      (μ.toOuterMeasure B).toReal := by
  have hμν := toOuterMeasure_le_add_of_eqOn_compl h E
  have hνμ := toOuterMeasure_le_add_of_eqOn_compl (fun _ hz => (h hz).symm) E
  rw [← toOuterMeasure_eq_of_eqOn_compl h] at hνμ
  have nμ : μ.toOuterMeasure E ≠ ⊤ := toOuterMeasure_ne_top _ _
  have nν : ν.toOuterMeasure E ≠ ⊤ := toOuterMeasure_ne_top _ _
  have nb : μ.toOuterMeasure B ≠ ⊤ := toOuterMeasure_ne_top _ _
  rw [abs_sub_le_iff]
  constructor
  · have hle := (ENNReal.toReal_le_toReal nμ (ENNReal.add_ne_top.mpr ⟨nν, nb⟩)).mpr hμν
    rw [ENNReal.toReal_add nν nb] at hle
    linarith
  · have hle := (ENNReal.toReal_le_toReal nν (ENNReal.add_ne_top.mpr ⟨nμ, nb⟩)).mpr hνμ
    rw [ENNReal.toReal_add nμ nb] at hle
    linarith

end PMF
