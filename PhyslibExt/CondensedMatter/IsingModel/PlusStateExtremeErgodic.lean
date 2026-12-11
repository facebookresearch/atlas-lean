/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Configuration.Ergodicity
public import PhyslibExt.CondensedMatter.IsingModel.GibbsSimplexInfinite

/-!
# Extremality and ergodicity of the plus and minus states

The plus and minus states are extreme among DLR states, and are ergodic when conditioning on
invariant events preserves the DLR property.

## i. Overview

Since every DLR state lies between `μ⁻` and `μ⁺`, a decomposition `μ⁺ = a ν₁ + b ν₂` into DLR states
forces `ν₁ = ν₂ = μ⁺`: the plus state is extreme, and likewise the minus state. A
translation-invariant measure that admits no proper split into invariant measures of a class closed
under conditioning on invariant events is ergodic. Hence the plus state is ergodic provided
conditioning it on invariant events of positive measure gives DLR states.

## ii. Key results

- `StatMech.Ising.gec_plusState_extreme` : the plus state is extreme
- `StatMech.Ising.gec_minusState_extreme` : the minus state is extreme
- `StatMech.Ising.gec_ergodic_of_noProperSplit` : ergodicity from the absence of proper splits
- `StatMech.Ising.gec_plusState_isErgodic_of_closure` : ergodicity of the plus state under the
  conditioning hypothesis

## iii. Table of contents

- A. Extremality
- B. Invariant decompositions
- C. Ergodicity

## iv. References

- H.-O. Georgii, *Gibbs Measures and Phase Transitions*, de Gruyter (1988; 2nd ed. 2011), Chapters 7
  and 14
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter Topology
open scoped BigOperators ENNReal StatMech


namespace StatMech

namespace Ising

open StatMech.Lattice

variable {d : ℕ}

variable {E : Type*}

/-! ## A. Extremality -/

/-- Convex weights are finite: if `a + b = 1` in `ℝ≥0∞`, then neither `a` nor `b` is `⊤`. -/
private lemma ne_top_of_add_eq_one {a b : ℝ≥0∞} (hab : a + b = 1) : a ≠ ⊤ ∧ b ≠ ⊤ :=
  ENNReal.add_ne_top.1 (hab ▸ ENNReal.one_ne_top)

/-- If `μ = a • ν₁ + b • ν₂` with `a + b = 1` in `ℝ≥0∞` and `ν₁`, `ν₂` finite, then
`μ.real A = a.toReal * ν₁.real A + b.toReal * ν₂.real A` for every set `A`. -/
private lemma real_apply_of_eq_convex {μ ν₁ ν₂ : Measure (ConfigSpace E)} {a b : ℝ≥0∞}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (hab : a + b = 1)
    (hconv : μ = a • ν₁ + b • ν₂) (A : Set (ConfigSpace E)) :
    μ.real A = a.toReal * ν₁.real A + b.toReal * ν₂.real A := by
  obtain ⟨hat, hbt⟩ := ne_top_of_add_eq_one hab
  rw [hconv, measureReal_add_apply (ENNReal.mul_ne_top hat (measure_ne_top ν₁ A))
    (ENNReal.mul_ne_top hbt (measure_ne_top ν₂ A)), measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply]

/-- If `p = a.toReal * p₁ + b.toReal * p₂` with `0 < a`, `0 < b` and `a + b = 1` in `ℝ≥0∞`, and
both `p₁ ≤ p` and `p₂ ≤ p`, then `p₁ = p` and `p₂ = p`. -/
private lemma eq_of_convex_of_le {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {p p₁ p₂ : ℝ} (hp : p = a.toReal * p₁ + b.toReal * p₂) (h₁ : p₁ ≤ p) (h₂ : p₂ ≤ p) :
    p₁ = p ∧ p₂ = p := by
  obtain ⟨hat, hbt⟩ := ne_top_of_add_eq_one hab
  have hαβ : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add hat hbt, hab, ENNReal.toReal_one]
  have hαpos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' hat
  have hβpos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hbt
  have hseg : p ∈ openSegment ℝ p₁ p₂ :=
    ⟨a.toReal, b.toReal, hαpos, hβpos, hαβ, by simp only [smul_eq_mul]; exact hp.symm⟩
  -- Distinct endpoints would put `p` strictly below `max p₁ p₂ ≤ p`.
  have heq : p₁ = p₂ := by
    by_contra hne
    rw [openSegment_eq_Ioo' hne] at hseg
    exact lt_irrefl p (hseg.2.trans_le (max_le h₁ h₂))
  rw [heq, openSegment_same, Set.mem_singleton_iff] at hseg
  exact ⟨heq.trans hseg.symm, hseg.symm⟩

lemma gec_convexSummand_eq_on_clopen {μ ν₁ ν₂ : Measure (ConfigSpace E)} {a b : ℝ≥0∞}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hconv : μ = a • ν₁ + b • ν₂)
    (h1 : ν₁ ≼c μ) (h2 : ν₂ ≼c μ) :
    μ ≼c ν₁ := by
  intro A hAcl hAu
  exact (eq_of_convex_of_le ha hb hab (real_apply_of_eq_convex hab hconv A)
    (h1 A hAcl hAu) (h2 A hAcl hAu)).1.ge

lemma gec_max_extreme [Countable E] {μ ν₁ ν₂ : Measure (ConfigSpace E)} {a b : ℝ≥0∞}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hconv : μ = a • ν₁ + b • ν₂)
    (h1 : ν₁ ≼c μ) (h2 : ν₂ ≼c μ) :
    ν₁ = μ ∧ ν₂ = μ := by
  have hμ1 : μ ≼c ν₁ := gec_convexSummand_eq_on_clopen ha hb hab hconv h1 h2
  have hμ2 : μ ≼c ν₂ := by
    refine gec_convexSummand_eq_on_clopen hb ha (by rw [add_comm]; exact hab) ?_ h2 h1
    rw [hconv, add_comm]
  exact ⟨gsi_clopen_antisymm h1 hμ1, gsi_clopen_antisymm h2 hμ2⟩

lemma gec_min_extreme [Countable E] {μ ν₁ ν₂ : Measure (ConfigSpace E)} {a b : ℝ≥0∞}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hconv : μ = a • ν₁ + b • ν₂)
    (h1 : μ ≼c ν₁) (h2 : μ ≼c ν₂) :
    ν₁ = μ ∧ ν₂ = μ := by
  -- Negating the reals turns the lower bounds `μ ≼c νᵢ` into upper bounds.
  have key : ∀ A, IsClopen A → IsUpperSet A → ν₁.real A = μ.real A ∧ ν₂.real A = μ.real A := by
    intro A hAcl hAu
    have hneg : -μ.real A = a.toReal * -ν₁.real A + b.toReal * -ν₂.real A := by
      rw [real_apply_of_eq_convex hab hconv A]; ring
    have := eq_of_convex_of_le ha hb hab hneg (neg_le_neg (h1 A hAcl hAu))
      (neg_le_neg (h2 A hAcl hAu))
    constructor <;> linarith [this.1, this.2]
  exact ⟨gsi_clopen_antisymm (fun A hAcl hAu => (key A hAcl hAu).1.le) h1,
    gsi_clopen_antisymm (fun A hAcl hAu => (key A hAcl hAu).2.le) h2⟩

lemma gec_plusState_extreme (β h : ℝ) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    {ν₁ ν₂ : Measure (ConfigSpace (Site d))} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : IsDLRState d β h ν₁) (h₂ : IsDLRState d β h ν₂)
    {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hconv : (plusState d β h : Measure (ConfigSpace (Site d))) = a • ν₁ + b • ν₂) :
    ν₁ = (plusState d β h : Measure (ConfigSpace (Site d)))
      ∧ ν₂ = (plusState d β h : Measure (ConfigSpace (Site d))) := by
  have hd1 : ν₁ ≼c (plusState d β h : Measure (ConfigSpace (Site d))) :=
    (gsi_infinite_volume_sandwich β h hβ hh ν₁ h₁).2
  have hd2 : ν₂ ≼c (plusState d β h : Measure (ConfigSpace (Site d))) :=
    (gsi_infinite_volume_sandwich β h hβ hh ν₂ h₂).2
  exact gec_max_extreme ha hb hab hconv hd1 hd2

lemma gec_minusState_extreme (β h : ℝ) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    {ν₁ ν₂ : Measure (ConfigSpace (Site d))} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : IsDLRState d β h ν₁) (h₂ : IsDLRState d β h ν₂)
    {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hconv : (minusState d β h : Measure (ConfigSpace (Site d))) = a • ν₁ + b • ν₂) :
    ν₁ = (minusState d β h : Measure (ConfigSpace (Site d)))
      ∧ ν₂ = (minusState d β h : Measure (ConfigSpace (Site d))) := by
  have hd1 : (minusState d β h : Measure (ConfigSpace (Site d))) ≼c ν₁ :=
    (gsi_infinite_volume_sandwich β h hβ hh ν₁ h₁).1
  have hd2 : (minusState d β h : Measure (ConfigSpace (Site d))) ≼c ν₂ :=
    (gsi_infinite_volume_sandwich β h hβ hh ν₂ h₂).1
  exact gec_min_extreme ha hb hab hconv hd1 hd2

lemma gec_plusState_no_proper_split (β h : ℝ) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    {ν₁ ν₂ : Measure (ConfigSpace (Site d))} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : IsDLRState d β h ν₁) (h₂ : IsDLRState d β h ν₂)
    {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hconv : (plusState d β h : Measure (ConfigSpace (Site d))) = a • ν₁ + b • ν₂) :
    ν₁ = ν₂ := by
  obtain ⟨e1, e2⟩ := gec_plusState_extreme β h hβ hh h₁ h₂ ha hb hab hconv
  rw [e1, e2]

lemma gec_minusState_no_proper_split (β h : ℝ) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    {ν₁ ν₂ : Measure (ConfigSpace (Site d))} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : IsDLRState d β h ν₁) (h₂ : IsDLRState d β h ν₂)
    {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hconv : (minusState d β h : Measure (ConfigSpace (Site d))) = a • ν₁ + b • ν₂) :
    ν₁ = ν₂ := by
  obtain ⟨e1, e2⟩ := gec_minusState_extreme β h hβ hh h₁ h₂ ha hb hab hconv
  rw [e1, e2]

open StatMech.ConfigSpace

variable {G : Type*} [Group G] [MulAction G E]

/-! ## B. Invariant decompositions -/

lemma gec_cond_isTranslationInvariant {μ : Measure (ConfigSpace E)}
    (hμ : IsTranslationInvariant (G := G) μ)
    {s : Set (ConfigSpace E)} (hs : MeasurableSet s)
    (hinv : ∀ g : G, (shift g : ConfigSpace E → ConfigSpace E) ⁻¹' s = s) :
    IsTranslationInvariant (G := G) (μ[|s]) := by
  intro g
  have hrestr : MeasurePreserving (shift g : ConfigSpace E → ConfigSpace E)
      (μ.restrict s) (μ.restrict s) := by
    have h := (hμ g).restrict_preimage hs
    rwa [hinv g] at h
  refine ⟨measurable_shift g, ?_⟩
  rw [ProbabilityTheory.cond, Measure.map_smul _ (measurable_shift g).aemeasurable, hrestr.map_eq]

lemma gec_invariant_decomp {μ : Measure (ConfigSpace E)} [IsFiniteMeasure μ]
    {s : Set (ConfigSpace E)} (hs : MeasurableSet s)
    (hs0 : μ s ≠ 0) (hsc0 : μ sᶜ ≠ 0) :
    μ = (μ s) • (μ[|s]) + (μ sᶜ) • (μ[|sᶜ]) := by
  have h1 : (μ s) • (μ[|s]) = μ.restrict s := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hs0 (measure_ne_top μ s),
        one_smul]
  have h2 : (μ sᶜ) • (μ[|sᶜ]) = μ.restrict sᶜ := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hsc0 (measure_ne_top μ sᶜ),
      one_smul]
  rw [h1, h2, Measure.restrict_add_restrict_compl hs]

lemma gec_ergodic_of_noProperSplit {μ : Measure (ConfigSpace E)} [IsProbabilityMeasure μ]
    (hti : IsTranslationInvariant (G := G) μ)
    (P : Measure (ConfigSpace E) → Prop)
    (hsplit : ∀ (ν₁ ν₂ : Measure (ConfigSpace E)) (a b : ℝ≥0∞),
      IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ → P ν₁ → P ν₂ →
        0 < a → 0 < b → a + b = 1 → a ≠ ⊤ → b ≠ ⊤ → μ = a • ν₁ + b • ν₂ → ν₁ = ν₂)
    (hclosure : ∀ {s : Set (ConfigSpace E)}, MeasurableSet s →
      (∀ g : G, (shift g : ConfigSpace E → ConfigSpace E) ⁻¹' s = s) →
        μ s ≠ 0 → μ sᶜ ≠ 0 → P (μ[|s]) ∧ P (μ[|sᶜ])) :
    IsErgodic (G := G) μ := by
  refine ⟨hti, ?_⟩
  intro s hs hinv
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hs0, hs1⟩ := hcon
  rw [measure_univ] at hs1
  have hab : μ s + μ sᶜ = 1 := by
    rw [← measure_univ (μ := μ)]; exact measure_add_measure_compl hs
  have hsc0 : μ sᶜ ≠ 0 := fun h => hs1 (by rw [h, add_zero] at hab; exact hab)
  have hinvc : ∀ g : G, (shift g : ConfigSpace E → ConfigSpace E) ⁻¹' sᶜ = sᶜ := fun g => by
    rw [Set.preimage_compl, hinv g]
  have hp1 : IsProbabilityMeasure (μ[|s]) := cond_isProbabilityMeasure hs0
  have hp2 : IsProbabilityMeasure (μ[|sᶜ]) := cond_isProbabilityMeasure hsc0
  obtain ⟨hP1, hP2⟩ := hclosure hs hinv hs0 hsc0
  have hapos : 0 < μ s := pos_iff_ne_zero.mpr hs0
  have hbpos : 0 < μ sᶜ := pos_iff_ne_zero.mpr hsc0
  have hdecomp : μ = (μ s) • (μ[|s]) + (μ sᶜ) • (μ[|sᶜ]) := gec_invariant_decomp hs hs0 hsc0
  have heq : (μ[|s]) = (μ[|sᶜ]) :=
    hsplit (μ[|s]) (μ[|sᶜ]) (μ s) (μ sᶜ) hp1 hp2 hP1 hP2 hapos hbpos hab
      (measure_ne_top μ s) (measure_ne_top μ sᶜ) hdecomp
  have hval1 : (μ[|s]) s = 1 := cond_apply_self hs0 (measure_ne_top μ s)
  have hval2 : (μ[|sᶜ]) s = 0 := by
    rw [cond_apply hs.compl, Set.inter_comm, Set.inter_compl_self, measure_empty, mul_zero]
  rw [heq, hval2] at hval1
  exact one_ne_zero hval1.symm

/-! ## C. Ergodicity -/

lemma gec_plusState_isErgodic_of_closure (β h : ℝ) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (hti : IsTranslationInvariant (G := Multiplicative (Site d))
      (plusState d β h : Measure (ConfigSpace (Site d))))
    (hclosure : ∀ {s : Set (ConfigSpace (Site d))}, MeasurableSet s →
      (∀ g : Multiplicative (Site d),
        (shift g : ConfigSpace (Site d) → ConfigSpace (Site d)) ⁻¹' s = s) →
      (plusState d β h : Measure (ConfigSpace (Site d))) s ≠ 0 →
      (plusState d β h : Measure (ConfigSpace (Site d))) sᶜ ≠ 0 →
        IsDLRState d β h ((plusState d β h : Measure (ConfigSpace (Site d)))[|s])
          ∧ IsDLRState d β h ((plusState d β h : Measure (ConfigSpace (Site d)))[|sᶜ])) :
    IsErgodic (G := Multiplicative (Site d))
      (plusState d β h : Measure (ConfigSpace (Site d))) := by
  refine gec_ergodic_of_noProperSplit hti
    (fun ν => ∃ _ : IsFiniteMeasure ν, IsDLRState d β h ν) ?_ ?_
  · intro ν₁ ν₂ a b hpν1 hpν2 hD1 hD2 ha hb hab _ _ hconv
    obtain ⟨_, hD1'⟩ := hD1; obtain ⟨_, hD2'⟩ := hD2
    exact gec_plusState_no_proper_split β h hβ hh hD1' hD2' ha hb hab hconv
  · intro s hs hinv hs0 hsc0
    have := cond_isProbabilityMeasure hs0
    have := cond_isProbabilityMeasure hsc0
    obtain ⟨hc1, hc2⟩ := hclosure hs hinv hs0 hsc0
    exact ⟨⟨inferInstance, hc1⟩, ⟨inferInstance, hc2⟩⟩

lemma gec_minusState_isErgodic_of_closure (β h : ℝ) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (hti : IsTranslationInvariant (G := Multiplicative (Site d))
      (minusState d β h : Measure (ConfigSpace (Site d))))
    (hclosure : ∀ {s : Set (ConfigSpace (Site d))}, MeasurableSet s →
      (∀ g : Multiplicative (Site d),
        (shift g : ConfigSpace (Site d) → ConfigSpace (Site d)) ⁻¹' s = s) →
      (minusState d β h : Measure (ConfigSpace (Site d))) s ≠ 0 →
      (minusState d β h : Measure (ConfigSpace (Site d))) sᶜ ≠ 0 →
        IsDLRState d β h ((minusState d β h : Measure (ConfigSpace (Site d)))[|s])
          ∧ IsDLRState d β h ((minusState d β h : Measure (ConfigSpace (Site d)))[|sᶜ])) :
    IsErgodic (G := Multiplicative (Site d))
      (minusState d β h : Measure (ConfigSpace (Site d))) := by
  refine gec_ergodic_of_noProperSplit hti
    (fun ν => ∃ _ : IsFiniteMeasure ν, IsDLRState d β h ν) ?_ ?_
  · intro ν₁ ν₂ a b hpν1 hpν2 hD1 hD2 ha hb hab _ _ hconv
    obtain ⟨_, hD1'⟩ := hD1; obtain ⟨_, hD2'⟩ := hD2
    exact gec_minusState_no_proper_split β h hβ hh hD1' hD2' ha hb hab hconv
  · intro s hs hinv hs0 hsc0
    have := cond_isProbabilityMeasure hs0
    have := cond_isProbabilityMeasure hsc0
    obtain ⟨hc1, hc2⟩ := hclosure hs hinv hs0 hsc0
    exact ⟨⟨inferInstance, hc1⟩, ⟨inferInstance, hc2⟩⟩

end Ising

end StatMech
