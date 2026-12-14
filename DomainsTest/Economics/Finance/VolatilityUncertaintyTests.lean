/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Finance.VolatilityUncertainty

/-!
# Tests for volatility uncertainty and stability under pasting

A single probability measure `{P}` is the simplest set of scenarios. It is stable under pasting
(the pasted measure of `P` with itself is `P`) and time consistent on every set of claims (the
condition reduces to the tower property of conditional expectation). Quasi-sure equality of
representatives of `L¹_𝒫` under `{P}` is almost-sure equality, and under two Dirac measures it is
equality at the two points.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Finance.VolatilityUncertainty

section Singleton

variable {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω)

/-- Quasi-sure equality of representatives of `L¹_{{P}}` is almost-sure equality. -/
example (X Y : L1Rep m0 {P}) : (quasiSureSetoid m0 {P}).r X Y ↔ X.1 =ᵐ[P] Y.1 := by
  change (∀ P' ∈ ({P} : Set (Measure Ω)), P' {ω | X.1 ω ≠ Y.1 ω} = 0) ↔ _
  simp only [Set.mem_singleton_iff, forall_eq]
  exact ae_iff.symm

/-- Agreeing with `P` on the whole σ-algebra leaves only `P` in `𝒫(m₀, P)`. -/
example {𝔓 : Set (Measure Ω)} (hP : P ∈ 𝔓) : pastingSet m0 𝔓 P = {P} := by
  ext P'
  refine ⟨fun h ↦ Measure.ext h.2, ?_⟩
  rintro rfl
  exact mem_pastingSet_self hP

variable [IsProbabilityMeasure P]

/-- A single probability measure is stable under pasting. -/
theorem isStableUnderPasting_singleton (F : Filtration ℝ≥0 m0) (T : ℝ≥0) :
    IsStableUnderPasting F T {P} := by
  intro P' hP' τ Λ hΛ P₁ hP₁ P₂ hP₂ Pbar hPbar
  have h1 : P₁ = P := hP₁.1
  have h2 : P₂ = P := hP₂.1
  have h0 : P' = P := hP'
  rw [h1, h2, h0] at hPbar
  have hle : τ.sigma ≤ m0 := τ.isStoppingTime.measurableSpace_le
  have key : Pbar = P := by
    refine Measure.ext fun A hA ↦ ?_
    rw [hPbar A hA]
    have hsum : ∀ ω, condProb τ.sigma P A ω * Λ.indicator (fun _ ↦ (1 : ℝ)) ω +
        condProb τ.sigma P A ω * Λᶜ.indicator (fun _ ↦ (1 : ℝ)) ω =
        condProb τ.sigma P A ω := by
      intro ω
      by_cases hω : ω ∈ Λ <;> simp [hω]
    simp_rw [hsum]
    rw [condProb, integral_condExp hle, integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one,
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact key

omit [IsProbabilityMeasure P] in
/-- The essential supremum of a one-element family is that element, almost surely. -/
theorem essSupFamily_unique {ι : Type*} [Unique ι] (Y : ι → Ω → EReal)
    (hY : AEMeasurable (Y default) P) : essSupFamily P Y =ᵐ[P] Y default := by
  classical
  have hmax : IsEssSup P Y (Y default) := by
    refine ⟨hY, fun i ↦ ?_, fun Z' _ h ↦ h default⟩
    rw [Unique.eq_default i]
  have hex : ∃ Z, IsEssSup P Y Z := ⟨_, hmax⟩
  have hspec := hex.choose_spec
  have hchoose : essSupFamily P Y = hex.choose := by
    unfold essSupFamily
    simp only [hex, ↓reduceDIte]
  rw [hchoose]
  exact (hspec.2.2 _ hY hmax.2.1).antisymm (hmax.2.2 _ hspec.1 hspec.2.1)

/-- A single probability measure is time consistent on every set of claims: the condition
reduces to the tower property of conditional expectation. -/
theorem isTimeConsistent_singleton (F : Filtration ℝ≥0 m0) (T : ℝ≥0)
    (𝓗 : Set (L1Class (F T) {P})) : IsTimeConsistent F T {P} 𝓗 := by
  intro P' hP' X _ σ τ hστ
  have h0 : P' = P := hP'
  subst h0
  have hσ : σ.sigma ≤ m0 := σ.isStoppingTime.measurableSpace_le
  have hτ : τ.sigma ≤ m0 := τ.isStoppingTime.measurableSpace_le
  have hmono : σ.sigma ≤ τ.sigma :=
    IsStoppingTime.measurableSpace_mono σ.isStoppingTime τ.isStoppingTime hστ
  -- the pasting sets reduce to the single measure
  have hpaste : ∀ m : MeasurableSpace Ω, ∀ P'' ∈ pastingSet m {P'} P', P'' = P' :=
    fun m P'' h ↦ h.1
  -- inner essential supremum
  have hmeas : ∀ m : MeasurableSpace Ω, m ≤ m0 → ∀ f : Ω → ℝ,
      AEMeasurable (fun ω ↦ ((condExp m P' f ω : ℝ) : EReal)) P' := fun m hm f ↦
    (measurable_coe_real_ereal.comp
      ((stronglyMeasurable_condExp (m := m)).mono hm).measurable).aemeasurable
  have hup : ∀ m : MeasurableSpace Ω, m ≤ m0 → ∀ f : Ω → ℝ,
      upperExpectation m {P'} P' f =ᵐ[P'] fun ω ↦ ((condExp m P' f ω : ℝ) : EReal) := by
    intro m hm f
    have hU : Unique (pastingSet m {P'} P') :=
      ⟨⟨⟨P', mem_pastingSet_self rfl⟩⟩, fun a ↦ Subtype.ext (hpaste m a.1 a.2)⟩
    have hd : (default : pastingSet m {P'} P').1 = P' :=
      hpaste m _ (default : pastingSet m {P'} P').2
    have := essSupFamily_unique P' (fun P'' : pastingSet m {P'} P' ↦
      fun ω ↦ ((condExp m P''.1 f ω : ℝ) : EReal)) (by simpa [hd] using hmeas m hm f)
    simpa [upperExpectation, hd] using this
  -- the outer essential supremum
  have hU : Unique (pastingSet σ.sigma {P'} P') :=
    ⟨⟨⟨P', mem_pastingSet_self rfl⟩⟩, fun a ↦ Subtype.ext (hpaste _ a.1 a.2)⟩
  have hd : (default : pastingSet σ.sigma {P'} P').1 = P' :=
    hpaste _ _ (default : pastingSet σ.sigma {P'} P').2
  have hL := essSupFamily_unique P' (fun P'' : pastingSet σ.sigma {P'} P' ↦ fun ω ↦
    ((condExp σ.sigma P''.1
      (fun ω' ↦ (upperExpectation τ.sigma {P'} P''.1 X.1 ω').toReal) ω : ℝ) : EReal))
    (by simpa [hd] using hmeas σ.sigma hσ _)
  simp only [hd] at hL
  -- reading the inner supremum back as a real random variable
  have h3 : (fun ω' ↦ (upperExpectation τ.sigma {P'} P' X.1 ω').toReal) =ᵐ[P']
      condExp τ.sigma P' X.1 := by
    filter_upwards [hup τ.sigma hτ X.1] with ω hω
    simp [hω]
  have h4 : condExp σ.sigma P' (fun ω' ↦ (upperExpectation τ.sigma {P'} P' X.1 ω').toReal) =ᵐ[P']
      condExp σ.sigma P' X.1 :=
    (condExp_congr_ae h3).trans (condExp_condExp_of_le hmono hτ)
  refine hL.trans (Filter.EventuallyEq.trans ?_ (hup σ.sigma hσ X.1).symm)
  filter_upwards [h4] with ω hω
  simp [hω]

end Singleton

section Dirac

/-- Under two Dirac scenarios, two representatives are identified exactly when they agree at the
two points. -/
example (a b : ℝ)
    (X Y : L1Rep (inferInstance : MeasurableSpace ℝ) ({Measure.dirac a, Measure.dirac b} :
      Set (Measure ℝ))) :
    (quasiSureSetoid _ _).r X Y ↔ X.1 a = Y.1 a ∧ X.1 b = Y.1 b := by
  have hX : Measurable X.1 := X.2.1
  have hY : Measurable Y.1 := Y.2.1
  have hs : MeasurableSet {ω | X.1 ω ≠ Y.1 ω} := (measurableSet_eq_fun hX hY).compl
  change (∀ P' ∈ ({Measure.dirac a, Measure.dirac b} : Set (Measure ℝ)),
    P' {ω | X.1 ω ≠ Y.1 ω} = 0) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Measure.dirac_apply' _ hs, Set.indicator_apply]
  simp

end Dirac
