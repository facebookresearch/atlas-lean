/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.LocalPrivacyMinimax

/-!
# Tests for sequentially interactive local differential privacy

* A channel that releases draws from fixed laws, whatever the data, is non-interactive and
  `ε`-locally differentially private for every `ε ≥ 0`, and its transcript law is a probability
  measure.
* A channel whose second respondent copies the first release is `0`-locally differentially
  private but not non-interactive.
* With one respondent, the transcript law is the law of the release when the raw datum is drawn
  from `P`.
* The locally private minimax risk is at most the worst-case loss of a constant estimator, and at
  most the non-interactive one; the central risk is at most the worst-case loss of a constant
  estimator.
-/

@[expose] public section

namespace Cslib.Crypto.PrivacyTests

open MeasureTheory ProbabilityTheory Cslib.Crypto.Privacy
open scoped ENNReal NNReal

variable {𝒳 : Type} [MeasurableSpace 𝒳]

/-- The channel in which respondent `i` releases a draw from a fixed law `μ i`, whatever the raw
datum and the earlier releases. -/
noncomputable def constChannel {Z : ℕ → Type} [∀ i, MeasurableSpace (Z i)] (n : ℕ)
    (μ : ∀ i, Measure (Z i)) : (i : Fin n) → Kernel (𝒳 × ((j : Fin i) → Z j)) (Z i) :=
  fun i ↦ Kernel.const _ (μ i)

theorem constChannel_isSequentialLDPChannel {Z : ℕ → Type} [∀ i, MeasurableSpace (Z i)] (n : ℕ)
    (μ : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (μ i)] {ε : ℝ} (hε : 0 ≤ ε) :
    IsSequentialLDPChannel ε (constChannel (𝒳 := 𝒳) n μ) := by
  refine ⟨fun i ↦ ?_, fun i z x y _ S _ ↦ ?_⟩
  · rw [constChannel]
    infer_instance
  · simp only [constChannel, Kernel.const_apply, add_zero]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (Real.one_le_exp hε))

/-- A channel that ignores the earlier releases is non-interactive. -/
example {Z : ℕ → Type} [∀ i, MeasurableSpace (Z i)] (n : ℕ) (μ : ∀ i, Measure (Z i)) :
    IsNonInteractive (constChannel (𝒳 := 𝒳) n μ) :=
  fun _ _ _ _ ↦ rfl

/-- Non-vacuity: the transcript law of a channel of Markov kernels is a probability measure, so
it is not the zero measure, under which every risk would vanish. -/
example {Z : ℕ → Type} [∀ i, MeasurableSpace (Z i)] (n : ℕ) (μ : ∀ i, Measure (Z i))
    [∀ i, IsProbabilityMeasure (μ i)] (P : ProbabilityMeasure 𝒳) :
    transcriptLaw (constChannel (𝒳 := 𝒳) n μ) P Set.univ = 1 := by
  have := isProbabilityMeasure_transcriptLaw (constChannel_isSequentialLDPChannel n μ le_rfl).1 P
  exact measure_univ

/-- Two respondents with bits: the first releases `true`, the second copies the first release. -/
noncomputable def copyChannel : (i : Fin 2) → Kernel (Bool × ((j : Fin i) → Bool)) Bool
  | ⟨0, _⟩ => Kernel.const _ (Measure.dirac true)
  | ⟨1, _⟩ => Kernel.deterministic (fun p ↦ p.2 ⟨0, Nat.one_pos⟩)
      ((measurable_pi_apply _).comp measurable_snd)

/-- The copying channel ignores the raw data, so it is `0`-locally differentially private. -/
example : IsSequentialLDPChannel (Z := fun _ ↦ Bool) 0 copyChannel := by
  refine ⟨fun i ↦ ?_, fun i z x y _ S _ ↦ ?_⟩
  · fin_cases i <;> simp only [copyChannel] <;> infer_instance
  · have h : copyChannel i (x, z) = copyChannel i (y, z) := by
      fin_cases i <;> simp [copyChannel, Kernel.deterministic_apply]
    dsimp only
    rw [h, Real.exp_zero, ENNReal.ofReal_one, one_mul, add_zero]

/-- The copying channel is interactive: the law of the second release depends on the first. -/
example : ¬ IsNonInteractive (Z := fun _ ↦ Bool) copyChannel := by
  intro h
  have := congrArg (fun μ : Measure Bool ↦ μ {true}) (h 1 true (fun _ ↦ true) (fun _ ↦ false))
  simp [copyChannel, Kernel.deterministic_apply] at this

/-- With one respondent, the release has the law `∫ Q_0(· | x) dP(x)`. -/
example {Z : ℕ → Type} [∀ i, MeasurableSpace (Z i)]
    (Q : (i : Fin 1) → Kernel (𝒳 × ((j : Fin i) → Z j)) (Z i)) [IsMarkovKernel (Q 0)]
    (P : ProbabilityMeasure 𝒳) {B : Set (Z 0)} (hB : MeasurableSet B) :
    transcriptLaw Q P {z | z 0 ∈ B} = ∫⁻ x, Q 0 (x, fun j ↦ Fin.elim0 j) B ∂(P : Measure 𝒳) := by
  have hmeas : MeasurableSet {z : (i : Fin 1) → Z i | z 0 ∈ B} := measurable_pi_apply 0 hB
  have : ∀ i, IsMarkovKernel (mixtureKernel Q P i) := fun i ↦ by
    rw [Fin.fin_one_eq_zero i, mixtureKernel]
    infer_instance
  have hpre : Prod.mk (fun j ↦ Fin.elim0 j) ⁻¹'
      ((fun p : ((j : Fin 0) → Z j) × Z 0 ↦
        (Fin.snoc (α := fun j : Fin 1 ↦ Z j) p.1 p.2 : (j : Fin 1) → Z j)) ⁻¹'
        {z | z 0 ∈ B}) = B := by
    ext w
    rfl
  rw [transcriptLaw, transcriptLawPrefix, transcriptLawPrefix,
    Measure.map_apply measurable_snoc_pair hmeas,
    Measure.compProd_apply (measurable_snoc_pair hmeas),
    lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left (measurable_snoc_pair hmeas)), hpre]
  change (Q 0 ∘ₖ (Kernel.const _ (P : Measure 𝒳) ×ₖ Kernel.id)) (fun j ↦ Fin.elim0 j) B = _
  rw [Kernel.comp_apply' _ _ _ hB, Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply,
    lintegral_prod _ (Kernel.measurable_coe _ hB).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  exact lintegral_dirac' _ ((Kernel.measurable_coe _ hB).comp measurable_prodMk_left)

/-- Non-vacuity of the infimum: for `ε ≥ 0` the locally private minimax risk is at most the
worst-case loss of the estimator that always answers `t`, through the channel that releases the
unit. -/
example {Θ : Type} [MeasurableSpace Θ] (𝔓 : Set (ProbabilityMeasure 𝒳)) (θ : 𝔓 → Θ)
    (ρ : Θ → Θ → ℝ≥0) (Φ : ℝ≥0 → ℝ≥0) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (t : Θ) :
    ldpMinimaxRisk 𝔓 θ ρ Φ n ε ≤ ⨆ P : 𝔓, (Φ (ρ t (θ P)) : ℝ≥0∞) := by
  have hQ := constChannel_isSequentialLDPChannel (𝒳 := 𝒳) (Z := fun _ ↦ PUnit) n
    (fun _ ↦ Measure.dirac PUnit.unit) hε
  refine iInf_le_of_le (fun _ ↦ PUnit) <| iInf_le_of_le (fun _ ↦ inferInstance) <|
    iInf_le_of_le _ <| iInf_le_of_le hQ <| iInf_le_of_le (fun _ ↦ t) <|
    iInf_le_of_le measurable_const <| iSup_mono fun P ↦ ?_
  have := isProbabilityMeasure_transcriptLaw (Z := fun _ ↦ PUnit) hQ.1 (P : ProbabilityMeasure 𝒳)
  simp [lintegral_const]

/-- Restricting to non-interactive channels can only raise the locally private minimax risk. -/
example {Θ : Type} [MeasurableSpace Θ] (𝔓 : Set (ProbabilityMeasure 𝒳)) (θ : 𝔓 → Θ)
    (ρ : Θ → Θ → ℝ≥0) (Φ : ℝ≥0 → ℝ≥0) (n : ℕ) (ε : ℝ) :
    ldpMinimaxRisk 𝔓 θ ρ Φ n ε ≤ nonInteractiveLDPMinimaxRisk 𝔓 θ ρ Φ n ε :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    le_iInf fun _ ↦ le_rfl

/-- Non-vacuity of the infimum: for `ε ≥ 0` the central risk is at most the worst-case loss of the
mechanism that always answers `t`. -/
example {Θ : Type} [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (𝔓 : Set (ProbabilityMeasure 𝒳)) (θ : 𝔓 → Θ) (ρ : Θ → Θ → ℝ≥0) (Φ : ℝ≥0 → ℝ≥0) (n : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ≥0∞) (t : Θ) :
    centralDPMinimaxRisk 𝔓 θ ρ Φ n ε δ ≤ ⨆ P : 𝔓, (Φ (ρ t (θ P)) : ℝ≥0∞) := by
  refine iInf_le_of_le (Kernel.const _ (Measure.dirac t)) <| iInf_le_of_le inferInstance <|
    iInf_le_of_le ?_ <| iSup_mono fun P ↦ ?_
  · intro x y _ S _
    simp only [Kernel.const_apply]
    exact le_add_right (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (Real.one_le_exp hε)))
  · simp [lintegral_const]

end Cslib.Crypto.PrivacyTests
