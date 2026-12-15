/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ConditionalExpectation

/-!
# The step filtration of a jump chain driven by i.i.d. steps

Draft. On the space of step sequences with an i.i.d. law, the past σ-algebras
`ℱ n = σ(ω₀, …, ω_{n-1})` form a filtration; the jump chain `Y n` is `ℱ n`-measurable, and the
step `ω n` is independent of `ℱ n`, so for an `ℱ n`-measurable set `A` and a bounded test
`φ`, `E[1_A φ(Y n, ω n)] = E[1_A ∫ φ(Y n, e) dν(e)]`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace StepFiltration

variable {S : Type*} [MeasurableSpace S]

/-- The σ-algebra of the first `n` steps. -/
abbrev past (S : Type*) [MeasurableSpace S] (n : ℕ) : MeasurableSpace (ℕ → (S → S) × ℝ) :=
  ⨆ k ∈ Iio n, MeasurableSpace.comap (fun ω : ℕ → (S → S) × ℝ => ω k) inferInstance

theorem past_mono {a b : ℕ} (hab : a ≤ b) : past S a ≤ past S b :=
  iSup₂_le fun k hk => le_iSup₂ (f := fun k (_ : k ∈ Iio b) =>
    MeasurableSpace.comap (fun ω : ℕ → (S → S) × ℝ => ω k) inferInstance) k
    (lt_of_lt_of_le (mem_Iio.mp hk) hab)

theorem past_le (n : ℕ) : past S n ≤ MeasurableSpace.pi :=
  iSup₂_le fun k _ => (measurable_pi_apply k).comap_le

/-- The step filtration. -/
def filtration (S : Type*) [MeasurableSpace S] :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → (S → S) × ℝ)) where
  seq := past S
  mono' _ _ h := past_mono h
  le' := past_le

theorem measurable_step_past {k n : ℕ} (hk : k < n) :
    Measurable[past S n] fun ω : ℕ → (S → S) × ℝ => ω k :=
  (comap_measurable (fun ω : ℕ → (S → S) × ℝ => ω k)).mono
    (le_iSup₂ (f := fun k (_ : k ∈ Iio n) =>
      MeasurableSpace.comap (fun ω : ℕ → (S → S) × ℝ => ω k) inferInstance) k
      (mem_Iio.mpr hk)) le_rfl

variable [Countable S] [MeasurableSingletonClass S]

/-- The jump chain at step `m ≤ n` is measurable for the first `n` steps. -/
theorem measurable_jumpChain_past (x : S) {m n : ℕ} (hm : m ≤ n) :
    Measurable[past S n] fun ω => ctmcJumpChain x ω m := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have he : Measurable fun p : (S → S) × S => p.1 p.2 :=
      measurable_from_prod_countable_left fun y => measurable_pi_apply y
    exact he.comp ((measurable_step_past (by omega)).fst.prodMk (ih (by omega)))

variable (ν : Measure ((S → S) × ℝ)) [IsProbabilityMeasure ν]

omit [Countable S] [MeasurableSingletonClass S] in
/-- A function of the `n`-th step has, on a set of the first `n` steps, its mean times the
measure of the set. -/
theorem setIntegral_step_eq (n : ℕ) {B : Set (ℕ → (S → S) × ℝ)} (hB : MeasurableSet[past S n] B)
    {g : (S → S) × ℝ → ℝ} (hg : Measurable g) (hgi : Integrable g ν) :
    ∫ ω in B, g (ω n) ∂(Measure.infinitePi fun _ : ℕ => ν) =
      (Measure.infinitePi fun _ : ℕ => ν).real B * ∫ e, g e ∂ν := by
  set μ := Measure.infinitePi fun _ : ℕ => ν
  have hmap : μ.map (fun ω : ℕ → (S → S) × ℝ => ω n) = ν := Measure.infinitePi_map_eval _ n
  have hint : Integrable (fun ω : ℕ → (S → S) × ℝ => g (ω n)) μ := by
    rw [← hmap] at hgi
    exact (integrable_map_measure hg.aestronglyMeasurable
      (measurable_pi_apply n).aemeasurable).1 hgi
  have hfut : MeasurableSpace.comap (fun ω : ℕ → (S → S) × ℝ => ω n) inferInstance ≤
      ⨆ k ∈ Ici n, MeasurableSpace.comap (fun ω : ℕ → (S → S) × ℝ => ω k) inferInstance :=
    le_iSup₂ (f := fun k (_ : k ∈ Ici n) =>
      MeasurableSpace.comap (fun ω : ℕ → (S → S) × ℝ => ω k) inferInstance) n (mem_Ici.mpr le_rfl)
  have hind : Indep (MeasurableSpace.comap (fun ω : ℕ → (S → S) × ℝ => ω n) inferInstance)
      (past S n) μ :=
    indep_of_indep_of_le_left (ctmc_indep_infinitePi ν n).symm hfut
  have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → (S → S) × ℝ => ω n)
      inferInstance] (fun ω : ℕ → (S → S) × ℝ => g (ω n)) :=
    (hg.comp (comap_measurable _)).stronglyMeasurable
  have hce := condExp_indep_eq ((measurable_pi_apply n).comap_le) (past_le n) hsm hind
  rw [← setIntegral_condExp (past_le n) hint hB, setIntegral_congr_ae
    ((past_le n) B hB) (hce.mono fun ω h _ => h), setIntegral_const, smul_eq_mul]
  congr 1
  rw [← integral_map (measurable_pi_apply n).aemeasurable hg.aestronglyMeasurable, hmap]

/-- **Freezing the past.** For a set `A` and a state `Z` determined by the first `n` steps, and a
test `φ` dominated by an integrable function of the step,
`∫_A φ(Z, ω n) = ∫_A ∫ φ(Z, e) dν(e)`. -/
theorem setIntegral_step_state (n : ℕ) {A : Set (ℕ → (S → S) × ℝ)}
    (hA : MeasurableSet[past S n] A) {Z : (ℕ → (S → S) × ℝ) → S} (hZ : Measurable[past S n] Z)
    {φ : S → (S → S) × ℝ → ℝ} (hφ : ∀ y, Measurable (φ y)) {w : (S → S) × ℝ → ℝ}
    (hw : Integrable w ν) (hbd : ∀ y e, |φ y e| ≤ w e) :
    ∫ ω in A, φ (Z ω) (ω n) ∂(Measure.infinitePi fun _ : ℕ => ν) =
      ∫ ω in A, (∫ e, φ (Z ω) e ∂ν) ∂(Measure.infinitePi fun _ : ℕ => ν) := by
  set μ := Measure.infinitePi fun _ : ℕ => ν
  have hZm : Measurable Z := hZ.mono (past_le n) le_rfl
  have hAm : MeasurableSet A := (past_le n) A hA
  set As : S → Set (ℕ → (S → S) × ℝ) := fun y => A ∩ Z ⁻¹' {y}
  have hAs : ∀ y, MeasurableSet[past S n] (As y) := fun y =>
    hA.inter (hZ (measurableSet_singleton y))
  have hAsm : ∀ y, MeasurableSet (As y) := fun y => (past_le n) _ (hAs y)
  have hU : A = ⋃ y, As y := by
    ext ω; simp [As]
  have hdisj : Pairwise (Function.onFun Disjoint As) := by
    intro y y' hyy'
    refine Set.disjoint_left.2 fun ω h1 h2 => hyy' ?_
    exact h1.2.symm.trans h2.2
  have hmap : μ.map (fun ω : ℕ → (S → S) × ℝ => ω n) = ν := Measure.infinitePi_map_eval _ n
  have hwμ : Integrable (fun ω : ℕ → (S → S) × ℝ => w (ω n)) μ := by
    rw [← hmap] at hw
    exact (integrable_map_measure hw.1 (measurable_pi_apply n).aemeasurable).1 hw
  have hFm : Measurable fun ω : ℕ → (S → S) × ℝ => φ (Z ω) (ω n) := by
    have : Measurable fun p : S × ((S → S) × ℝ) => φ p.1 p.2 :=
      measurable_from_prod_countable_right fun y => hφ y
    exact this.comp (hZm.prodMk (measurable_pi_apply n))
  have hF : Integrable (fun ω : ℕ → (S → S) × ℝ => φ (Z ω) (ω n)) μ :=
    hwμ.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hbd _ _)
  set h : S → ℝ := fun y => ∫ e, φ y e ∂ν
  have hhb : ∀ y, |h y| ≤ ∫ e, w e ∂ν := fun y => by
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) hw (Eventually.of_forall fun e => hbd y e))
  have hG : Integrable (fun ω => h (Z ω)) μ :=
    (integrable_const (∫ e, w e ∂ν)).mono'
      ((measurable_of_countable h).comp hZm).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hhb _)
  change ∫ ω in A, φ (Z ω) (ω n) ∂μ = ∫ ω in A, h (Z ω) ∂μ
  rw [hU, integral_iUnion hAsm hdisj hF.integrableOn, integral_iUnion hAsm hdisj hG.integrableOn]
  congr 1
  funext y
  have e1 : ∫ ω in As y, φ (Z ω) (ω n) ∂μ = ∫ ω in As y, φ y (ω n) ∂μ :=
    setIntegral_congr_fun (hAsm y) fun ω hω => by rw [hω.2]
  have e2 : ∫ ω in As y, h (Z ω) ∂μ = ∫ ω in As y, h y ∂μ :=
    setIntegral_congr_fun (hAsm y) fun ω hω => by rw [hω.2]
  have hφi : Integrable (φ y) ν :=
    hw.mono' (hφ y).aestronglyMeasurable (Eventually.of_forall fun e => by
      rw [Real.norm_eq_abs]; exact hbd y e)
  rw [e1, e2, setIntegral_step_eq ν n (hAs y) (hφ y) hφi, setIntegral_const, smul_eq_mul]

end StepFiltration

end WantedExt.Biology.HamiltonJacobiLimitWanted
