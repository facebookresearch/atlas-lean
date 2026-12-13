/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.Trajectory

/-!
# Fresh episodes and past-measurable variables on the actual product stream

Product-law independence of the current episode from the past,
squares of independent factors, and the past-times-fresh product in `L^2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.StochasticApproximation.AbsorbingTD

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

/-- Past against present on the infinite episode product. -/
theorem indep_preEpisodeMeas_current (S T : Type*)
    (μ : Measure (Episode S T)) [IsProbabilityMeasure μ] (n : ℕ) :
    ProbabilityTheory.Indep (preEpisodeMeas S T n)
      (MeasurableSpace.comap (fun ω : ℕ → Episode S T => ω n) inferInstance)
      (Measure.infinitePi (fun _ : ℕ => μ)) := by
  let m : ℕ → MeasurableSpace (ℕ → Episode S T) :=
    fun k => MeasurableSpace.comap (fun ω : ℕ → Episode S T => ω k) inferInstance
  have h_le : ∀ k : ℕ, m k ≤ (MeasurableSpace.pi : MeasurableSpace (ℕ → Episode S T)) :=
    fun k => (measurable_pi_apply k).comap_le
  have hFun : iIndepFun (fun (i : ℕ) (ω : ℕ → Episode S T) => ω i)
      (Measure.infinitePi (fun _ : ℕ => μ)) := by
    apply iIndepFun_infinitePi (𝓧 := fun _ : ℕ => Episode S T)
      (m𝓧 := fun _ : ℕ => inferInstance)
      (Ω := fun _ : ℕ => Episode S T)
      (P := fun _ : ℕ => μ) (X := fun _ : ℕ => (id : Episode S T → Episode S T))
    intro i
    exact measurable_id
  have h_indep : iIndep m (Measure.infinitePi (fun _ : ℕ => μ)) := by
    have h := (iIndepFun_iff_iIndep (m := fun _ : ℕ => (inferInstance :
      MeasurableSpace (Episode S T)))
      (f := fun (i : ℕ) (ω : ℕ → Episode S T) => ω i)
      (μ := Measure.infinitePi (fun _ : ℕ => μ))).mp hFun
    simpa [m] using h
  have hJoint := indep_iSup_of_disjoint (m := m) h_le h_indep
    (S := {k : ℕ | k < n}) (T := ({n} : Set ℕ)) (by
    rw [Set.disjoint_left]
    intro a ha hb
    simp at hb
    simp at ha
    omega)
  have hCurr : MeasurableSpace.comap (fun ω : ℕ → Episode S T => ω n)
      inferInstance ≤ ⨆ _i ∈ ({n} : Set ℕ), m _i := by
    have hmem : n ∈ ({n} : Set ℕ) := Set.mem_singleton n
    have h1 : m n ≤ ⨆ _i ∈ ({n} : Set ℕ), m _i :=
      le_iSup_of_le n (le_iSup_of_le hmem le_rfl)
    exact h1
  have hPast : preEpisodeMeas S T n ≤ ⨆ _i ∈ {k : ℕ | k < n}, m _i := by
    apply iSup_le
    intro k
    have hmem : (k : ℕ) ∈ {k : ℕ | k < n} := k.isLt
    have h1 : m (k : ℕ) ≤ ⨆ _i ∈ {k : ℕ | k < n}, m _i :=
      le_iSup_of_le (k : ℕ) (le_iSup_of_le hmem le_rfl)
    simpa [m, preEpisodeMeas] using h1
  exact indep_of_indep_of_le hJoint hPast hCurr

/-- Product of two independent `L^2` real variables is `L^2`. -/
theorem memLp_two_mul_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hXY : IndepFun X Y P) : MemLp (fun ω => X ω * Y ω) 2 P := by
  have hsq : Measurable (fun x : ℝ => x ^ (2 : ℕ)) :=
    (measurable_id : Measurable (id : ℝ → ℝ)).pow_const (2 : ℕ)
  have hSq : IndepFun (fun ω => X ω ^ 2) (fun ω => Y ω ^ 2) P := by
    simpa [Function.comp_def] using hXY.comp hsq hsq
  have hXsq : Integrable (fun ω => X ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX
  have hYsq : Integrable (fun ω => Y ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mp hY
  have hProd : Integrable ((fun ω => X ω ^ 2) * (fun ω => Y ω ^ 2)) P :=
    hSq.integrable_mul hXsq hYsq
  have hAES : AEStronglyMeasurable (fun ω => X ω * Y ω) P :=
    hX.aestronglyMeasurable.mul hY.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hAES]
  have hEq : (fun ω => (X ω * Y ω) ^ 2) =
      ((fun ω => X ω ^ 2) * (fun ω => Y ω ^ 2)) := by
    funext ω
    simp [Pi.mul_apply, mul_pow]
  rwa [hEq]

/-- A past-measurable `L^2` factor times a fresh-episode `L^2` factor is `L^2`. -/
theorem memLp_two_preEpisode_mul_current (S T : Type*)
    (μ : Measure (Episode S T)) [IsProbabilityMeasure μ] (n : ℕ)
    {X : (ℕ → Episode S T) → ℝ}
    (hXmeas : @Measurable _ _ (preEpisodeMeas S T n) _ X)
    (hX2 : MemLp X 2 (Measure.infinitePi (fun _ : ℕ => μ)))
    {g : Episode S T → ℝ} (hg : Measurable g)
    (hg2 : MemLp g 2 μ) :
    MemLp (fun ω => X ω * g (ω n))
      2 (Measure.infinitePi (fun _ : ℕ => μ)) := by
  let P : Measure (ℕ → Episode S T) := Measure.infinitePi (fun _ : ℕ => μ)
  let ev : (ℕ → Episode S T) → Episode S T := fun ω => ω n
  have hMap : Measure.map ev P = μ := by
    have h := Measure.infinitePi_map_eval (fun _ : ℕ => μ) n
    simpa [P, ev] using h
  have hMP : MeasurePreserving ev P μ :=
    ⟨(measurable_pi_apply n), hMap⟩
  have hG2 : MemLp (g ∘ ev) 2 P := hg2.comp_measurePreserving hMP
  have hEvalSelf : @Measurable _ _ (MeasurableSpace.comap ev inferInstance)
      _ ev := Measurable.of_comap_le le_rfl
  have hCompMeas : @Measurable _ _ (MeasurableSpace.comap ev inferInstance)
      _ (g ∘ ev) := hg.comp hEvalSelf
  have hGcomap : MeasurableSpace.comap (g ∘ ev) inferInstance ≤
      MeasurableSpace.comap ev inferInstance := hCompMeas.comap_le
  have hXcomap : MeasurableSpace.comap X inferInstance ≤
      preEpisodeMeas S T n := hXmeas.comap_le
  have hBase := indep_preEpisodeMeas_current S T μ n
  have hInd : Indep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap (g ∘ ev) inferInstance) P :=
    indep_of_indep_of_le hBase hXcomap hGcomap
  have hIndepFun : IndepFun X (g ∘ ev) P :=
    (IndepFun_iff_Indep X (g ∘ ev) P).mpr hInd
  have hMem := memLp_two_mul_of_indep (P := P) hX2 hG2 hIndepFun
  simpa [Function.comp_apply, ev] using hMem

/-- Conditional expectation of a fresh-episode integrand given the finite past.

Given all finite-past information `preEpisodeMeas S T n` and a past-measurable
covariate `X`, the conditional expectation of `f (X ω, ω n)` is almost surely
the fiber mean `∫ y, f (X ω, y) ∂μ`.  The past and the coordinate `ω n` are
independent under the infinite product law, so integration over the fresh
coordinate factors through Fubini.  Checking the defining set-integral identity
on every past-measurable set uses a real marker encoding the set. -/
theorem condExp_past_fresh_eq_integral (S T : Type*) (A : Type*)
    [MeasurableSpace A]
    (μ : Measure (Episode S T)) [IsProbabilityMeasure μ] (n : ℕ)
    (X : (ℕ → Episode S T) → A)
    (hX : @Measurable _ _ (preEpisodeMeas S T n) _ X)
    (f : A × Episode S T → ℝ) (hf : Measurable f)
    (hint : Integrable (fun ω => f (X ω, ω n))
      (Measure.infinitePi (fun _ : ℕ => μ))) :
    (fun ω => ∫ y, f (X ω, y) ∂μ) =ᵐ[Measure.infinitePi (fun _ : ℕ => μ)]
      ((Measure.infinitePi (fun _ : ℕ => μ))[fun ω => f (X ω, ω n)
        | preEpisodeMeas S T n]) := by
  let P : Measure (ℕ → Episode S T) := Measure.infinitePi (fun _ : ℕ => μ)
  let ev : (ℕ → Episode S T) → Episode S T := fun ω => ω n
  have hMapEv : Measure.map ev P = μ := by
    have h := Measure.infinitePi_map_eval (fun _ : ℕ => μ) n
    simpa [P, ev] using h
  have hAEEv : AEMeasurable ev P := (measurable_pi_apply n).aemeasurable
  have hBase := indep_preEpisodeMeas_current S T μ n
  have hm_le : preEpisodeMeas S T n ≤
      (MeasurableSpace.pi : MeasurableSpace (ℕ → Episode S T)) := by
    simp only [preEpisodeMeas]
    apply iSup_le
    intro k
    exact (measurable_pi_apply (k : ℕ)).comap_le
  -- Universal local fact: transport to the product of the past pushforward and `μ`.
  have key : ∀ {B : Type _} [MeasurableSpace B] (Z : (ℕ → Episode S T) → B),
      @Measurable _ _ (preEpisodeMeas S T n) _ Z →
      ∀ (g : B × Episode S T → ℝ), Measurable g →
      Integrable (fun ω => g (Z ω, ω n)) P →
      (Integrable g ((Measure.map Z P).prod μ)
        ∧ Integrable (fun ω => ∫ y, g (Z ω, y) ∂μ) P
        ∧ ∫ ω, g (Z ω, ω n) ∂P
          = ∫ ω, (∫ y, g (Z ω, y) ∂μ) ∂P) := by
    intro B _ Z hZ g hg hintg
    have hZcomap : MeasurableSpace.comap Z inferInstance ≤
        preEpisodeMeas S T n := hZ.comap_le
    have hEvComap : MeasurableSpace.comap ev inferInstance ≤
        MeasurableSpace.comap ev inferInstance := le_rfl
    have hInd : Indep (MeasurableSpace.comap Z inferInstance)
        (MeasurableSpace.comap ev inferInstance) P :=
      indep_of_indep_of_le hBase hZcomap hEvComap
    have hIndepFun : IndepFun Z ev P :=
      (IndepFun_iff_Indep Z ev P).mpr hInd
    have hZae : AEMeasurable Z P := (hZ.mono hm_le le_rfl).aemeasurable
    have hJoint : Measure.map (fun ω => (Z ω, ev ω)) P
        = (Measure.map Z P).prod μ := by
      have h := hIndepFun.map_prod_eq_prod_map_map hZae hAEEv
      rwa [hMapEv] at h
    let J : (ℕ → Episode S T) → B × Episode S T := fun ω => (Z ω, ev ω)
    have hPair_ae : AEMeasurable J P := hZae.prodMk hAEEv
    have hg_ae : AEStronglyMeasurable g (Measure.map J P) :=
      hg.stronglyMeasurable.aestronglyMeasurable
    have hTrans : Integrable g (Measure.map J P) :=
      (integrable_map_measure hg_ae hPair_ae).mpr hintg
    have hIntProd : Integrable g ((Measure.map Z P).prod μ) := by
      rwa [hJoint] at hTrans
    have hmap : ∫ z, g z ∂(Measure.map J P) = ∫ ω, g (J ω) ∂P :=
      integral_map hPair_ae hg_ae
    have hIntEq : ∫ ω, g (Z ω, ev ω) ∂P
        = ∫ z, ∫ y, g (z, y) ∂μ ∂(Measure.map Z P) := by
      have h := hmap.symm
      rw [hJoint] at h
      rw [h]
      exact integral_prod g hIntProd
    have hFibInt : Integrable (fun z => ∫ y, g (z, y) ∂μ) (Measure.map Z P) :=
      hIntProd.integral_prod_left
    have hFib_ae : AEStronglyMeasurable
        (fun z => ∫ y, g (z, y) ∂μ) (Measure.map Z P) :=
      hFibInt.aestronglyMeasurable
    have hCompInt : Integrable (fun ω => ∫ y, g (Z ω, y) ∂μ) P :=
      ((integrable_map_measure hFib_ae hZae).mp hFibInt).congr (by
        filter_upwards with ω
        rfl)
    have hFinal : ∫ ω, g (Z ω, ev ω) ∂P
        = ∫ ω, (∫ y, g (Z ω, y) ∂μ) ∂P := by
      rw [hIntEq]
      exact integral_map hZae hFib_ae
    simp only [ev] at hFinal ⊢
    exact ⟨hIntProd, hCompInt, hFinal⟩
  obtain ⟨hProdBase, hFibBase, hEqBase⟩ := key X hX f hf hint
  have hFibMeas : Measurable (fun z : A => ∫ y, f (z, y) ∂μ) := by
    have hsm : StronglyMeasurable (Function.uncurry (fun z y => f (z, y))) :=
      hf.stronglyMeasurable
    have := hsm.integral_prod_right (ν := μ)
    simpa [Function.uncurry] using this.measurable
  have hFibPast : @Measurable _ _ (preEpisodeMeas S T n) _
      (fun ω => ∫ y, f (X ω, y) ∂μ) :=
    hFibMeas.comp hX
  apply ae_eq_condExp_of_forall_setIntegral_eq (hm := hm_le) hint
    (fun s _ _ => hFibBase.integrableOn) _
    hFibPast.stronglyMeasurable.aestronglyMeasurable
  intro D hD _
  -- Test on `D` via the marker `(1_D, X)`.
  let ZD : (ℕ → Episode S T) → ℝ × A :=
    fun ω => (D.indicator (1 : (ℕ → Episode S T) → ℝ) ω, X ω)
  have hInd1 : @Measurable _ _ (preEpisodeMeas S T n) _
      (fun ω : ℕ → Episode S T => D.indicator (1 : (ℕ → Episode S T) → ℝ) ω) := by
    exact Measurable.indicator measurable_const hD
  have hZD : @Measurable _ _ (preEpisodeMeas S T n) _ ZD :=
    (hInd1.prodMk hX)
  let gD : (ℝ × A) × Episode S T → ℝ := fun p => p.1.1 * f (p.1.2, p.2)
  have hgD : Measurable gD :=
    (measurable_fst.comp measurable_fst).mul (hf.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hRealEq : (fun ω => gD (ZD ω, ω n))
      = D.indicator (fun ω => f (X ω, ω n)) := by
    funext ω
    simp only [ZD, gD]
    by_cases hω : ω ∈ D
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  have hRealInt : Integrable (fun ω => gD (ZD ω, ω n)) P := by
    rw [hRealEq]
    exact hint.indicator (hm_le _ hD)
  obtain ⟨_, hFibDInt, hEqD⟩ := key ZD hZD gD hgD hRealInt
  -- Fiber mean extracts the marker scalar, including `b = 0`.
  have hFibForm : ∀ (b : ℝ) (x : A), (∫ y, gD ((b, x), y) ∂μ)
      = b * (∫ y, f (x, y) ∂μ) := by
    intro b x
    simp only [gD]
    rw [integral_const_mul]
  have hCompForm : (fun ω => ∫ y, gD (ZD ω, y) ∂μ)
      = D.indicator (fun ω => ∫ y, f (X ω, y) ∂μ) := by
    funext ω
    simp only [ZD]
    rw [hFibForm]
    by_cases hω : ω ∈ D
    · simp [Set.indicator_of_mem hω]
    · simp [Set.indicator_of_notMem hω]
  have hLeft : ∫ ω, gD (ZD ω, ω n) ∂P
      = ∫ ω in D, f (X ω, ω n) ∂P := by
    rw [hRealEq]
    exact integral_indicator (hm_le _ hD)
  have hRight : ∫ ω, (∫ y, gD (ZD ω, y) ∂μ) ∂P
      = ∫ ω in D, (∫ y, f (X ω, y) ∂μ) ∂P := by
    rw [hCompForm]
    exact integral_indicator (hm_le _ hD)
  rw [hLeft, hRight] at hEqD
  -- `ae_eq_condExp_of_forall_setIntegral_eq` orients as `∫ g = ∫ f`.
  exact hEqD.symm

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
