/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.AverageReplaceOne

/-!
# Expected-gap identity for on-average replace-one stability

The expected generalization gap of a seeded learner — expected true risk minus empirical
risk — equals the expected loss difference between the hypothesis learned from a replaced
sample and the hypothesis learned from the original sample, both evaluated at the replaced
original example (Shalev-Shwartz and Ben-David, *Understanding Machine Learning: From Theory
to Algorithms*, §13.2, Theorem 13.2, Eq. (13.6)). On-average replace-one stability at a rate
(`IsOnAverageReplaceOneStable`, the fixed-size seeded form of Definition 13.3) therefore
bounds the expected gap by that rate.

## Main results

- `map_update_eval_prod_pi`: the joint replace-and-evaluate map preserves the product law.
- `integral_risk_sub_empiricalRisk_eq`: the expected-gap identity.
- `IsOnAverageReplaceOneStable.integral_risk_sub_empiricalRisk_le`: stability bounds the gap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- **Replace-and-evaluate preserves the joint law.** Fix a coordinate `i`. If `S ~ ν^{⊗m}`
and `z' ~ ν` are independent, then the pair `(Function.update S i z', S i)` of the replaced
sample and the original chosen example again has law `ν^{⊗m} ⊗ ν`: the replaced sample keeps
the sample law while the original `S i` is independent of it. This is the exchangeability
ingredient behind the on-average stability identity; it sits next to the first-marginal
statement `map_update_prod_pi`.

Source: the exchange step in the proof of Theorem 13.2 of Shalev-Shwartz and Ben-David,
*Understanding Machine Learning: From Theory to Algorithms*, §13.2. -/
theorem map_update_eval_prod_pi {𝒵 : Type*} [MeasurableSpace 𝒵] {m : ℕ}
    (ν : Measure 𝒵) [IsProbabilityMeasure ν] (i : Fin m) :
    ((Measure.pi fun _ : Fin m => ν).prod ν).map
        (fun p => (Function.update p.1 i p.2, p.1 i)) =
      (Measure.pi fun _ : Fin m => ν).prod ν := by
  have hφ : Measurable (fun p : (Fin m → 𝒵) × 𝒵 => (Function.update p.1 i p.2, p.1 i)) :=
    measurable_update'.prodMk ((measurable_pi_apply i).comp measurable_fst)
  symm
  refine Measure.prod_eq_generateFrom
    (C := Set.univ.pi '' Set.univ.pi fun _ : Fin m => {s : Set 𝒵 | MeasurableSet s})
    (D := {t : Set 𝒵 | MeasurableSet t}) generateFrom_pi
    MeasurableSpace.generateFrom_measurableSet isPiSystem_pi
    MeasurableSpace.isPiSystem_measurableSet
    (Measure.FiniteSpanningSetsIn.pi fun _ => ν.toFiniteSpanningSetsIn)
    ν.toFiniteSpanningSetsIn ?_
  intro s hs t ht
  obtain ⟨s₀, hs₀mem, rfl⟩ := hs
  rw [Set.mem_univ_pi] at hs₀mem
  simp only [Set.mem_ofPred_eq] at hs₀mem
  have ht' : MeasurableSet t := ht
  have hbox : ∀ j, MeasurableSet (Function.update s₀ i t j) := fun j => by
    by_cases hj : j = i
    · subst hj
      simpa using ht'
    · rw [Function.update_of_ne hj]
      exact hs₀mem j
  have hpre : (fun p : (Fin m → 𝒵) × 𝒵 => (Function.update p.1 i p.2, p.1 i)) ⁻¹'
        (Set.univ.pi s₀ ×ˢ t) =
        Set.univ.pi (Function.update s₀ i t) ×ˢ s₀ i := by
    ext ⟨S, z⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j => ?_, by simpa using h1 i⟩
      by_cases hj : j = i
      · subst hj
        simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
    · rintro ⟨h1, h2⟩
      refine ⟨fun j => ?_, by simpa using h1 i⟩
      by_cases hj : j = i
      · subst hj
        simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [Measure.map_apply hφ ((MeasurableSet.univ_pi hs₀mem).prod ht'), hpre,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun j => ν (s₀ j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => ν (Function.update s₀ i t j))
      (Finset.mem_univ i)]
  simp only [Function.update_self]
  have hE : ∏ x ∈ Finset.univ.erase i, ν (Function.update s₀ i t x) =
      ∏ x ∈ Finset.univ.erase i, ν (s₀ x) :=
    Finset.prod_congr rfl fun j hj => by
      show ν (Function.update s₀ i t j) = ν (s₀ j)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hE]
  ring

private lemma slice_lintegral_le (𝒵 R : Type*) [MeasurableSpace 𝒵]
    [MeasurableSpace R] (m : ℕ) [NeZero m] (j : Fin m)
    (W : (Fin m → 𝒵) × 𝒵 × Fin m × R → ENNReal) (hW : Measurable W)
    (ν : Measure 𝒵) [IsProbabilityMeasure ν] (ρ : Measure R)
    [IsProbabilityMeasure ρ] :
    ∫⁻ y, W (y.1, y.2.1, j, y.2.2)
        ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) ≤
      (m : ENNReal) * ∫⁻ x, W x
        ∂((Measure.pi fun _ : Fin m => ν).prod
          (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) := by
  have hm0 : (m : ENNReal) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hmTop : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hUj : (uniformOn (Set.univ : Set (Fin m))) {j} = (m⁻¹ : ENNReal) := by
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  have he : Measurable
      (fun y : (Fin m → 𝒵) × 𝒵 × R => (y.1, y.2.1, j, y.2.2)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_const.prodMk (measurable_snd.comp measurable_snd)))
  have hWj : Measurable fun y : (Fin m → 𝒵) × 𝒵 × R =>
      W (y.1, y.2.1, j, y.2.2) := hW.comp he
  have hfib1 : ∀ S : Fin m → 𝒵, Measurable fun w : 𝒵 × R =>
      W (S, w.1, j, w.2) := fun S =>
    hW.comp (measurable_const.prodMk
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have hfib1Eq : ∀ S : Fin m → 𝒵, ∫⁻ w, W (S, w.1, j, w.2) ∂(ν.prod ρ) =
      ∫⁻ z', ∫⁻ r, W (S, z', j, r) ∂ρ ∂ν :=
    fun S => lintegral_prod _ ((hfib1 S).aemeasurable)
  have hLHS : ∫⁻ y, W (y.1, y.2.1, j, y.2.2)
      ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) =
      ∫⁻ S, ∫⁻ z', ∫⁻ r, W (S, z', j, r) ∂ρ ∂ν
        ∂(Measure.pi fun _ : Fin m => ν) := by
    rw [lintegral_prod _ hWj.aemeasurable]
    simp only [hfib1Eq]
  have hfib2 : ∀ S : Fin m → 𝒵, Measurable fun w : 𝒵 × Fin m × R =>
      W (S, w.1, w.2.1, w.2.2) := fun S =>
    hW.comp (measurable_const.prodMk measurable_id)
  have hfib2Eq : ∀ S : Fin m → 𝒵,
      ∫⁻ w, W (S, w.1, w.2.1, w.2.2)
        ∂(ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ)) =
      ∫⁻ z', ∫⁻ v, W (S, z', v.1, v.2) ∂((uniformOn (Set.univ : Set (Fin m))).prod ρ)
        ∂ν := fun S => lintegral_prod _ ((hfib2 S).aemeasurable)
  have hfib3 : ∀ S : Fin m → 𝒵, ∀ z' : 𝒵, Measurable fun v : Fin m × R =>
      W (S, z', v.1, v.2) := fun S z' =>
    hW.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hfib3Eq : ∀ S : Fin m → 𝒵, ∀ z' : 𝒵,
      ∫⁻ v, W (S, z', v.1, v.2) ∂((uniformOn (Set.univ : Set (Fin m))).prod ρ) =
      ∫⁻ i, ∫⁻ r, W (S, z', i, r) ∂ρ ∂(uniformOn (Set.univ : Set (Fin m))) :=
    fun S z' => lintegral_prod _ ((hfib3 S z').aemeasurable)
  have hRHS : ∫⁻ x, W x
      ∂((Measure.pi fun _ : Fin m => ν).prod
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) =
      ∫⁻ S, ∫⁻ z', ∫⁻ i, ∫⁻ r, W (S, z', i, r) ∂ρ
        ∂(uniformOn (Set.univ : Set (Fin m))) ∂ν
        ∂(Measure.pi fun _ : Fin m => ν) := by
    rw [lintegral_prod _ hW.aemeasurable]
    simp only [hfib2Eq, hfib3Eq]
  have hW4 : Measurable (fun q : (((Fin m → 𝒵) × 𝒵) × Fin m) × R =>
      W (q.1.1.1, q.1.1.2, q.1.2, q.2)) :=
    hW.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hK : Measurable (fun t : ((Fin m → 𝒵) × 𝒵) × Fin m =>
      ∫⁻ r, W (t.1.1, t.1.2, t.2, r) ∂ρ) :=
    Measurable.lintegral_prod_right hW4
  have hH2 : Measurable (fun p : (Fin m → 𝒵) × 𝒵 =>
      ∫⁻ i, ∫⁻ r, W (p.1, p.2, i, r) ∂ρ ∂(uniformOn (Set.univ : Set (Fin m)))) :=
    Measurable.lintegral_prod_right hK
  have hH1 : Measurable (fun S : Fin m → 𝒵 =>
      ∫⁻ z', ∫⁻ i, ∫⁻ r, W (S, z', i, r) ∂ρ
        ∂(uniformOn (Set.univ : Set (Fin m))) ∂ν) :=
    Measurable.lintegral_prod_right hH2
  have hpt : ∀ S : Fin m → 𝒵, ∀ z' : 𝒵, ∫⁻ r, W (S, z', j, r) ∂ρ ≤
      (m : ENNReal) * ∫⁻ i, ∫⁻ r, W (S, z', i, r) ∂ρ
        ∂(uniformOn (Set.univ : Set (Fin m))) := by
    intro S z'
    have h1 : (∫⁻ r, W (S, z', j, r) ∂ρ) *
        (uniformOn (Set.univ : Set (Fin m))) {j} ≤
        ∫⁻ i, ∫⁻ r, W (S, z', i, r) ∂ρ
          ∂(uniformOn (Set.univ : Set (Fin m))) := by
      have hle := setLIntegral_le_lintegral
        (μ := uniformOn (Set.univ : Set (Fin m))) {j}
        (fun i => ∫⁻ r, W (S, z', i, r) ∂ρ)
      rwa [lintegral_singleton] at hle
    rw [hUj] at h1
    have h2 : ∫⁻ r, W (S, z', j, r) ∂ρ = (m : ENNReal) *
        ((∫⁻ r, W (S, z', j, r) ∂ρ) * (m⁻¹ : ENNReal)) := by
      rw [mul_left_comm, ENNReal.mul_inv_cancel hm0 hmTop, mul_one]
    rw [h2]
    gcongr
  rw [hLHS, hRHS]
  have hmono : ∀ S : Fin m → 𝒵, ∫⁻ z', ∫⁻ r, W (S, z', j, r) ∂ρ ∂ν ≤
      (m : ENNReal) * ∫⁻ z', ∫⁻ i, ∫⁻ r, W (S, z', i, r) ∂ρ
        ∂(uniformOn (Set.univ : Set (Fin m))) ∂ν := by
    intro S
    have hWS : Measurable (Function.uncurry
        (fun (q : 𝒵 × Fin m) r => W (S, q.1, q.2, r))) :=
      hW.comp (measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hKS : Measurable (fun q : 𝒵 × Fin m =>
        ∫⁻ r, W (S, q.1, q.2, r) ∂ρ) :=
      Measurable.lintegral_prod_right hWS
    have hfibS : Measurable fun z' : 𝒵 =>
        ∫⁻ i, ∫⁻ r, W (S, z', i, r) ∂ρ ∂(uniformOn (Set.univ : Set (Fin m))) :=
      Measurable.lintegral_prod_right hKS
    rw [← lintegral_const_mul _ hfibS]
    exact lintegral_mono_ae (Filter.Eventually.of_forall fun z' => hpt S z')
  calc ∫⁻ S, ∫⁻ z', ∫⁻ r, W (S, z', j, r) ∂ρ ∂ν
        ∂(Measure.pi fun _ : Fin m => ν) ≤
        ∫⁻ S, ((m : ENNReal) * ∫⁻ z', ∫⁻ i, ∫⁻ r, W (S, z', i, r) ∂ρ
          ∂(uniformOn (Set.univ : Set (Fin m))) ∂ν)
          ∂(Measure.pi fun _ : Fin m => ν) :=
      lintegral_mono_ae (Filter.Eventually.of_forall hmono)
    _ = (m : ENNReal) * ∫⁻ S, ∫⁻ z', ∫⁻ i, ∫⁻ r, W (S, z', i, r) ∂ρ
        ∂(uniformOn (Set.univ : Set (Fin m))) ∂ν
        ∂(Measure.pi fun _ : Fin m => ν) := lintegral_const_mul _ hH1

private lemma slice_integrable (𝒵 R : Type*) [MeasurableSpace 𝒵]
    [MeasurableSpace R] (m : ℕ) [NeZero m]
    (F : (Fin m → 𝒵) × 𝒵 × Fin m × R → ℝ)
    (ν : Measure 𝒵) [IsProbabilityMeasure ν] (ρ : Measure R)
    [IsProbabilityMeasure ρ]
    (hF : Integrable F ((Measure.pi fun _ : Fin m => ν).prod
      (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ)))) (j : Fin m) :
    Integrable (fun y : (Fin m → 𝒵) × 𝒵 × R => F (y.1, y.2.1, j, y.2.2))
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) := by
  obtain ⟨g, hg, haeFg⟩ := hF.aestronglyMeasurable
  have he : Measurable
      (fun y : (Fin m → 𝒵) × 𝒵 × R => (y.1, y.2.1, j, y.2.2)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_const.prodMk (measurable_snd.comp measurable_snd)))
  have hnull0 : ((Measure.pi fun _ : Fin m => ν).prod
      (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ)))
      {x | F x ≠ g x} = 0 :=
    ae_iff.mp haeFg
  obtain ⟨T, hNT, hTmeas, hTnull⟩ :=
    exists_measurable_superset_of_null hnull0
  have hTjmeas : MeasurableSet
      {y : (Fin m → 𝒵) × 𝒵 × R | (y.1, y.2.1, j, y.2.2) ∈ T} := he hTmeas
  have hWind : Measurable (T.indicator (1 : (Fin m → 𝒵) × 𝒵 × Fin m × R → ENNReal)) :=
    Measurable.indicator measurable_const hTmeas
  have hle := slice_lintegral_le 𝒵 R m j _ hWind ν ρ
  have hptEq : ∀ y : (Fin m → 𝒵) × 𝒵 × R,
      T.indicator (1 : (Fin m → 𝒵) × 𝒵 × Fin m × R → ENNReal) (y.1, y.2.1, j, y.2.2) =
      {y : (Fin m → 𝒵) × 𝒵 × R | (y.1, y.2.1, j, y.2.2) ∈ T}.indicator
        (1 : (Fin m → 𝒵) × 𝒵 × R → ENNReal) y := by
    intro y
    by_cases hy : (y.1, y.2.1, j, y.2.2) ∈ T
    · have hyj : y ∈ {y : (Fin m → 𝒵) × 𝒵 × R | (y.1, y.2.1, j, y.2.2) ∈ T} := hy
      rw [Set.indicator_of_mem hy _, Set.indicator_of_mem hyj _, Pi.one_apply,
        Pi.one_apply]
    · have hynj : y ∉ {y : (Fin m → 𝒵) × 𝒵 × R | (y.1, y.2.1, j, y.2.2) ∈ T} := hy
      rw [Set.indicator_of_notMem hy _, Set.indicator_of_notMem hynj _]
  have hEqT : (fun y : (Fin m → 𝒵) × 𝒵 × R =>
      T.indicator (1 : (Fin m → 𝒵) × 𝒵 × Fin m × R → ENNReal) (y.1, y.2.1, j, y.2.2)) =ᵐ[
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ))]
      (fun y : (Fin m → 𝒵) × 𝒵 × R =>
        {y : (Fin m → 𝒵) × 𝒵 × R | (y.1, y.2.1, j, y.2.2) ∈ T}.indicator
          (1 : (Fin m → 𝒵) × 𝒵 × R → ENNReal) y) :=
    Filter.Eventually.of_forall hptEq
  have hL : ∫⁻ y : (Fin m → 𝒵) × 𝒵 × R,
      T.indicator (1 : (Fin m → 𝒵) × 𝒵 × Fin m × R → ENNReal) (y.1, y.2.1, j, y.2.2)
      ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) =
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ))
        {y : (Fin m → 𝒵) × 𝒵 × R | (y.1, y.2.1, j, y.2.2) ∈ T} := by
    rw [← lintegral_indicator_one hTjmeas]
    exact lintegral_congr_ae hEqT
  have hR : ∫⁻ x : (Fin m → 𝒵) × 𝒵 × Fin m × R,
      T.indicator (1 : (Fin m → 𝒵) × 𝒵 × Fin m × R → ENNReal) x
      ∂((Measure.pi fun _ : Fin m => ν).prod
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) =
      ((Measure.pi fun _ : Fin m => ν).prod
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) T :=
    lintegral_indicator_one hTmeas
  have hTjnull : ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ))
      {y : (Fin m → 𝒵) × 𝒵 × R | (y.1, y.2.1, j, y.2.2) ∈ T} = 0 := by
    rw [hL, hR, hTnull, mul_zero] at hle
    exact le_antisymm hle zero_le
  have hsub : {y : (Fin m → 𝒵) × 𝒵 × R |
      F (y.1, y.2.1, j, y.2.2) ≠ g (y.1, y.2.1, j, y.2.2)} ⊆
      {y : (Fin m → 𝒵) × 𝒵 × R | (y.1, y.2.1, j, y.2.2) ∈ T} := by
    intro y hy
    exact hNT hy
  have hnull : ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ))
      {y : (Fin m → 𝒵) × 𝒵 × R |
        F (y.1, y.2.1, j, y.2.2) ≠ g (y.1, y.2.1, j, y.2.2)} = 0 :=
    measure_mono_null hsub hTjnull
  have haeG : (fun y : (Fin m → 𝒵) × 𝒵 × R => F (y.1, y.2.1, j, y.2.2)) =ᵐ[
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ))]
      (fun y : (Fin m → 𝒵) × 𝒵 × R => g (y.1, y.2.1, j, y.2.2)) :=
    ae_iff.mpr hnull
  have hgS : StronglyMeasurable (fun y : (Fin m → 𝒵) × 𝒵 × R =>
      g (y.1, y.2.1, j, y.2.2)) :=
    hg.comp_measurable he
  refine ⟨⟨_, hgS, haeG⟩, ?_⟩
  change ∫⁻ y : (Fin m → 𝒵) × 𝒵 × R, ‖F (y.1, y.2.1, j, y.2.2)‖ₑ
    ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) < ⊤
  have hgenorm : Measurable
      (fun x : (Fin m → 𝒵) × 𝒵 × Fin m × R => ‖g x‖ₑ) :=
    hg.measurable.eNorm
  have h1 : ∫⁻ y : (Fin m → 𝒵) × 𝒵 × R, ‖g (y.1, y.2.1, j, y.2.2)‖ₑ
      ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) ≤
      (m : ENNReal) * ∫⁻ x : (Fin m → 𝒵) × 𝒵 × Fin m × R, ‖g x‖ₑ
        ∂((Measure.pi fun _ : Fin m => ν).prod
          (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) :=
    slice_lintegral_le 𝒵 R m j _ hgenorm ν ρ
  have hFfin : ∫⁻ x : (Fin m → 𝒵) × 𝒵 × Fin m × R, ‖F x‖ₑ
      ∂((Measure.pi fun _ : Fin m => ν).prod
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) < ⊤ :=
    hF.hasFiniteIntegral
  have hcongr : (fun x : (Fin m → 𝒵) × 𝒵 × Fin m × R => ‖F x‖ₑ) =ᵐ[
      ((Measure.pi fun _ : Fin m => ν).prod
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ)))]
      (fun x : (Fin m → 𝒵) × 𝒵 × Fin m × R => ‖g x‖ₑ) :=
    haeFg.fun_comp (fun z : ℝ => ‖z‖ₑ)
  have hEq : ∫⁻ x : (Fin m → 𝒵) × 𝒵 × Fin m × R, ‖F x‖ₑ
      ∂((Measure.pi fun _ : Fin m => ν).prod
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) =
      ∫⁻ x : (Fin m → 𝒵) × 𝒵 × Fin m × R, ‖g x‖ₑ
        ∂((Measure.pi fun _ : Fin m => ν).prod
          (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) :=
    lintegral_congr_ae hcongr
  have hgfin : ∫⁻ x : (Fin m → 𝒵) × 𝒵 × Fin m × R, ‖g x‖ₑ
      ∂((Measure.pi fun _ : Fin m => ν).prod
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) < ⊤ := by
    rw [← hEq]
    exact hFfin
  have hcongr2 : (fun y : (Fin m → 𝒵) × 𝒵 × R => ‖F (y.1, y.2.1, j, y.2.2)‖ₑ) =ᵐ[
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ))]
      (fun y : (Fin m → 𝒵) × 𝒵 × R => ‖g (y.1, y.2.1, j, y.2.2)‖ₑ) :=
    haeG.fun_comp (fun z : ℝ => ‖z‖ₑ)
  have hEq2 : ∫⁻ y : (Fin m → 𝒵) × 𝒵 × R, ‖F (y.1, y.2.1, j, y.2.2)‖ₑ
      ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) =
      ∫⁻ y : (Fin m → 𝒵) × 𝒵 × R, ‖g (y.1, y.2.1, j, y.2.2)‖ₑ
        ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) :=
    lintegral_congr_ae hcongr2
  rw [hEq2]
  exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top m)) hgfin)

private lemma uniform_split (𝒵 R : Type*) [MeasurableSpace 𝒵]
    [MeasurableSpace R] (m : ℕ) [NeZero m]
    (F : (Fin m → 𝒵) × 𝒵 × Fin m × R → ℝ)
    (ν : Measure 𝒵) [IsProbabilityMeasure ν] (ρ : Measure R)
    [IsProbabilityMeasure ρ]
    (hF : Integrable F ((Measure.pi fun _ : Fin m => ν).prod
      (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ)))) :
    ∫ x, F x ∂((Measure.pi fun _ : Fin m => ν).prod
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) =
      (m⁻¹ : ℝ) * ∑ j, ∫ y : (Fin m → 𝒵) × 𝒵 × R,
        F (y.1, y.2.1, j, y.2.2)
        ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) := by
  have hae2 : ∀ᵐ S ∂(Measure.pi fun _ : Fin m => ν),
      Integrable (fun w : 𝒵 × Fin m × R => F (S, w.1, w.2.1, w.2.2))
        (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ)) :=
    hF.prod_right_ae
  have hlev2 : ∀ᵐ S ∂(Measure.pi fun _ : Fin m => ν),
      ∫ w, F (S, w.1, w.2.1, w.2.2)
        ∂(ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ)) =
      ∫ z', ∫ v, F (S, z', v.1, v.2)
        ∂((uniformOn (Set.univ : Set (Fin m))).prod ρ) ∂ν := by
    filter_upwards [hae2] with S hS
    exact integral_prod _ hS
  have hae3 : ∀ᵐ S ∂(Measure.pi fun _ : Fin m => ν), ∀ᵐ z' ∂ν,
      Integrable (fun v : Fin m × R => F (S, z', v.1, v.2))
        ((uniformOn (Set.univ : Set (Fin m))).prod ρ) := by
    filter_upwards [hae2] with S hS
    exact hS.prod_right_ae
  have hlev3 : ∀ᵐ S ∂(Measure.pi fun _ : Fin m => ν), ∀ᵐ z' ∂ν,
      ∫ v, F (S, z', v.1, v.2) ∂((uniformOn (Set.univ : Set (Fin m))).prod ρ) =
      ∫ i, ∫ r, F (S, z', i, r) ∂ρ ∂(uniformOn (Set.univ : Set (Fin m))) := by
    filter_upwards [hae3] with S hS3
    filter_upwards [hS3] with z' hSz'
    exact integral_prod _ hSz'
  have hlev3' : ∀ᵐ S ∂(Measure.pi fun _ : Fin m => ν),
      ∫ z', ∫ v, F (S, z', v.1, v.2) ∂((uniformOn (Set.univ : Set (Fin m))).prod ρ) ∂ν =
      ∫ z', ∫ i, ∫ r, F (S, z', i, r) ∂ρ ∂(uniformOn (Set.univ : Set (Fin m))) ∂ν := by
    filter_upwards [hlev3] with S hS
    exact integral_congr_ae hS
  have hexpandPair : ∫ x, F x ∂((Measure.pi fun _ : Fin m => ν).prod
      (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) =
      ∫ S, ∫ z', ∫ i, ∫ r, F (S, (z', (i, r))) ∂ρ
        ∂(uniformOn (Set.univ : Set (Fin m))) ∂ν
        ∂(Measure.pi fun _ : Fin m => ν) := by
    rw [integral_prod _ hF]
    simp only [integral_congr_ae hlev2, integral_congr_ae hlev3']
  have hexpand : ∫ x, F x ∂((Measure.pi fun _ : Fin m => ν).prod
      (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) =
      ∫ S, ∫ z', ∫ i, ∫ r, F (S, z', i, r) ∂ρ
        ∂(uniformOn (Set.univ : Set (Fin m))) ∂ν
        ∂(Measure.pi fun _ : Fin m => ν) := hexpandPair
  have haeHint : ∀ᵐ S ∂(Measure.pi fun _ : Fin m => ν), ∀ᵐ z' ∂ν,
      Integrable (fun i => ∫ r, F (S, z', i, r) ∂ρ)
        (uniformOn (Set.univ : Set (Fin m))) := by
    filter_upwards [hae3] with S hS
    filter_upwards [hS] with z' hSz'
    exact hSz'.integral_prod_left
  have hmass : ∀ j : Fin m,
      (uniformOn (Set.univ : Set (Fin m))).real {j} = (m⁻¹ : ℝ) := by
    intro j
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
  have havg : ∀ᵐ S ∂(Measure.pi fun _ : Fin m => ν), ∀ᵐ z' ∂ν,
      ∫ i, ∫ r, F (S, z', i, r) ∂ρ ∂(uniformOn (Set.univ : Set (Fin m))) =
      (m⁻¹ : ℝ) * ∑ j, ∫ r, F (S, z', j, r) ∂ρ := by
    filter_upwards [haeHint] with S hS
    filter_upwards [hS] with z' hSz'
    rw [integral_fintype hSz']
    simp only [hmass, smul_eq_mul]
    exact (Finset.mul_sum _ _ _).symm
  have hstep : ∀ᵐ S ∂(Measure.pi fun _ : Fin m => ν),
      ∫ z', ∫ i, ∫ r, F (S, z', i, r) ∂ρ ∂(uniformOn (Set.univ : Set (Fin m))) ∂ν =
      ∫ z', (m⁻¹ : ℝ) * ∑ j, ∫ r, F (S, z', j, r) ∂ρ ∂ν := by
    filter_upwards [havg] with S hS
    exact integral_congr_ae hS
  have hsplit : ∫ x, F x ∂((Measure.pi fun _ : Fin m => ν).prod
      (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))) =
      ∫ S, ∫ z', (m⁻¹ : ℝ) * ∑ j, ∫ r, F (S, z', j, r) ∂ρ ∂ν
        ∂(Measure.pi fun _ : Fin m => ν) := by
    rw [hexpand]
    exact integral_congr_ae hstep
  have hSj : ∀ j : Fin m, ∀ᵐ S ∂(Measure.pi fun _ : Fin m => ν),
      Integrable (fun w : 𝒵 × R => F (S, w.1, j, w.2)) (ν.prod ρ) :=
    fun j => (slice_integrable 𝒵 R m F ν ρ hF j).prod_right_ae
  have hSa : ∀ᵐ S ∂(Measure.pi fun _ : Fin m => ν), ∀ j : Fin m,
      Integrable (fun w : 𝒵 × R => F (S, w.1, j, w.2)) (ν.prod ρ) :=
    ae_all_iff.mpr hSj
  have hswapAe : ∀ᵐ S ∂(Measure.pi fun _ : Fin m => ν),
      ∫ z', ∑ j, ∫ r, F (S, z', j, r) ∂ρ ∂ν =
      ∑ j, ∫ z', ∫ r, F (S, z', j, r) ∂ρ ∂ν := by
    filter_upwards [hSa] with S hS
    exact integral_finsetSum Finset.univ (fun j _ => (hS j).integral_prod_left)
  have hpart : ∀ j : Fin m, Integrable (fun S : Fin m → 𝒵 =>
      ∫ z', ∫ r, F (S, z', j, r) ∂ρ ∂ν)
      (Measure.pi fun _ : Fin m => ν) := by
    intro j
    have hGj := slice_integrable 𝒵 R m F ν ρ hF j
    have hfibj : ∀ᵐ S ∂(Measure.pi fun _ : Fin m => ν),
        Integrable (fun w : 𝒵 × R => F (S, w.1, j, w.2)) (ν.prod ρ) :=
      hGj.prod_right_ae
    have hinner : ∀ᵐ S ∂(Measure.pi fun _ : Fin m => ν),
        ∫ w : 𝒵 × R, F (S, w.1, j, w.2) ∂(ν.prod ρ) =
        ∫ z', ∫ r, F (S, z', j, r) ∂ρ ∂ν := by
      filter_upwards [hfibj] with S hS
      exact integral_prod _ hS
    exact hGj.integral_prod_left.congr hinner
  have hfin : ∫ S, ∫ z', ∑ j, ∫ r, F (S, z', j, r) ∂ρ ∂ν
      ∂(Measure.pi fun _ : Fin m => ν) =
      ∑ j, ∫ S, ∫ z', ∫ r, F (S, z', j, r) ∂ρ ∂ν
        ∂(Measure.pi fun _ : Fin m => ν) := by
    refine (integral_congr_ae hswapAe).trans ?_
    exact integral_finsetSum Finset.univ (fun j _ => hpart j)
  have hsumEq : ∫ S, ∫ z', (m⁻¹ : ℝ) * ∑ j, ∫ r, F (S, z', j, r) ∂ρ ∂ν
      ∂(Measure.pi fun _ : Fin m => ν) =
      (m⁻¹ : ℝ) * ∑ j, ∫ S, ∫ z', ∫ r, F (S, z', j, r) ∂ρ ∂ν
        ∂(Measure.pi fun _ : Fin m => ν) := by
    have e_inner : ∀ S : Fin m → 𝒵,
        ∫ z', (m⁻¹ : ℝ) * ∑ j, ∫ r, F (S, z', j, r) ∂ρ ∂ν =
        (m⁻¹ : ℝ) * ∫ z', ∑ j, ∫ r, F (S, z', j, r) ∂ρ ∂ν :=
      fun S => integral_const_mul _ _
    simp only [e_inner]
    rw [integral_const_mul, hfin]
  have hsliceEq : ∀ j : Fin m,
      ∫ y : (Fin m → 𝒵) × 𝒵 × R, F (y.1, y.2.1, j, y.2.2)
        ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) =
      ∫ S, ∫ z', ∫ r, F (S, z', j, r) ∂ρ ∂ν
        ∂(Measure.pi fun _ : Fin m => ν) := by
    intro j
    have hGj := slice_integrable 𝒵 R m F ν ρ hF j
    rw [integral_prod _ hGj]
    have hinner : ∀ᵐ S ∂(Measure.pi fun _ : Fin m => ν),
        ∫ w : 𝒵 × R, F (S, w.1, j, w.2) ∂(ν.prod ρ) =
        ∫ z', ∫ r, F (S, z', j, r) ∂ρ ∂ν := by
      filter_upwards [hGj.prod_right_ae] with S hS
      exact integral_prod _ hS
    exact integral_congr_ae hinner
  rw [hsplit, hsumEq]
  simp only [hsliceEq]

private lemma reassoc_middle (𝒵 R : Type*) [MeasurableSpace 𝒵]
    [MeasurableSpace R] (m : ℕ)
    (ν : Measure 𝒵) [IsProbabilityMeasure ν] (ρ : Measure R)
    [IsProbabilityMeasure ρ] :
    MeasurePreserving ⇑(((MeasurableEquiv.refl (Fin m → 𝒵)).prodCongr
      MeasurableEquiv.prodComm).trans
      (MeasurableEquiv.prodAssoc).symm)
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ))
      (((Measure.pi fun _ : Fin m => ν).prod ρ).prod ν) := by
  have hY : MeasurePreserving ⇑((MeasurableEquiv.refl (Fin m → 𝒵)).prodCongr
      MeasurableEquiv.prodComm)
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ))
      ((Measure.pi fun _ : Fin m => ν).prod (ρ.prod ν)) := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    have hmap : ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)).map
        (Prod.map id Prod.swap) =
        (Measure.pi fun _ : Fin m => ν).prod (ρ.prod ν) := by
      rw [← Measure.map_prod_map _ _ measurable_id measurable_swap,
        Measure.map_id, Measure.prod_swap]
    exact hmap
  have hS : MeasurePreserving ⇑(MeasurableEquiv.prodAssoc).symm
      ((Measure.pi fun _ : Fin m => ν).prod (ρ.prod ν))
      (((Measure.pi fun _ : Fin m => ν).prod ρ).prod ν) :=
    MeasurePreserving.symm _ (measurePreserving_prodAssoc
      (Measure.pi fun _ : Fin m => ν) ρ ν)
  exact hS.comp hY

private lemma seeded_map_eq (𝒵 R : Type*) [MeasurableSpace 𝒵]
    [MeasurableSpace R] (m : ℕ) (j : Fin m)
    (ν : Measure 𝒵) [IsProbabilityMeasure ν] (ρ : Measure R)
    [IsProbabilityMeasure ρ] :
    ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)).map
      (fun p : (Fin m → 𝒵) × 𝒵 × R =>
        (Function.update p.1 j p.2.1, p.1 j, p.2.2)) =
      (Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ) := by
  have hφ : Measurable (fun p : (Fin m → 𝒵) × 𝒵 =>
      (Function.update p.1 j p.2, p.1 j)) :=
    measurable_update'.prodMk ((measurable_pi_apply j).comp measurable_fst)
  have hΨ : (fun p : (Fin m → 𝒵) × 𝒵 × R =>
      (Function.update p.1 j p.2.1, p.1 j, p.2.2)) =
      ⇑MeasurableEquiv.prodAssoc ∘ Prod.map
        (fun p : (Fin m → 𝒵) × 𝒵 => (Function.update p.1 j p.2, p.1 j)) id ∘
        ⇑(MeasurableEquiv.prodAssoc).symm := rfl
  have hAorig := measurePreserving_prodAssoc
    (Measure.pi fun _ : Fin m => ν) ν ρ
  have hA : MeasurePreserving ⇑(MeasurableEquiv.prodAssoc).symm
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ))
      ((((Measure.pi fun _ : Fin m => ν).prod ν).prod ρ)) :=
    MeasurePreserving.symm _ hAorig
  have hmap1 : ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)).map
      ⇑(MeasurableEquiv.prodAssoc).symm =
      (((Measure.pi fun _ : Fin m => ν).prod ν).prod ρ) := hA.map_eq
  have hmap2 : ((((Measure.pi fun _ : Fin m => ν).prod ν).prod ρ)).map
      (Prod.map (fun p : (Fin m → 𝒵) × 𝒵 =>
        (Function.update p.1 j p.2, p.1 j)) id) =
      ((((Measure.pi fun _ : Fin m => ν).prod ν).prod ρ)) := by
    rw [← Measure.map_prod_map _ _ hφ measurable_id,
      map_update_eval_prod_pi, Measure.map_id]
  have hmap3 : ((((Measure.pi fun _ : Fin m => ν).prod ν).prod ρ)).map
      ⇑MeasurableEquiv.prodAssoc =
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) :=
    Measure.prodAssoc_prod
  have hΨ'meas : Measurable (Prod.map
      (fun p : (Fin m → 𝒵) × 𝒵 => (Function.update p.1 j p.2, p.1 j))
      (id : R → R)) :=
    Measurable.prodMap hφ measurable_id
  rw [hΨ, ← Measure.map_map hAorig.measurable (hΨ'meas.comp hA.measurable),
    ← Measure.map_map hΨ'meas hA.measurable, hmap1, hmap2, hmap3]

/-- **Expected generalization gap as a replace-one difference.** Let `ν` be a probability law
on examples, `S ~ ν^{⊗m}` an i.i.d. sample of positive size `m`, `z' ~ ν` a fresh example, `i`
a uniform coordinate and `r ~ ρ` a seed, all independent. Then the expected gap between the
true risk `risk` and the empirical risk `empiricalRisk` of the learned hypothesis `A S r`
equals the expected replaced-minus-original loss difference of `IsOnAverageReplaceOneStable`:
`L (A (Function.update S i z') r) (S i) - L (A S r) (S i)`. Both runs use the same seed and
both losses are evaluated at the original `S i`, not at the fresh example.

The two integrability hypotheses are exactly those of `IsOnAverageReplaceOneStable`: they give
finite expectations for almost every sample-and-seed fibre, so the Bochner integral in `risk`
is not being used at a nonintegrable junk value in this equality; a null set of fibres may
still take the Bochner zero value without affecting the outer integral. No joint measurability
or bounded-loss hypothesis is needed. The size `m` is positive (`NeZero m`), and `ν` and `ρ`
are probability laws; the source rate across all sizes and its monotonicity are outside this
fixed-size form.

Source: Shalev-Shwartz and Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, §13.2, Theorem 13.2, Eq. (13.6) (the proof exchanges the fresh example with the
chosen coordinate and writes the empirical risk as the uniform average over sample points). -/
theorem integral_risk_sub_empiricalRisk_eq {𝒵 H R : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace R] {m : ℕ} [NeZero m] (L : H → 𝒵 → ℝ) (A : (Fin m → 𝒵) → R → H)
    (ρ : Measure R) [IsProbabilityMeasure ρ] (ν : Measure 𝒵) [IsProbabilityMeasure ν] :
    let μ := (Measure.pi fun _ : Fin m => ν).prod
      (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))
    let replaced : (Fin m → 𝒵) × 𝒵 × Fin m × R → ℝ := fun (S, z', i, r) =>
      L (A (Function.update S i z') r) (S i)
    let original : (Fin m → 𝒵) × 𝒵 × Fin m × R → ℝ := fun (S, _, i, r) =>
      L (A S r) (S i)
    Integrable replaced μ → Integrable original μ →
      (∫ x, (risk L ν (A x.1 x.2) - empiricalRisk L x.1 (A x.1 x.2))
        ∂((Measure.pi fun _ : Fin m => ν).prod ρ)) =
        ∫ x, (replaced x - original x) ∂μ := by
  dsimp only
  intro hreplaced horiginal
  set E : ((Fin m → 𝒵) × 𝒵 × R) ≃ᵐ (((Fin m → 𝒵) × R) × 𝒵) :=
    (((MeasurableEquiv.refl (Fin m → 𝒵)).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm) with hEdef
  have hE : MeasurePreserving ⇑E
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ))
      (((Measure.pi fun _ : Fin m => ν).prod ρ).prod ν) :=
    reassoc_middle 𝒵 R m ν ρ
  have hEsymm : MeasurePreserving ⇑E.symm
      ((((Measure.pi fun _ : Fin m => ν).prod ρ).prod ν))
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) :=
    MeasurePreserving.symm _ hE
  have hνne : ν ≠ 0 := by
    intro hν0
    have h1 : ν Set.univ = 1 := by simp
    rw [hν0] at h1
    simp at h1
  have hJ0 : Fin m := ⟨0, NeZero.pos m⟩
  have hΨinv : ∀ j : Fin m, Function.Involutive (fun p : (Fin m → 𝒵) × 𝒵 × R =>
      (Function.update p.1 j p.2.1, p.1 j, p.2.2)) := by
    intro j p
    obtain ⟨S, z', r⟩ := p
    simp only [Function.update_idem, Function.update_self, Function.update_eq_self]
  have hΨmeas : ∀ j : Fin m, Measurable (fun p : (Fin m → 𝒵) × 𝒵 × R =>
      (Function.update p.1 j p.2.1, p.1 j, p.2.2)) := by
    intro j
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · exact measurable_update'.comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    · exact (measurable_pi_apply j).comp measurable_fst
    · exact measurable_snd.comp measurable_snd
  let hΨequiv : ∀ j : Fin m,
      ((Fin m → 𝒵) × 𝒵 × R) ≃ᵐ ((Fin m → 𝒵) × 𝒵 × R) :=
    fun j => MeasurableEquiv.ofInvolutive _ (hΨinv j) (hΨmeas j)
  have hcoe : ∀ j : Fin m, ⇑(hΨequiv j) = fun p : (Fin m → 𝒵) × 𝒵 × R =>
      (Function.update p.1 j p.2.1, p.1 j, p.2.2) := by
    intro j
    funext p
    rfl
  have hKint : Integrable (fun y : (Fin m → 𝒵) × 𝒵 × R =>
      L (A y.1 y.2.2) y.2.1)
      ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) := by
    have hGj0 : Integrable (fun y : (Fin m → 𝒵) × 𝒵 × R =>
        L (A (Function.update y.1 hJ0 y.2.1) y.2.2) (y.1 hJ0))
        ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) :=
      slice_integrable 𝒵 R m _ ν ρ hreplaced hJ0
    have hmapΨ : ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)).map ⇑(hΨequiv hJ0) =
        ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) := by
      rw [hcoe hJ0]
      exact seeded_map_eq 𝒵 R m hJ0 ν ρ
    have hiff : Integrable (fun y : (Fin m → 𝒵) × 𝒵 × R => L (A y.1 y.2.2) y.2.1)
        (((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)).map ⇑(hΨequiv hJ0)) ↔
        Integrable ((fun y : (Fin m → 𝒵) × 𝒵 × R => L (A y.1 y.2.2) y.2.1) ∘ ⇑(hΨequiv hJ0))
        ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) :=
      integrable_map_equiv _ _
    rw [hmapΨ] at hiff
    exact hiff.mpr hGj0
  have hK''E : Integrable (fun w : ((Fin m → 𝒵) × R) × 𝒵 =>
      L (A w.1.1 w.1.2) w.2)
      ((((Measure.pi fun _ : Fin m => ν).prod ρ).prod ν)) :=
    (MeasurePreserving.integrable_comp_emb hEsymm E.symm.measurableEmbedding).mpr hKint
  have hriskInt : Integrable (fun x : (Fin m → 𝒵) × R => risk L ν (A x.1 x.2))
      ((Measure.pi fun _ : Fin m => ν).prod ρ) :=
    hK''E.integral_prod_left
  have hriskValAll : ∫ w : ((Fin m → 𝒵) × R) × 𝒵, L (A w.1.1 w.1.2) w.2
      ∂((((Measure.pi fun _ : Fin m => ν).prod ρ).prod ν)) =
      ∫ x : (Fin m → 𝒵) × R, risk L ν (A x.1 x.2)
      ∂((Measure.pi fun _ : Fin m => ν).prod ρ) :=
    integral_prod _ hK''E
  have hEtrans : ∫ w : ((Fin m → 𝒵) × R) × 𝒵, L (A w.1.1 w.1.2) w.2
      ∂((((Measure.pi fun _ : Fin m => ν).prod ρ).prod ν)) =
      ∫ y : (Fin m → 𝒵) × 𝒵 × R, L (A y.1 y.2.2) y.2.1
      ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) :=
    hEsymm.integral_comp E.symm.measurableEmbedding
      (fun y : (Fin m → 𝒵) × 𝒵 × R => L (A y.1 y.2.2) y.2.1)
  have hRj : ∀ j : Fin m, ∫ y : (Fin m → 𝒵) × 𝒵 × R,
      L (A (Function.update y.1 j y.2.1) y.2.2) (y.1 j)
      ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) =
      ∫ x : (Fin m → 𝒵) × R, risk L ν (A x.1 x.2)
      ∂((Measure.pi fun _ : Fin m => ν).prod ρ) := by
    intro j
    have htrans : ∫ y : (Fin m → 𝒵) × 𝒵 × R,
        L (A (Function.update y.1 j y.2.1) y.2.2) (y.1 j)
        ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) =
        ∫ y : (Fin m → 𝒵) × 𝒵 × R, L (A y.1 y.2.2) y.2.1
        ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) := by
      have hemb : MeasurableEmbedding (fun p : (Fin m → 𝒵) × 𝒵 × R =>
          (Function.update p.1 j p.2.1, p.1 j, p.2.2)) := by
        rw [← hcoe j]
        exact (hΨequiv j).measurableEmbedding
      have hpresL : MeasurePreserving (fun p : (Fin m → 𝒵) × 𝒵 × R =>
          (Function.update p.1 j p.2.1, p.1 j, p.2.2))
          ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ))
          ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) :=
        ⟨hΨmeas j, seeded_map_eq 𝒵 R m j ν ρ⟩
      exact hpresL.integral_comp hemb
        (fun y : (Fin m → 𝒵) × 𝒵 × R => L (A y.1 y.2.2) y.2.1)
    rw [htrans, ← hEtrans, hriskValAll]
  have hjoint : ∀ j : Fin m, Integrable (fun x : (Fin m → 𝒵) × R =>
      L (A x.1 x.2) (x.1 j))
      ((Measure.pi fun _ : Fin m => ν).prod ρ) := by
    intro j
    have hGj : Integrable (fun y : (Fin m → 𝒵) × 𝒵 × R =>
        L (A y.1 y.2.2) (y.1 j))
        ((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) :=
      slice_integrable 𝒵 R m _ ν ρ horiginal j
    have hGE : Integrable (((fun y : (Fin m → 𝒵) × 𝒵 × R =>
        L (A y.1 y.2.2) (y.1 j)) ∘ ⇑E.symm))
        ((((Measure.pi fun _ : Fin m => ν).prod ρ).prod ν)) :=
      (MeasurePreserving.integrable_comp_emb hEsymm E.symm.measurableEmbedding).mpr hGj
    have hiff := Integrable.comp_fst_iff (μ := (Measure.pi fun _ : Fin m => ν).prod ρ)
      (ν := ν) (f := fun x : (Fin m → 𝒵) × R => L (A x.1 x.2) (x.1 j)) hνne
    exact hiff.mp hGE
  have hOj : ∀ j : Fin m, ∫ y : (Fin m → 𝒵) × 𝒵 × R,
      L (A y.1 y.2.2) (y.1 j)
      ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) =
      ∫ x : (Fin m → 𝒵) × R, L (A x.1 x.2) (x.1 j)
      ∂((Measure.pi fun _ : Fin m => ν).prod ρ) := by
    intro j
    have htrans : ∫ y : (Fin m → 𝒵) × 𝒵 × R, L (A y.1 y.2.2) (y.1 j)
        ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) =
        ∫ w : ((Fin m → 𝒵) × R) × 𝒵, L (A w.1.1 w.1.2) (w.1.1 j)
        ∂((((Measure.pi fun _ : Fin m => ν).prod ρ).prod ν)) :=
      (hEsymm.integral_comp E.symm.measurableEmbedding
        (fun y : (Fin m → 𝒵) × 𝒵 × R => L (A y.1 y.2.2) (y.1 j))).symm
    rw [htrans]
    have hfst' : ∫ w : ((Fin m → 𝒵) × R) × 𝒵, L (A w.1.1 w.1.2) (w.1.1 j)
        ∂((((Measure.pi fun _ : Fin m => ν).prod ρ).prod ν)) =
        ν.real Set.univ • ∫ x : (Fin m → 𝒵) × R, L (A x.1 x.2) (x.1 j)
        ∂((Measure.pi fun _ : Fin m => ν).prod ρ) :=
      integral_fun_fst (fun x : (Fin m → 𝒵) × R => L (A x.1 x.2) (x.1 j))
    rw [hfst']
    have h1 : ν.real Set.univ = 1 := by simp [measureReal_def]
    rw [h1, one_smul]
  have hempEq : ∀ x : (Fin m → 𝒵) × R, empiricalRisk L x.1 (A x.1 x.2) =
      (1 / (m : ℝ)) * ∑ j, L (A x.1 x.2) (x.1 j) := fun x => rfl
  have hempInt : Integrable (fun x : (Fin m → 𝒵) × R => empiricalRisk L x.1 (A x.1 x.2))
      ((Measure.pi fun _ : Fin m => ν).prod ρ) := by
    simp only [hempEq]
    exact (integrable_finsetSum Finset.univ (fun j _ => hjoint j)).const_mul _
  have hRsplit := uniform_split 𝒵 R m _ ν ρ hreplaced
  have hOsplit := uniform_split 𝒵 R m _ ν ρ horiginal
  have hRval : (m⁻¹ : ℝ) * ∑ j, ∫ y : (Fin m → 𝒵) × 𝒵 × R,
      L (A (Function.update y.1 j y.2.1) y.2.2) (y.1 j)
      ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) =
      ∫ x : (Fin m → 𝒵) × R, risk L ν (A x.1 x.2)
      ∂((Measure.pi fun _ : Fin m => ν).prod ρ) := by
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [hRj]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hmR, one_mul]
  have hOval : (m⁻¹ : ℝ) * ∑ j, ∫ x : (Fin m → 𝒵) × R, L (A x.1 x.2) (x.1 j)
      ∂((Measure.pi fun _ : Fin m => ν).prod ρ) =
      ∫ x : (Fin m → 𝒵) × R, empiricalRisk L x.1 (A x.1 x.2)
      ∂((Measure.pi fun _ : Fin m => ν).prod ρ) := by
    simp only [hempEq, integral_const_mul,
      integral_finsetSum Finset.univ (fun j _ => hjoint j), one_div]
  simp only [integral_sub hriskInt hempInt, integral_sub hreplaced horiginal,
    hRsplit, hOsplit]
  change (∫ x : (Fin m → 𝒵) × R, risk L ν (A x.1 x.2)
      ∂((Measure.pi fun _ : Fin m => ν).prod ρ) -
      ∫ x : (Fin m → 𝒵) × R, empiricalRisk L x.1 (A x.1 x.2)
      ∂((Measure.pi fun _ : Fin m => ν).prod ρ)) =
    ((m⁻¹ : ℝ) * ∑ j, ∫ y : (Fin m → 𝒵) × 𝒵 × R,
      L (A (Function.update y.1 j y.2.1) y.2.2) (y.1 j)
      ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)) -
    (m⁻¹ : ℝ) * ∑ j, ∫ y : (Fin m → 𝒵) × 𝒵 × R,
      L (A y.1 y.2.2) (y.1 j)
      ∂((Measure.pi fun _ : Fin m => ν).prod (ν.prod ρ)))
  simp only [hRval, hOj, hOval]

/-- **On-average replace-one stability bounds the expected gap.** Under the same two
integrability hypotheses as `integral_risk_sub_empiricalRisk_eq`, if the seeded learner is
`IsOnAverageReplaceOneStable` at rate `ε`, then the expected true-risk-minus-empirical-risk
gap is at most `ε`. Deterministic learners are the one-point seed case.

Source: Shalev-Shwartz and Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, §13.2, Definition 13.3 applied to Theorem 13.2, Eq. (13.6). -/
theorem IsOnAverageReplaceOneStable.integral_risk_sub_empiricalRisk_le {𝒵 H R : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace R] {m : ℕ} [NeZero m] {L : H → 𝒵 → ℝ}
    {A : (Fin m → 𝒵) → R → H} {ρ : Measure R} [IsProbabilityMeasure ρ] {ε : ℝ}
    (hstab : IsOnAverageReplaceOneStable L A ρ ε) (ν : Measure 𝒵) [IsProbabilityMeasure ν] :
    let μ := (Measure.pi fun _ : Fin m => ν).prod
      (ν.prod ((uniformOn (Set.univ : Set (Fin m))).prod ρ))
    let replaced : (Fin m → 𝒵) × 𝒵 × Fin m × R → ℝ := fun (S, z', i, r) =>
      L (A (Function.update S i z') r) (S i)
    let original : (Fin m → 𝒵) × 𝒵 × Fin m × R → ℝ := fun (S, _, i, r) =>
      L (A S r) (S i)
    Integrable replaced μ → Integrable original μ →
      (∫ x, (risk L ν (A x.1 x.2) - empiricalRisk L x.1 (A x.1 x.2))
        ∂((Measure.pi fun _ : Fin m => ν).prod ρ)) ≤ ε := by
  dsimp only
  intro hreplaced horiginal
  rw [integral_risk_sub_empiricalRisk_eq L A ρ ν hreplaced horiginal]
  exact hstab ν hreplaced horiginal

end CSLibExt.MachineLearning.GeneralizationBounds
