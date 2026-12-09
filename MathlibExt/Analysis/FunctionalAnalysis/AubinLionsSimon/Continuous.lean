/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.UniformSpace.HeineCantor
public import MathlibExt.Analysis.FunctionalAnalysis.AubinLionsSimon.CellAverages
public import MathlibExt.Analysis.FunctionalAnalysis.AubinLionsSimon.TimeDerivative

/-!
# Compactness of continuous time trajectories
-/

public section

namespace AubinLionsSimon

section

open Set MeasureTheory
open scoped ENNReal ContDiff

variable {X : Type*} [NormedAddCommGroup X]

/-- The Hölder exponent is positive for every `q > 1`, including infinity. -/
theorem timeExponent_pos {q : ℝ≥0∞} (hq : 1 < q) : 0 < 1 - 1 / q.toReal := by
  by_cases h : q = ⊤
  · simp [h]
  have hR : 1 < q.toReal := by
    simpa using (ENNReal.toReal_strict_mono h hq)
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hR)

/-- Hölder estimates the norm integral on a smaller time interval. -/
theorem integral_norm_timeCell_le {T s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (v : Lp X q (volume.restrict (Ioo 0 T))) :
    (∫ r in Ioo s t, ‖v r‖) ≤ (t - s) ^ (1 - 1 / q.toReal) * ‖v‖ := by
  let ν : Measure ℝ := volume.restrict (Ioo s t)
  let : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  have hν : ν ≤ volume.restrict (Ioo 0 T) := Measure.restrict_mono
    (Ioo_subset_Ioo hs ht) le_rfl
  have hi : Integrable v ν := ((Lp.memLp v).mono_measure hν).integrable Fact.out
  have hL : ‖restrictToL1 hν v‖ = ∫ r, ‖v r‖ ∂ν := by
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_restrictToL1 hν v), eLpNorm_one_eq_lintegral_eNorm,
      integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable]
    exact hi.aestronglyMeasurable
  have hreal : (ν univ).toReal = t - s := by
    simp [ν, Real.volume_Ioo, sub_nonneg.mpr hst]
  calc
    _ = ‖restrictToL1 hν v‖ := hL.symm
    _ ≤ (ν Set.univ ^ (1 - 1 / q.toReal)).toReal * ‖v‖ := norm_restrictToL1_le hν v
    _ = _ := by rw [← ENNReal.toReal_rpow, hreal]

variable [NormedSpace ℝ X] [CompleteSpace X]

/-- A weak derivative in `Lᵠ` gives a continuous representative with the
standard time modulus on the closed time interval. -/
theorem exists_continuous_of_weak_time_derivative_Lp {T : ℝ} (hT : 0 < T)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : ℝ → X}
    (hf : Integrable f (volume.restrict (Ioo 0 T)))
    (v : Lp X q (volume.restrict (Ioo 0 T)))
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Function.support φ ⊆ Ioo 0 T →
      (∫ t, deriv φ t • f t ∂volume.restrict (Ioo 0 T)) =
        -(∫ t, φ t • v t ∂volume.restrict (Ioo 0 T))) :
    ∃ g : C(ℝ, X), (∀ᵐ t ∂volume.restrict (Ioo 0 T), f t = g t) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ‖g t - g s‖ ≤ (t - s) ^ (1 - 1 / q.toReal) * ‖v‖ := by
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨g, hg, h⟩ := exists_continuous_of_weak_time_derivative hT hf
    ((Lp.memLp v).integrable Fact.out) hw
  exact ⟨g, hg, fun s t hs hst ht =>
    (h s t hs hst ht).trans (integral_norm_timeCell_le hs hst ht v)⟩

end

section

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- A continuous injective map admits a continuous inverse on the image of a compact set. -/
theorem exists_continuous_inverse_image {K : Set X} (hK : IsCompact K)
    {i : X → Y} (hi : Continuous i) (hinj : Function.Injective i) :
    ∃ r : (i '' K : Set Y) → K, Continuous r ∧ ∀ y, i (r y) = y := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let j : K → Y := fun x => i x
  have hj : Continuous j := hi.comp continuous_subtype_val
  have hj_inj : Function.Injective j := fun _ _ h => Subtype.ext (hinj h)
  have he : Topology.IsEmbedding j := (hj.isClosedEmbedding hj_inj).isEmbedding
  have hpre (y : (i '' K : Set Y)) : ∃ x : K, i x = y := by
    obtain ⟨x, hx, hxy⟩ := y.property
    exact ⟨⟨x, hx⟩, hxy⟩
  choose r hr using hpre
  refine ⟨r, he.continuous_iff.mpr ?_, hr⟩
  have heq : j ∘ r = Subtype.val := funext hr
  rw [heq]
  exact continuous_subtype_val

/-- Lifting a continuous trajectory that already takes values in the image of a compact set. -/
theorem exists_continuous_lift_of_range_subset_image {A : Type*} [TopologicalSpace A]
    {K : Set X} (hK : IsCompact K) {i : X → Y} (hi : Continuous i)
    (hinj : Function.Injective i) (f : C(A, Y)) (hf : ∀ t, f t ∈ i '' K) :
    ∃ g : C(A, X), (∀ t, g t ∈ K) ∧ ∀ t, i (g t) = f t := by
  obtain ⟨r, hr, hri⟩ := exists_continuous_inverse_image hK hi hinj
  let f' : A → (i '' K : Set Y) := fun t => ⟨f t, hf t⟩
  have hf' : Continuous f' := f.continuous.subtype_mk _
  exact ⟨⟨fun t => r (f' t), continuous_subtype_val.comp (hr.comp hf')⟩,
    fun t => (r (f' t)).property, fun t => hri (f' t)⟩

end

section

open Set MeasureTheory

/-- A closed range constraint holding almost everywhere extends to the entire
closed time interval for a continuous function. -/
theorem mapsTo_Icc_of_ae_restrict_Ioo {X : Type*} [TopologicalSpace X]
    {T : ℝ} (hT : 0 < T) {K : Set X} (hK : IsClosed K)
    {f : ℝ → X} (hf : Continuous f)
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), f t ∈ K) : MapsTo f (Icc 0 T) K := by
  have hpre : IsClosed (f ⁻¹' K) := hK.preimage hf
  have hm : Ioo 0 T ⊆ f ⁻¹' K := by
    intro t ht
    by_contra hnt
    let U : Set ℝ := (f ⁻¹' K)ᶜ ∩ Ioo 0 T
    have hU : IsOpen U := hpre.isOpen_compl.inter isOpen_Ioo
    have hne : U.Nonempty := ⟨t, hnt, ht⟩
    have hnull : volume U = 0 := by
      have hzero := ae_iff.mp h
      change (volume.restrict (Ioo 0 T)) ((f ⁻¹' K)ᶜ) = 0 at hzero
      rw [Measure.restrict_apply (hpre.isOpen_compl.measurableSet)] at hzero
      exact hzero
    exact (hU.measure_pos volume hne).ne' hnull
  intro t ht
  have hcl : closure (Ioo 0 T) ⊆ f ⁻¹' K := closure_minimal hm hpre
  exact hcl (by rwa [closure_Ioo hT.ne])

/-- Lift a continuous representative in a weaker space through an injective embedding
whenever the original function is almost everywhere valued in a compact set. -/
theorem exists_lift_of_ae_compact_range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {T : ℝ} (hT : 0 < T) {K : Set X} (hK : IsCompact K)
    {i : X → Y} (hi : Continuous i) (hinj : Function.Injective i)
    (f : ℝ → X) (g : C(ℝ, Y))
    (hf : ∀ᵐ t ∂volume.restrict (Ioo 0 T), f t ∈ K)
    (hg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), i (f t) = g t) :
    ∃ G : C(Icc (0 : ℝ) T, X), (∀ t, G t ∈ K) ∧ ∀ t, i (G t) = g t := by
  have h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), g t ∈ i '' K := by
    filter_upwards [hf, hg] with t hft hgt
    exact ⟨f t, hft, hgt⟩
  have hMaps := mapsTo_Icc_of_ae_restrict_Ioo hT (hK.image hi).isClosed g.continuous h
  let g' : C(Icc (0 : ℝ) T, Y) := ⟨fun t => g t, g.continuous.comp continuous_subtype_val⟩
  exact exists_continuous_lift_of_range_subset_image hK hi hinj g' (fun t => hMaps t.property)

end

section

open Set

/-- On a compact domain, an equicontinuous family of continuous maps valued
in one compact set has compact closure in the continuous-map space. -/
theorem isCompact_closure_continuousMap_of_equicontinuous {A X : Type*}
    [TopologicalSpace A] [CompactSpace A] [MetricSpace X] {K : Set X} (hK : IsCompact K)
    {S : Set C(A, X)} (hS : ∀ f ∈ S, ∀ t, f t ∈ K)
    (heq : Equicontinuous (fun f : S => (f.1 : A → X))) : IsCompact (closure S) := by
  let e : C(A, X) ≃ₜ BoundedContinuousFunction A X :=
    (ContinuousMap.isometryEquivBoundedOfCompact A X).toHomeomorph
  let S' := e '' S
  have hS' : ∀ (f : BoundedContinuousFunction A X) (t : A), f ∈ S' → f t ∈ K := by
    intro f t hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact hS g hg t
  have heq' : Equicontinuous (fun f : S' => (f.1 : A → X)) := by
    let k : S' → S := fun f => ⟨e.symm f, by
      obtain ⟨g, hg, hgf⟩ := f.property
      rwa [← hgf, e.symm_apply_apply]⟩
    have hk : (fun f : S' => (f.1 : A → X)) =
        (fun f : S => (f.1 : A → X)) ∘ k := by
      funext f t
      have h := congrArg (fun g : BoundedContinuousFunction A X => g t) (e.apply_symm_apply f.1)
      exact h.symm
    rw [hk]
    exact heq.comp k
  have hc := BoundedContinuousFunction.arzela_ascoli K hK S' hS' heq'
  have h := hc.image e.symm.continuous
  change IsCompact (e.symm '' closure (e '' S)) at h
  simpa only [← e.image_closure, image_image, e.symm_apply_apply, image_id'] using h

end

section

open Set Filter

/-- A uniform Hölder bound with strictly positive exponent implies uniform equicontinuity. -/
theorem uniformEquicontinuous_of_rpow_bound {A Y I : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace Y] {f : I → A → Y} {a M : ℝ} (ha : 0 < a)
    (hf : ∀ i s t, dist (f i s) (f i t) ≤ dist s t ^ a * M) :
    UniformEquicontinuous f := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  have hc : ContinuousAt (fun x : ℝ => x ^ a * M) 0 :=
    (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).mul continuousAt_const
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ, hδ, fun s t hst i => (hf i s t).trans_lt ?_⟩
  have hz := h (show dist (dist s t) 0 < δ by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg]
    using hst)
  rw [Real.dist_eq, Real.zero_rpow ha.ne', zero_mul, sub_zero,
    abs_of_nonneg (le_trans dist_nonneg (hf i s t))] at hz
  exact hz

/-- Uniform equicontinuity in a weaker metric transfers through a compact spatial constraint. -/
theorem uniformEquicontinuous_of_compact_range {A X Y I : Type*}
    [PseudoMetricSpace A] [MetricSpace X] [MetricSpace Y] {K : Set X} (hK : IsCompact K)
    {i : X → Y} (hi : Continuous i) (hi' : Function.Injective i) {f : I → A → X}
    (hf : ∀ u t, f u t ∈ K) (hEq : UniformEquicontinuous (fun u t => i (f u t))) :
    UniformEquicontinuous f := by
  obtain ⟨r, hr, hri⟩ := exists_continuous_inverse_image hK hi hi'
  let : CompactSpace (i '' K : Set Y) := isCompact_iff_compactSpace.mp (hK.image hi)
  have huc := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hr)
  rw [Metric.uniformEquicontinuous_iff] at hEq ⊢
  intro ε hε
  obtain ⟨η, hη, hη'⟩ := huc ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hEq η hη
  refine ⟨δ, hδ, fun s t hst u => ?_⟩
  let v (x : A) : (i '' K : Set Y) := ⟨i (f u x), ⟨f u x, hf u x, rfl⟩⟩
  have hrew (x : A) : (r (v x) : X) = f u x := hi' (hri (v x))
  have h := hη' (a := v s) (b := v t) (hδ' s t hst u)
  change dist (r (v s) : X) (r (v t) : X) < ε at h
  rwa [hrew, hrew] at h

/-- Compactness of the time trajectories from a common spatial compact set and
a Hölder modulus in a weaker metric. -/
theorem isCompact_closure_time_family {A X Y : Type*} [MetricSpace A] [CompactSpace A]
    [MetricSpace X] [MetricSpace Y] {K : Set X} (hK : IsCompact K)
    {i : X → Y} (hi : Continuous i) (hi' : Function.Injective i)
    {S : Set C(A, X)} (hS : ∀ f ∈ S, ∀ t, f t ∈ K) {a M : ℝ} (ha : 0 < a)
    (hmod : ∀ f ∈ S, ∀ s t, dist (i (f s)) (i (f t)) ≤ dist s t ^ a * M) :
    IsCompact (closure S) := by
  apply isCompact_closure_continuousMap_of_equicontinuous hK hS
  apply UniformEquicontinuous.equicontinuous
  apply uniformEquicontinuous_of_compact_range hK hi hi'
    (f := fun (f : S) t => f.val t) (fun f t => hS f f.property t)
  exact uniformEquicontinuous_of_rpow_bound ha (fun f => hmod f f.property)

end

section

open Set MeasureTheory Filter
open scoped ENNReal ContDiff

/-- The pointwise norm is almost everywhere bounded by the essential supremum norm. -/
theorem ae_norm_le_norm_Lp_top {A E : Type*} [MeasurableSpace A] {μ : Measure A}
    [NormedAddCommGroup E] (u : Lp E ∞ μ) : ∀ᵐ t ∂μ, ‖u t‖ ≤ ‖u‖ := by
  filter_upwards [eNorm_ae_le_eLpNormEssSup (⇑u) μ] with t ht
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u)] at ht
  simpa [Lp.norm_def] using ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne ht

variable {X₀ X X₁ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]

/-- For a bounded family in L∞ whose distributional derivatives are bounded
in Lᵠ with q > 1, the continuous representatives have compact closure. -/
theorem compactness_continuous_representatives
    (i₀ : X₀ →L[ℝ] X) (i₁ : X →L[ℝ] X₁)
    (h₀ : IsCompactOperator (i₀ : X₀ → X)) (h₁ : Function.Injective i₁)
    {T : ℝ} (hT : 0 < T) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q)
    {F : Set (Lp X₀ ∞ (volume.restrict (Ioo 0 T)))}
    {D : Lp X₀ ∞ (volume.restrict (Ioo 0 T)) → Lp X₁ q (volume.restrict (Ioo 0 T))}
    (hF : Bornology.IsBounded F) (hDb : Bornology.IsBounded (D '' F))
    (hD : ∀ u ∈ F, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Function.support φ ⊆ Ioo 0 T →
      (∫ t, deriv φ t • i₁ (i₀ (u t)) ∂volume.restrict (Ioo 0 T)) =
        -(∫ t, φ t • D u t ∂volume.restrict (Ioo 0 T))) :
    ∃ G : Lp X₀ ∞ (volume.restrict (Ioo 0 T)) → C(Icc (0 : ℝ) T, X),
      (∀ u ∈ F, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ h : t ∈ Icc 0 T,
        G u ⟨t, h⟩ = i₀ (u t)) ∧ IsCompact (closure (G '' F)) := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  let : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hF
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hDb
  let K : Set X := closure (i₀ '' Metric.closedBall 0 R)
  have hK : IsCompact K := h₀.isCompact_closure_image_of_bounded
    (f := i₀.toLinearMap) Metric.isBounded_closedBall
  let a := 1 - 1 / q.toReal
  have ha : 0 < a := timeExponent_pos hq
  have aux (u : F) : ∃ G : C(Icc (0 : ℝ) T, X),
      (∀ᵐ t ∂μ, ∀ h : t ∈ Icc 0 T, G ⟨t, h⟩ = i₀ (u.val t)) ∧
      (∀ t, G t ∈ K) ∧
      ∀ s t, dist (i₁ (G s)) (i₁ (G t)) ≤ dist s t ^ a * M := by
    have huv : Integrable (fun t => i₁ (i₀ (u.val t))) μ :=
      (i₁.comp i₀).integrable_comp ((Lp.memLp u.val).integrable (le_top : (1 : ℝ≥0∞) ≤ ⊤))
    obtain ⟨g, hg, hmod⟩ := exists_continuous_of_weak_time_derivative_Lp hT huv (D u.val)
      (hD u.val u.property)
    have huK : ∀ᵐ t ∂μ, i₀ (u.val t) ∈ K := by
      filter_upwards [ae_norm_le_norm_Lp_top u.val] with t ht
      exact subset_closure ⟨u.val t, by
        simpa [Metric.mem_closedBall] using ht.trans (hR u.val u.property), rfl⟩
    obtain ⟨G, hGK, hG⟩ := exists_lift_of_ae_compact_range hT hK i₁.continuous h₁
      (fun t => i₀ (u.val t)) g huK hg
    refine ⟨G, ?_, hGK, ?_⟩
    · filter_upwards [hg] with t ht
      intro h
      exact h₁ ((hG ⟨t, h⟩).trans ht.symm)
    · have htMod (s t : Icc (0 : ℝ) T) (hst : s.val ≤ t.val) :
          dist (i₁ (G t)) (i₁ (G s)) ≤ dist t s ^ a * M := by
        rw [hG s, hG t, dist_eq_norm]
        have hd : dist t s = t.val - s.val := by
          change dist t.val s.val = _
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
        rw [hd]
        exact (hmod s t s.property.1 hst t.property.2).trans
          (mul_le_mul_of_nonneg_left (hM _ ⟨u.val, u.property, rfl⟩)
            (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
      intro s t
      rcases le_total s.val t.val with h | h
      · rw [dist_comm (i₁ (G s)), dist_comm s]
        exact htMod s t h
      · exact htMod t s h
  choose G hG hGK hmod using aux
  let toCont (u : Lp X₀ ∞ μ) : C(Icc (0 : ℝ) T, X) := if h : u ∈ F then G ⟨u, h⟩ else 0
  have hto (u : Lp X₀ ∞ μ) (hu : u ∈ F) : toCont u = G ⟨u, hu⟩ := by simp [toCont, hu]
  refine ⟨toCont, ?_, ?_⟩
  · intro u hu
    rw [hto u hu]
    exact hG ⟨u, hu⟩
  · refine isCompact_closure_time_family hK i₁.continuous h₁ ?_ (M := M) ha ?_
    · rintro f ⟨u, hu, rfl⟩
      rw [hto u hu]
      exact hGK ⟨u, hu⟩
    · rintro f ⟨u, hu, rfl⟩
      rw [hto u hu]
      exact hmod ⟨u, hu⟩

end

end AubinLionsSimon
