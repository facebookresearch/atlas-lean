/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.VarifoldCurveDistance
public import MathlibExt.Analysis.Calculus.CurveLength
public import Mathlib.Topology.Connected.HausdorffMeasure
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
# Parametrized and intrinsic length on an embedded arc

Variation bounds the Hausdorff length from above, by factoring the curve through a 1-Lipschitz
map on its length coordinates. For an injective continuous arc each partition gives the reverse
bound: the successive connected images meet only in endpoints. Equality on every subinterval
identifies the measure, not just its total mass.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric Filter
open scoped ENNReal MeasureTheory Topology
open MathlibExt.Probability.KernelMeanEmbedding

namespace OrientedVarifold

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]

private theorem hausdorff_le_variation {c : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hv : BoundedVariationOn c (Icc a b)) : μH[1] (c '' Icc a b) ≤ eVariationOn c (Icc a b) := by
  let S := Icc a b
  let L := variationOnFromTo c S a
  have ha : a ∈ S := left_mem_Icc.mpr hab
  have hL : MonotoneOn L S := variationOnFromTo.monotoneOn hv.locallyBoundedVariationOn ha
  have hd (x) (hx : x ∈ S) (y) (hy : y ∈ S) : dist (c x) (c y) ≤ dist (L x) (L y) := by
    wlog hxy : x ≤ y generalizing x y
    · simpa only [dist_comm (c x), dist_comm (L x)] using this y hy x hx (le_of_not_ge hxy)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hL hx hy hxy)), neg_sub]
    change _ ≤ variationOnFromTo c S a y - variationOnFromTo c S a x
    rw [variationOnFromTo.sub_right hv.locallyBoundedVariationOn ha hy hx,
      variationOnFromTo.eq_of_le c S hxy]
    exact (hv.mono inter_subset_left).dist_le ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩
  let g := c ∘ Function.invFunOn L S
  have hg (x) (hx : x ∈ S) : g (L x) = c x := by
    apply dist_le_zero.mp
    have h := hd _ (Function.invFunOn_apply_mem (f := L) hx) x hx
    rw [Function.invFunOn_apply_eq (f := L) hx, dist_self] at h
    exact h
  have hLip : LipschitzOnWith 1 g (L '' S) := by
    apply LipschitzOnWith.mk_one
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [hg _ hx, hg _ hy] using hd x hx y hy
  have hsub : L '' S ⊆ Icc 0 (eVariationOn c S).toReal := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨variationOnFromTo.nonneg_of_le c S ht.1,
      (le_abs_self _).trans (variationOnFromTo.abs_le_eVariationOn hv)⟩
  calc
    μH[1] (c '' S) ≤ μH[1] (g '' (L '' S)) := by
      apply measure_mono
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨L x, mem_image_of_mem _ hx, hg _ hx⟩
    _ ≤ μH[1] (L '' S) := by simpa using hLip.hausdorffMeasure_image_le (d := 1) zero_le_one
    _ ≤ μH[1] (Icc 0 (eVariationOn c S).toReal) := measure_mono hsub
    _ = eVariationOn c S := by rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero,
                                    ENNReal.ofReal_toReal hv]

private theorem variation_le_hausdorff {c : ℝ → V} {a b : ℝ} (hc : ContinuousOn c (Icc a b))
    (hinj : InjOn c (Icc a b)) : eVariationOn c (Icc a b) ≤ μH[1] (c '' Icc a b) := by
  let := Measure.nullSingletonClass_hausdorff V (zero_lt_one : (0 : ℝ) < 1)
  rw [eVariationOn]
  apply iSup_le
  rintro ⟨n, u, hu, hmem⟩
  have sub (i j : ℕ) : Icc (u i) (u j) ⊆ Icc a b := Icc_subset_Icc (hmem i).1 (hmem j).2
  let A (i j : ℕ) := c '' Icc (u i) (u j)
  have hpart (k : ℕ) : ∑ i ∈ Finset.range k, edist (c (u (i + 1))) (c (u i)) ≤ μH[1] (A 0 k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hu (Nat.le_succ k)
      have hc' := hc.mono (sub k (k + 1))
      have hlen := (isPreconnected_Icc.image _ hc').edist_le_hausdorffMeasure
        (mem_image_of_mem c (right_mem_Icc.mpr hk)) (mem_image_of_mem c (left_mem_Icc.mpr hk))
      have hmeet : A 0 k ∩ A k (k + 1) ⊆ {c (u k)} := by
        rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, h⟩⟩
        have he := hinj (sub k _ hy) (sub 0 k hx) h
        exact congrArg c (le_antisymm hx.2 (he ▸ hy.1))
      have hzero : μH[1] (A 0 k ∩ A k (k + 1)) = 0 :=
        measure_mono_null hmeet (measure_singleton _)
      have hm : MeasurableSet (A k (k + 1)) :=
        (isCompact_Icc.image_of_continuousOn hc').measurableSet
      rw [Finset.sum_range_succ]
      calc
        _ ≤ μH[1] (A 0 k) + μH[1] (A k (k + 1)) := add_le_add ih hlen
        _ = μH[1] (A 0 k ∪ A k (k + 1)) := (measure_union₀ hm.nullMeasurableSet hzero).symm
        _ ≤ μH[1] (A 0 (k + 1)) := measure_mono (union_subset
          (image_mono (Icc_subset_Icc_right hk))
          (image_mono (Icc_subset_Icc_left (hu (Nat.zero_le k)))))
  exact (hpart n).trans (measure_mono (image_mono (sub 0 n)))

variable [NormedSpace ℝ V] [CompleteSpace V]

/-- For an injective `C¹` arc in a real Banach space with its Borel σ-algebra, the Hausdorff
length of its image on an ordered compact interval equals the integral of the speed. No
nonvanishing-derivative assumption is needed for this identity.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (3);
the change from intrinsic length to speed is derived here using the variation formula. -/
theorem hausdorffLength_image_Icc {c : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hc : ContDiffOn ℝ 1 c (Icc a b)) (hinj : InjOn c (Icc a b)) :
    μH[1] (c '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖deriv c t‖) := by
  rw [← MetaMathlibExt.curve_length_eq_integral_norm_deriv hab hc]
  have hv : BoundedVariationOn c (Icc a b) := by
    rw [BoundedVariationOn, MetaMathlibExt.curve_length_eq_integral_norm_deriv hab hc]
    exact ENNReal.ofReal_ne_top
  exact le_antisymm (hausdorff_le_variation hab hv) (variation_le_hausdorff hc.continuousOn hinj)

/-- The speed-weighted measure on the parameter interval uses its restricted Lebesgue measure
and density `‖c'(t)‖`. For nonintegrable speed it need not be finite. -/
private def speedMeasure (c : ℝ → V) (a b : ℝ) : Measure (Icc a b) :=
  (volume.comap ((↑) : Icc a b → ℝ)).withDensity fun t => ‖deriv c t‖ₑ

omit [MeasurableSpace V] [BorelSpace V] [CompleteSpace V] in
private theorem continuousOn_velocity {c : ℝ → V} {a b : ℝ} (hab : a < b)
    (hc : ContDiffOn ℝ 1 c (Icc a b)) (hr : ∀ t ∈ Icc a b, deriv c t ≠ 0) :
    ContinuousOn (deriv c) (Icc a b) :=
  (hc.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)).congr fun t ht =>
    ((differentiableAt_of_deriv_ne_zero (hr t ht)).derivWithin (uniqueDiffOn_Icc hab t ht)).symm

/-- For a regular injective `C¹` arc on `[a,b]`, `a < b`, in a real Banach space with its Borel
σ-algebra and a nonzero velocity throughout the interval,
pushing forward speed times Lebesgue measure gives precisely one-dimensional Hausdorff measure
restricted to the image. This is a measure identity, including on subsets of the image.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (3);
the one-dimensional area formula is derived here from length equality on all subintervals. -/
theorem map_speed_eq_hausdorff {c : ℝ → V} {a b : ℝ} (hab : a < b)
    (hc : ContDiffOn ℝ 1 c (Icc a b)) (hinj : InjOn c (Icc a b))
    (hr : ∀ t ∈ Icc a b, deriv c t ≠ 0) :
    ((volume.comap ((↑) : Icc a b → ℝ)).withDensity fun t => ‖deriv c t‖ₑ).map
        (fun t : Icc a b => c t) =
      μH[1].restrict (c '' Icc a b) := by
  let f (t : Icc a b) := c t
  have hf : MeasurableEmbedding f :=
    ((continuousOn_iff_continuous_domRestrict.mp hc.continuousOn).isClosedEmbedding
      (fun s t h => Subtype.ext (hinj s.2 t.2 h))).measurableEmbedding
  have hpiece (u v : Icc a b) (huv : u ≤ v) :
      speedMeasure c a b (Icc u v) = ENNReal.ofReal (∫ t in (u : ℝ)..v, ‖deriv c t‖) := by
    have hs : Subtype.val '' Icc u v = Icc (u : ℝ) v := by
      ext t
      constructor
      · rintro ⟨s, h, rfl⟩; exact h
      · intro h; exact ⟨⟨t, ⟨u.2.1.trans h.1, h.2.trans v.2.2⟩⟩, h, rfl⟩
    rw [speedMeasure, withDensity_apply _ measurableSet_Icc,
      setLIntegral_subtype measurableSet_Icc _ (fun t => ‖deriv c t‖ₑ), hs,
      intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc]
    have hInt : IntegrableOn (deriv c) (Icc (u : ℝ) v) :=
      ((continuousOn_velocity hab hc hr).mono (Icc_subset_Icc u.2.1 v.2.2)).integrableOn_Icc
    exact (ofReal_integral_norm_eq_lintegral_eNorm hInt).symm
  have hp : speedMeasure c a b = (μH[1] : Measure V).comap f := by
    apply Measure.ext_of_Icc'
    · intro u v huv; rw [hpiece u v huv]; exact ENNReal.ofReal_ne_top
    · intro u v huv
      rw [hpiece u v huv, hf.comap_apply, ← hausdorffLength_image_Icc huv
        (hc.mono (Icc_subset_Icc u.2.1 v.2.2)) (hinj.mono (Icc_subset_Icc u.2.1 v.2.2))]
      congr 1
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ⟨u.2.1.trans ht.1, ht.2.trans v.2.2⟩⟩, ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  change (speedMeasure c a b).map f = _
  rw [hp, hf.map_comap]
  congr 1
  ext z
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t, t.2, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩

/-- The position and oriented unit tangent of a regular parametrized arc, sampled at a point
of its closed parameter interval. Its velocity is nonzero everywhere on that interval.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (3). -/
def orientedSample (c : ℝ → V) (a b : ℝ) (hr : ∀ t ∈ Icc a b, deriv c t ≠ 0) (s : Icc a b) :
    V × sphere (0 : V) 1 := (c s, direction (deriv c s) (hr s s.property))

omit [MeasurableSpace V] [BorelSpace V] [CompleteSpace V] in
private theorem continuous_sample {c : ℝ → V} {a b : ℝ} (hab : a < b)
    (hc : ContDiffOn ℝ 1 c (Icc a b)) (hr : ∀ t ∈ Icc a b, deriv c t ≠ 0) :
    Continuous (orientedSample c a b hr) := by
  have hv := continuousOn_iff_continuous_domRestrict.mp (continuousOn_velocity hab hc hr)
  have ht : Continuous (fun s : Icc a b => direction (deriv c s) (hr s s.property)) :=
    ((hv.norm.inv₀ (fun s => norm_ne_zero_iff.mpr (hr s s.property))).smul hv).subtype_mk _
  exact (continuousOn_iff_continuous_domRestrict.mp hc.continuousOn).prodMk ht

omit [MeasurableSpace V] [BorelSpace V] [NormedSpace ℝ V] [CompleteSpace V] in
private theorem embedded_param {c : ℝ → V} {a b : ℝ} (hc : ContinuousOn c (Icc a b))
    (hi : InjOn c (Icc a b)) : Topology.IsClosedEmbedding (fun t : Icc a b => c t) :=
  (continuousOn_iff_continuous_domRestrict.mp hc).isClosedEmbedding
    (fun s t h => Subtype.ext (hi s.2 t.2 h))

/-- For a regular injective `C¹` curve on `[a,b]`, `a < b`, the pushforward of speed-weighted
Lebesgue measure by the position/unit-tangent lift is the lifted Hausdorff length of the image.
Here `T` is any measurable unit field agreeing with the normalized velocity along the arc in
the real Banach space with its Borel σ-algebra. Values of `T` off the curve do not matter.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (3). -/
theorem map_orientedSample_eq_liftedLength {c : ℝ → V} {a b : ℝ} (hab : a < b)
    (hc : ContDiffOn ℝ 1 c (Icc a b)) (hi : InjOn c (Icc a b)) (hr : ∀ t ∈ Icc a b, deriv c t ≠ 0)
    {T : V → sphere (0 : V) 1} (hm : Measurable T)
    (hT : ∀ t : Icc a b, T (c t) = (orientedSample c a b hr t).2) :
    ((volume.comap ((↑) : Icc a b → ℝ)).withDensity fun t => ‖deriv c t‖ₑ).map
      (orientedSample c a b hr) = liftedLength (c '' Icc a b) T := by
  have hm' : Measurable (fun x : V => (x, T x)) := measurable_id.prodMk hm
  rw [liftedLength, ← map_speed_eq_hausdorff hab hc hi hr,
    Measure.map_map hm' (embedded_param hc.continuousOn hi).measurable]
  congr 1
  funext s
  exact Prod.ext rfl (hT s).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (V × sphere (0 : V) 1) ℝ]

/-- For a regular injective `C¹` curve on `[a,b]`, `a < b`, integration of evaluations against
speed gives exactly the Riesz dual of the RKHS mean of the image's lifted Hausdorff length.
The second-countable real Banach ambient space carries its Borel σ-algebra. The measurable unit
field `T` agrees with the normalized velocity at each parameter in `[a,b]`.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, (3)–(4). -/
theorem varifold_eq_dual_meanEmbedding [SecondCountableTopology V] {c : ℝ → V} {a b : ℝ}
    (hab : a < b)
    (hc : ContDiffOn ℝ 1 c (Icc a b)) (hi : InjOn c (Icc a b)) (hr : ∀ t ∈ Icc a b, deriv c t ≠ 0)
    {T : V → sphere (0 : V) 1} (hm : Measurable T)
    (hT : ∀ t : Icc a b, T (c t) = (orientedSample c a b hr t).2) :
    varifold H c a b =
      InnerProductSpace.toDual ℝ H (meanEmbedding H (liftedLength (c '' Icc a b) T)) := by
  have he := (continuous_sample hab hc hr).isClosedEmbedding (fun s t e =>
    Subtype.ext (hi s.2 t.2 (congrArg Prod.fst e)))
  have hv := continuousOn_iff_continuous_domRestrict.mp (continuousOn_velocity hab hc hr)
  unfold varifold
  apply congrArg (InnerProductSpace.toDual ℝ H)
  rw [meanEmbedding, ← map_orientedSample_eq_liftedLength hab hc hi hr hm hT,
    he.measurableEmbedding.integral_map]
  change _ = ∫ t, featureMap H (orientedSample c a b hr t)
    ∂(volume.comap ((↑) : Icc a b → ℝ)).withDensity (fun t => (‖deriv c (t : ℝ)‖₊ : ℝ≥0∞))
  have hmSpeed : Measurable (fun t : Icc a b => ‖deriv c (t : ℝ)‖₊) := hv.nnNorm.measurable
  rw [integral_withDensity_eq_integral_smul hmSpeed
      (fun t => featureMap H (orientedSample c a b hr t)), arcIntegral,
    intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype_comap measurableSet_Icc]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp [density, hr t t.property, orientedSample, NNReal.smul_def]

omit [CompleteSpace V] in
private theorem exists_image_field {c : ℝ → V} {a b : ℝ} (hab : a < b)
    (hc : ContDiffOn ℝ 1 c (Icc a b)) (hi : InjOn c (Icc a b)) (hr : ∀ t ∈ Icc a b, deriv c t ≠ 0) :
    ∃ T : V → sphere (0 : V) 1, Measurable T ∧ ContinuousOn T (c '' Icc a b) ∧
      ∀ s : Icc a b, T (c s) = (orientedSample c a b hr s).2 := by
  let f (s : Icc a b) := c s
  have he := embedded_param hc.continuousOn hi
  have ht := (continuous_sample hab hc hr).snd
  obtain ⟨T, hm, hTf⟩ := he.measurableEmbedding.exists_measurable_extend ht.measurable
    (fun _ => ⟨(orientedSample c a b hr ⟨a, left_mem_Icc.mpr hab.le⟩).2⟩)
  have hmatch (s : Icc a b) : T (c s) = (orientedSample c a b hr s).2 := congrFun hTf s
  refine ⟨T, hm, ?_, hmatch⟩
  have hset : range f = c '' Icc a b := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
  rw [← hset, continuousOn_iff_continuous_domRestrict]
  let e := he.isEmbedding.toHomeomorph
  have h : (range f).domRestrict T = (fun t => (orientedSample c a b hr t).2) ∘ e.symm := by
    funext z
    obtain ⟨s, rfl⟩ := e.surjective z
    change T (c s) = (orientedSample c a b hr (e.symm (e s))).2
    simpa using hmatch s
  rw [h]
  exact ht.comp e.symm.continuous

universe u

open MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel

private theorem gaussian_realization (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (σx σt : ℝ) : ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℝ K)
      (_ : CompleteSpace K) (_ : RKHS ℝ K (W × sphere (0 : W) 1) ℝ),
      ∀ p q, kernelValue K p q = gaussianKernel σx σt p q := by
  let X := W × sphere (0 : W) 1
  let k : X → X → ℝ := gaussianKernel σx σt
  have hps := posSemidef_of_isPosDefKernel (gaussianKernel_posDef (V := W) σx σt)
  have hsym (x y : X) : k x y = k y x := by
    simpa [Matrix.conjTranspose_apply, k] using congrFun (congrFun hps.1 y) x
  let A : Matrix X X (ℝ →L[ℝ] ℝ) := Matrix.of fun x y => k x y • ContinuousLinearMap.id ℝ ℝ
  -- Scalar specialization of Moore–Aronszajn, as in `exists_featureMap_of_isPosDefKernel`.
  have hA : A.PosSemidef := by
    rw [RKHS.posSemidef_iff_re_sum_kernel']
    refine ⟨?_, fun w => ?_⟩
    · ext x y
      simp [A, Matrix.conjTranspose_apply, hsym x y, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_id]
    · have h := hps.2 w
      change 0 ≤ w.sum (fun x a => w.sum fun y b => star a * k x y * b) at h
      simp only [star_trivial] at h
      simp only [A, Matrix.of_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, RCLike.re_to_real]
      rw [Finsupp.sum_comm] at h
      refine le_of_le_of_eq h (Finsupp.sum_congr fun x _ => Finsupp.sum_congr fun y _ => ?_)
      simp only [RCLike.inner_apply, conj_trivial]
      ring
  let : Fact A.PosSemidef := ⟨hA⟩
  refine ⟨RKHS.OfKernel A, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro p q
  rw [← featureMap_apply, featureMap, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
  simp [A, k]

omit [MeasurableSpace V] [BorelSpace V] [CompleteSpace V] in
private theorem sample_range {c : ℝ → V} {a b : ℝ} (hr : ∀ t ∈ Icc a b, deriv c t ≠ 0)
    (T : V → sphere (0 : V) 1) (h : ∀ t : Icc a b, T (c t) = (orientedSample c a b hr t).2) :
    range (orientedSample c a b hr) = (fun x => (x, T x)) '' (c '' Icc a b) := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨c s, ⟨s, s.property, rfl⟩, Prod.ext rfl (h s)⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨⟨t, ht⟩, Prod.ext rfl (h ⟨t, ht⟩).symm⟩

omit [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  [NormedSpace ℝ V] [CompleteSpace V] in
private theorem nontrivial_image {c : ℝ → V} {a b : ℝ} (hab : a < b) (hi : InjOn c (Icc a b)) :
    (c '' Icc a b).Nontrivial := by
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  exact ⟨c a, mem_image_of_mem c ha, c b, mem_image_of_mem c hb, fun e => hab.ne (hi ha hb e)⟩

/-- For two regular injective `C¹` parametrizations in a finite-dimensional real inner product
space with its Borel σ-algebra, on the same `[a,b]` with `a < b`, zero of the explicit
Gaussian double-integral distance at positive spatial and tangent bandwidths implies equality of
their position/unit-tangent images, endpoints included. No RKHS or area-formula hypothesis is
needed; the parametrizations themselves need not agree.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, (3)–(6). -/
theorem oriented_image_eq_of_gaussianDistance_eq_zero {W : Type u} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {σx σt a b : ℝ} (hx : 0 < σx) (ht : 0 < σt) (hab : a < b) (c d : ℝ → W)
    (hc : ContDiffOn ℝ 1 c (Icc a b)) (hd : ContDiffOn ℝ 1 d (Icc a b))
    (hic : InjOn c (Icc a b)) (hid : InjOn d (Icc a b))
    (hrc : ∀ s ∈ Icc a b, deriv c s ≠ 0) (hrd : ∀ s ∈ Icc a b, deriv d s ≠ 0)
    (hzero : gaussianDistance σx σt a b c d = 0) :
    range (orientedSample c a b hrc) = range (orientedSample d a b hrd) := by
  obtain ⟨K, _, _, _, _, hk⟩ := gaussian_realization W σx σt
  obtain ⟨T, mT, cT, hT⟩ := exists_image_field hab hc hic hrc
  obtain ⟨R, mR, cR, hR⟩ := exists_image_field hab hd hid hrd
  have fin (f : ℝ → W) (hf : ContDiffOn ℝ 1 f (Icc a b)) (hi : InjOn f (Icc a b))
      (A : W → sphere (0 : W) 1) : IsFiniteMeasure (liftedLength (f '' Icc a b) A) := by
    let : IsFiniteMeasure ((μH[1] : Measure W).restrict (f '' Icc a b)) :=
      isFiniteMeasure_restrict.mpr
        ((hausdorffLength_image_Icc hab.le hf hi).trans_ne ENNReal.ofReal_ne_top)
    exact Measure.isFiniteMeasure_map _ _
  let := fin c hc hic T
  let := fin d hd hid R
  rw [gaussianDistance_eq_dist σx σt hk c d a b hab.le hc.continuousOn
    (continuousOn_velocity hab hc hrc) hrc hd.continuousOn (continuousOn_velocity hab hd hrd) hrd,
    dist_eq_norm, varifold_eq_dual_meanEmbedding hab hc hic hrc mT hT,
    varifold_eq_dual_meanEmbedding hab hd hid hrd mR hR, ← map_sub, LinearIsometryEquiv.norm_map,
    ← dist_eq_norm_sub] at hzero
  rw [sample_range hrc T hT, sample_range hrd R hR]
  exact oriented_image_eq_of_dist_zero hx ht hk
    (isCompact_Icc.image_of_continuousOn hc.continuousOn)
    (isPreconnected_Icc.image _ hc.continuousOn) (nontrivial_image hab hic)
    (isCompact_Icc.image_of_continuousOn hd.continuousOn)
    (isPreconnected_Icc.image _ hd.continuousOn)
    (nontrivial_image hab hid) mT cT mR cR hzero

end OrientedVarifold
