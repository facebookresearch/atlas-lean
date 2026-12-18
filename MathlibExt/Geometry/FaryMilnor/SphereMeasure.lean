/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.Defs

/-!
# The surface measure on the unit sphere of `ℝ³`

Total mass `4π`, positivity on nonempty open sets, null points, and the area `2θ` of a lune
between two half-spaces whose normals make the angle `θ`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor

open scoped ENNReal Pointwise

namespace SphereMeasure

/-! ### Cones over subsets of the sphere -/

/-- A point lies in the open cone `(0, 1) • s` over a set `s` of unit vectors given by a
predicate exactly when its norm lies in `(0, 1)` and its normalisation satisfies the predicate. -/
private theorem mem_cone_iff (P : Space → Prop) (x : Space) :
    x ∈ Ioo (0 : ℝ) 1 • ((↑) '' {v : Metric.sphere (0 : Space) 1 | P v} : Set Space) ↔
      0 < ‖x‖ ∧ ‖x‖ < 1 ∧ P (‖x‖⁻¹ • x) := by
  constructor
  · rintro ⟨t, ht, _, ⟨v, hv, rfl⟩, rfl⟩
    have hv1 : ‖(v : Space)‖ = 1 := by simp
    have hnt : ‖t • (v : Space)‖ = t := by rw [norm_smul, hv1, Real.norm_of_nonneg ht.1.le, mul_one]
    refine ⟨by rw [hnt]; exact ht.1, by rw [hnt]; exact ht.2, ?_⟩
    rw [hnt, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
    exact hv
  · rintro ⟨h0, h1, hP⟩
    refine ⟨‖x‖, ⟨h0, h1⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, ?_⟩, hP, rfl⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · change ‖x‖ • ‖x‖⁻¹ • x = x
      rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]

/-! ### Volumes of solids of revolution in cylindrical coordinates -/

/-- The length of the vertical chord `{z | z² + s < 1}` of the unit ball at squared distance `s`
from the axis. -/
private def chord (s : ℝ) : ℝ≥0∞ :=
  volume {z : ℝ | z ^ 2 + s < 1}

private theorem chord_antitone : Antitone chord := fun s t hst ↦
  measure_mono fun z (hz : z ^ 2 + t < 1) ↦ show z ^ 2 + s < 1 by linarith

/-- The constant `∫_0^∞ r · chord(r²) dr` of the volume of the unit ball in cylindrical
coordinates. -/
private def radialConst : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * chord (r ^ 2)

private theorem volume_cyl {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    volume {q : ℝ × (ℝ × ℝ) | q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2) < 1 ∧ q.2 ∈ S} =
      ∫⁻ w, S.indicator (fun w ↦ chord (w.1 ^ 2 + w.2 ^ 2)) w := by
  have hm : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2) < 1 ∧ q.2 ∈ S} :=
    (measurableSet_lt (f := fun q : ℝ × (ℝ × ℝ) ↦ q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2))
      (g := fun _ ↦ 1) (by fun_prop) (by fun_prop)).inter (hS.preimage measurable_snd)
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : w ∈ S
  · simp [hw, chord]
  · simp [hw]

/-- In cylindrical coordinates, the part of the unit ball over a planar set `S` that is a union of
rays described by the angle set `I` has volume `radialConst · |I ∩ (-π, π)|`. -/
private theorem volume_cyl_polar {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {I : Set ℝ}
    (hI : MeasurableSet I)
    (hSI : ∀ p ∈ polarCoord.target, polarCoord.symm p ∈ S ↔ p.2 ∈ I) :
    volume {q : ℝ × (ℝ × ℝ) | q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2) < 1 ∧ q.2 ∈ S} =
      radialConst * volume (I ∩ Ioo (-π) π) := by
  rw [volume_cyl hS, ← lintegral_comp_polarCoord_symm]
  have key : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
      S.indicator (fun w ↦ chord (w.1 ^ 2 + w.2 ^ 2)) (polarCoord.symm p))
      (fun p ↦ ENNReal.ofReal p.1 * chord (p.1 ^ 2) * I.indicator 1 p.2) polarCoord.target := by
    intro p hp
    dsimp only
    by_cases h : p.2 ∈ I
    · rw [indicator_of_mem ((hSI p hp).2 h), indicator_of_mem h, polarCoord_symm_apply]
      simp only [Pi.one_apply, mul_one, smul_eq_mul]
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    · rw [indicator_of_notMem (mt (hSI p hp).1 h), indicator_of_notMem h]
      simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet key, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun r ↦ ENNReal.ofReal r * chord (r ^ 2)) (g := I.indicator 1)
      ((ENNReal.measurable_ofReal.mul
        (chord_antitone.measurable.comp (measurable_id.pow_const 2))).aemeasurable)
      ((measurable_one.indicator hI).aemeasurable),
    lintegral_indicator_one hI, Measure.restrict_apply hI]
  rfl

/-- The coordinates `(c₀, (c₁, c₂))` of a vector of `ℝ³`. -/
private def coords (c : EuclideanSpace ℝ (Fin 3)) : ℝ × (ℝ × ℝ) :=
  (c 0, (c 1, c 2))

private theorem measurePreserving_coords : MeasurePreserving coords := by
  have h := ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))
  convert h using 1
  · funext c
    simp [coords, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv,
      MeasurableEquiv.finTwoArrow, Fin.tail]

/-- In an orthonormal frame `B` of `ℝ³`, the part of the unit ball whose projection to the plane
of `B 1, B 2` lies in a union `S` of rays with angle set `I` has volume
`radialConst · |I ∩ (-π, π)|`. -/
private theorem volume_frame (B : OrthonormalBasis (Fin 3) ℝ Space) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) {I : Set ℝ} (hI : MeasurableSet I)
    (hSI : ∀ p ∈ polarCoord.target, polarCoord.symm p ∈ S ↔ p.2 ∈ I) :
    volume {x : Space | ‖x‖ < 1 ∧ (inner ℝ (B 1) x, inner ℝ (B 2) x) ∈ S} =
      radialConst * volume (I ∩ Ioo (-π) π) := by
  have hm : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2) < 1 ∧ q.2 ∈ S} :=
    (measurableSet_lt (f := fun q : ℝ × (ℝ × ℝ) ↦ q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2))
      (g := fun _ ↦ 1) (by fun_prop) (by fun_prop)).inter (hS.preimage measurable_snd)
  rw [← volume_cyl_polar hS hI hSI,
    ← (measurePreserving_coords.comp B.repr.measurePreserving).measure_preimage
      hm.nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, coords,
    OrthonormalBasis.repr_apply_apply]
  have hx : ‖x‖ ^ 2 = inner ℝ (B 0) x ^ 2 + (inner ℝ (B 1) x ^ 2 + inner ℝ (B 2) x ^ 2) := by
    rw [← B.repr.norm_map, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity),
      Fin.sum_univ_three]
    simp [OrthonormalBasis.repr_apply_apply, add_assoc]
  rw [← hx]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith [norm_nonneg x], h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith [norm_nonneg x], h2⟩

private theorem radialConst_eq : radialConst = ENNReal.ofReal (2 / 3) := by
  have h := volume_frame (EuclideanSpace.basisFun (Fin 3) ℝ) MeasurableSet.univ
    MeasurableSet.univ (I := univ) (fun _ _ ↦ by simp)
  simp only [mem_univ, and_true, univ_inter, Real.volume_Ioo] at h
  have hb : {x : Space | ‖x‖ < 1} = Metric.ball 0 1 := by ext; simp
  rw [hb, EuclideanSpace.volume_ball_fin_three] at h
  simp only [ENNReal.ofReal_one, one_pow, one_mul] at h
  have h2 : (0 : ℝ) < π - -π := by linarith [Real.pi_pos]
  have h3 : ENNReal.ofReal (π * 4 / 3) = ENNReal.ofReal (2 / 3) * ENNReal.ofReal (π - -π) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [h3] at h
  exact ((ENNReal.mul_left_inj (by simpa using h2) ENNReal.ofReal_ne_top).1 h).symm

/-! ### Trigonometry of a lune in polar coordinates -/

private theorem cos_pos_iff_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo (-π) π) :
    0 < Real.cos φ ↔ -(π / 2) < φ ∧ φ < π / 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ Real.cos_pos_of_mem_Ioo h⟩
  by_contra hn
  rcases not_and_or.1 hn with h1 | h1
  · have : Real.cos (-φ) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hφ.1])
    rw [Real.cos_neg] at this
    linarith
  · have : Real.cos φ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hφ.2])
    linarith

private theorem cos_nonpos_iff {ψ : ℝ} (h1 : -(3 * π / 2) < ψ) (h2 : ψ < π / 2) :
    Real.cos ψ ≤ 0 ↔ ψ ≤ -(π / 2) := by
  constructor
  · intro h
    by_contra hn
    have := Real.cos_pos_of_mem_Ioo ⟨lt_of_not_ge hn, h2⟩
    linarith
  · intro h
    have : Real.cos (-ψ) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    rwa [Real.cos_neg] at this

/-- The angle set of a lune. -/
private def luneAngles (θ : ℝ) : Set ℝ :=
  {φ | -(π / 2) < φ ∧ φ < π / 2 ∧ φ ≤ θ - π / 2}

private theorem measurableSet_luneAngles (θ : ℝ) : MeasurableSet (luneAngles θ) :=
  (measurableSet_lt measurable_const measurable_id).inter
    ((measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_id measurable_const))

private theorem volume_luneAngles {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    volume (luneAngles θ ∩ Ioo (-π) π) = ENNReal.ofReal θ := by
  have hsub : luneAngles θ ∩ Ioo (-π) π = luneAngles θ := by
    refine inter_eq_left.2 fun φ hφ ↦ ⟨by linarith [hφ.1, Real.pi_pos], by
      linarith [hφ.2.1, Real.pi_pos]⟩
  rw [hsub]
  apply le_antisymm
  · calc volume (luneAngles θ) ≤ volume (Ioc (-(π / 2)) (θ - π / 2)) :=
          measure_mono fun φ hφ ↦ ⟨hφ.1, hφ.2.2⟩
      _ = ENNReal.ofReal θ := by rw [Real.volume_Ioc]; ring_nf
  · calc ENNReal.ofReal θ = volume (Ioo (-(π / 2)) (θ - π / 2)) := by
          rw [Real.volume_Ioo]; ring_nf
      _ ≤ volume (luneAngles θ) :=
          measure_mono fun φ hφ ↦ ⟨hφ.1, by linarith [hφ.2], hφ.2.le⟩

private theorem lune_polar {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) (p : ℝ × ℝ)
    (hp : p ∈ polarCoord.target) :
    polarCoord.symm p ∈ {w : ℝ × ℝ | 0 < w.1 ∧ Real.cos θ * w.1 + Real.sin θ * w.2 ≤ 0} ↔
      p.2 ∈ luneAngles θ := by
  rw [polarCoord_target] at hp
  obtain ⟨hr, hφ⟩ := hp
  have hr : 0 < p.1 := hr
  simp only [polarCoord_symm_apply, mem_ofPred_eq, luneAngles]
  have e : Real.cos θ * (p.1 * Real.cos p.2) + Real.sin θ * (p.1 * Real.sin p.2) =
      p.1 * Real.cos (p.2 - θ) := by rw [Real.cos_sub]; ring
  rw [e, mul_pos_iff_of_pos_left hr, cos_pos_iff_of_mem_Ioo hφ]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h3' : Real.cos (p.2 - θ) ≤ 0 := by
      by_contra hn
      push Not at hn
      linarith [mul_pos hr hn]
    rw [cos_nonpos_iff (by linarith) (by linarith)] at h3'
    exact ⟨h1, h2, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, mul_nonpos_of_nonneg_of_nonpos hr.le ?_⟩
    rw [cos_nonpos_iff (by linarith) (by linarith)]
    linarith

/-! ### A frame adapted to two unit vectors -/

private theorem exists_frame {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ B : OrthonormalBasis (Fin 3) ℝ Space, B 1 = a ∧
      b = Real.cos (InnerProductGeometry.angle a b) • B 1 +
        Real.sin (InnerProductGeometry.angle a b) • B 2 := by
  set c := inner ℝ a b with hc
  have hcos : Real.cos (InnerProductGeometry.angle a b) = c := by
    rw [InnerProductGeometry.cos_angle, ha, hb]; simp [hc]
  have hsin : Real.sin (InnerProductGeometry.angle a b) = √(1 - c ^ 2) := by
    have := InnerProductGeometry.sin_angle_mul_norm_mul_norm a b
    rw [ha, hb, mul_one, mul_one, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha,
      hb] at this
    rw [this, ← hc]; congr 1; ring
  have hfin : Module.finrank ℝ Space = Fintype.card (Fin 3) := by simp
  set w := b - c • a with hw
  have haa : inner ℝ a a = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have haw : inner ℝ a w = (0 : ℝ) := by
    rw [hw, inner_sub_right, inner_smul_right, haa, ← hc]; ring
  have hww : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hw, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left, haa, hbb,
      real_inner_comm a b, ← hc]
    simp; ring
  by_cases hw0 : w = 0
  · have hbc : b = c • a := by rw [← sub_eq_zero, ← hw, hw0]
    have hc1 : c ^ 2 = 1 := by
      have := hww; rw [hw0, norm_zero] at this; nlinarith
    obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) hfin
      (v := fun _ ↦ a) (s := {1}) (by
        rw [orthonormal_iff_ite]
        rintro ⟨i, hi⟩ ⟨j, hj⟩
        simp only [mem_singleton_iff] at hi hj
        subst hi; subst hj
        simp [ha])
    refine ⟨B, hB 1 rfl, ?_⟩
    rw [hcos, hsin, hc1, sub_self, Real.sqrt_zero, zero_smul, add_zero, hB 1 rfl, hbc]
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hnw : ‖w‖ = √(1 - c ^ 2) := by rw [← hww, Real.sqrt_sq (norm_nonneg _)]
    set e := ‖w‖⁻¹ • w with he
    have hae : inner ℝ a e = (0 : ℝ) := by rw [he, inner_smul_right, haw, mul_zero]
    have hne : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
    obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) hfin
      (v := ![a, a, e]) (s := {1, 2}) (by
        rw [orthonormal_iff_ite]
        rintro ⟨i, hi⟩ ⟨j, hj⟩
        simp only [mem_insert_iff, mem_singleton_iff] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
          simp [ha, hne, hae, real_inner_comm a e])
    have hB1 : B 1 = a := hB 1 (by simp)
    have hB2 : B 2 = e := hB 2 (by simp)
    refine ⟨B, hB1, ?_⟩
    rw [hB1, hB2, hcos, hsin, ← hnw, he, smul_smul, mul_inv_cancel₀ hwpos.ne', one_smul, hw]
    abel

end SphereMeasure

open SphereMeasure

/-- **Area of the unit sphere.** The unit sphere of $\mathbb{R}^3$ has area $4\pi$. -/
theorem sphereMeasure_univ : sphereMeasure univ = ENNReal.ofReal (4 * π) := by
  rw [sphereMeasure, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  simp only [finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- **Open sets have positive area.** A nonempty open subset of the unit sphere of $\mathbb{R}^3$
has positive area. -/
theorem sphereMeasure_pos_of_isOpen {U : Set (Metric.sphere (0 : Space) 1)} (hU : IsOpen U)
    (hne : U.Nonempty) : 0 < sphereMeasure U :=
  hU.measure_pos _ hne

/-- **Points have zero area.** A point of the unit sphere of $\mathbb{R}^3$ has area $0$. -/
theorem sphereMeasure_singleton (x : Metric.sphere (0 : Space) 1) : sphereMeasure {x} = 0 := by
  rw [sphereMeasure, Measure.toSphere_apply' _ (measurableSet_singleton x)]
  have hx : (x : Space) ≠ 0 := by
    intro h
    have := norm_eq_of_mem_sphere x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hspan : (ℝ ∙ (x : Space)) ≠ ⊤ := by
    intro h
    have h1 := finrank_span_singleton (K := ℝ) hx
    rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
    norm_num at h1
  refine mul_eq_zero_of_right _ (measure_mono_null ?_ (Measure.addHaar_submodule _ _ hspan))
  rintro _ ⟨t, -, _, ⟨y, hy, rfl⟩, rfl⟩
  rw [mem_singleton_iff] at hy
  subst hy
  exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)

/-- **Area of a lune.** For unit vectors $a, b \in \mathbb{R}^3$, the set of unit vectors $v$
with $\langle v, a \rangle > 0 \ge \langle v, b \rangle$ has area $2\theta$, where $\theta$ is the
angle between $a$ and $b$. -/
theorem sphereMeasure_lune {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    sphereMeasure {v | 0 < inner ℝ (v : Space) a ∧ inner ℝ (v : Space) b ≤ 0} =
      ENNReal.ofReal (2 * InnerProductGeometry.angle a b) := by
  set θ := InnerProductGeometry.angle a b with hθ
  have h0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg a b
  have hπ : θ ≤ π := InnerProductGeometry.angle_le_pi a b
  obtain ⟨B, hB1, hb'⟩ := exists_frame ha hb
  have hmeas : MeasurableSet
      {v : Metric.sphere (0 : Space) 1 | 0 < inner ℝ (v : Space) a ∧ inner ℝ (v : Space) b ≤ 0} :=
    (measurableSet_lt (f := fun _ ↦ (0 : ℝ))
        (g := fun v : Metric.sphere (0 : Space) 1 ↦ inner ℝ (v : Space) a) measurable_const
        (continuous_subtype_val.inner continuous_const).measurable).inter
      (measurableSet_le (f := fun v : Metric.sphere (0 : Space) 1 ↦ inner ℝ (v : Space) b)
        (g := fun _ ↦ (0 : ℝ)) (continuous_subtype_val.inner continuous_const).measurable
        measurable_const)
  rw [sphereMeasure, Measure.toSphere_apply' _ hmeas]
  have hcone : Ioo (0 : ℝ) 1 • ((↑) '' {v : Metric.sphere (0 : Space) 1 |
        0 < inner ℝ (v : Space) a ∧ inner ℝ (v : Space) b ≤ 0} : Set Space) =
      {x : Space | ‖x‖ < 1 ∧ (inner ℝ (B 1) x, inner ℝ (B 2) x) ∈
        {w : ℝ × ℝ | 0 < w.1 ∧ Real.cos θ * w.1 + Real.sin θ * w.2 ≤ 0}} := by
    ext x
    rw [mem_cone_iff (fun v ↦ 0 < inner ℝ v a ∧ inner ℝ v b ≤ 0)]
    have hxb : inner ℝ x b = Real.cos θ * inner ℝ x a + Real.sin θ * inner ℝ x (B 2) := by
      rw [hb', hB1, inner_add_right, inner_smul_right, inner_smul_right]
    simp only [mem_ofPred_eq, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm x (B 1), real_inner_comm x (B 2), hB1, hxb]
    constructor
    · rintro ⟨h0', h1, h2, h3⟩
      have hi : 0 < ‖x‖⁻¹ := inv_pos.2 h0'
      exact ⟨h1, (mul_pos_iff_of_pos_left hi).1 h2, nonpos_of_mul_nonpos_right h3 hi⟩
    · rintro ⟨h1, h2, h3⟩
      have hx0 : x ≠ 0 := by rintro rfl; simp at h2
      have h0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hi : 0 < ‖x‖⁻¹ := inv_pos.2 h0'
      exact ⟨h0', h1, mul_pos hi h2, mul_nonpos_of_nonneg_of_nonpos hi.le h3⟩
  rw [hcone, volume_frame B ?_ (measurableSet_luneAngles θ) (lune_polar h0 hπ),
    volume_luneAngles h0 hπ, radialConst_eq, finrank_euclideanSpace_fin]
  · rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le (f := fun w : ℝ × ℝ ↦ Real.cos θ * w.1 + Real.sin θ * w.2)
        (g := fun _ ↦ (0 : ℝ)) (by fun_prop) measurable_const)

end MathlibExt.Geometry.FaryMilnor
