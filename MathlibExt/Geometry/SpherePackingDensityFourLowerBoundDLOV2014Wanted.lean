/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDensityFour

/-!
# Lower bound for sphere-packing density in four dimensions

The definition `MathlibExt.Geometry.SpherePackingDensityFourWanted.lowerBound_dLOV2014`
states the lower bound. The proof uses unit balls centered at vectors whose coordinates
are all even integers or all odd integers. Averaging over a fundamental cell bounds
the supremum over observation centers at each positive observation radius.

## Main results

* `MathlibExt.Geometry.SpherePackingDensityFourWanted.lowerBound_dLOV2014_wanted`
  proves that the sphere-packing density in four dimensions is at least `π²/16`.

Source: optimizationproblems `constants/36a.md`, frozen catalogue SHA256
`5be76ae842abb1b5154ab2fd538c4c5c4cebd91ee72b0fc009bd6ba99fd9b89b`;
H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of
Mathematics 157 (2003), 689--714, arXiv:math/0110009, Appendix A and Table 3;
D. de Laat, F. M. de Oliveira Filho and F. Vallentin, *Upper bounds for packings
of spheres of several radii*, Forum of Mathematics, Sigma 2 (2014),
DOI 10.1017/fms.2014.24, arXiv:1206.2608, Section 1.4 and Table 1.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Pointwise

namespace MathlibExt.Geometry.SpherePackingDensityFourWanted

noncomputable section

/-- **Statement of the lower bound for sphere packing in dimension four.** The proposition that
the sphere packing density $\Delta_4$ of $\mathbb{R}^4$, the supremum of the upper densities of
all packings of congruent balls in $\mathbb{R}^4$, satisfies $\frac{\pi^2}{16} \le \Delta_4$.

Source: dLOV2014 Table 1, center-density lower bound `0.12500 = 1/8`,
converted exactly to `π²/16`; `0.616850` is only an approximation. -/
def lowerBound_dLOV2014 : Prop :=
  ENNReal.ofReal (Real.pi ^ 2 / 16) ≤ spherePackingDensity4

private theorem integral_translate (b : Module.Basis (Fin 4) ℝ Space) (U : Set Space)
    (hU : MeasurableSet U)
    (hper : ∀ (g : Submodule.span ℤ (Set.range b)) (x : Space),
      g +ᵥ x ∈ U ↔ x ∈ U) (y : Space) :
    ∫⁻ x in ZSpan.fundamentalDomain b, U.indicator (fun _ => (1 : ℝ≥0∞)) (y + x) =
      volume (U ∩ ZSpan.fundamentalDomain b) := by
  classical
  let : VAddInvariantMeasure (Submodule.span ℤ (Set.range b)) Space volume :=
    inferInstanceAs
      (VAddInvariantMeasure (Submodule.span ℤ (Set.range b)).toAddSubgroup Space volume)
  let F := ZSpan.fundamentalDomain b
  have hF := ZSpan.isAddFundamentalDomain b volume
  have hFy := hF.vadd_of_comm y
  have hi : ∀ (g : Submodule.span ℤ (Set.range b)) (x : Space),
      U.indicator (fun _ => (1 : ℝ≥0∞)) (g +ᵥ x) = U.indicator (fun _ => 1) x := by
    intro g x
    simp only [Set.indicator, hper g x]
  calc
    _ = ∫⁻ x in (fun x : Space => y + x) '' F, U.indicator (fun _ => (1 : ℝ≥0∞)) x :=
      (measurePreserving_add_left volume y).setLIntegral_comp_emb
        (Homeomorph.addLeft y).measurableEmbedding _ F
    _ = ∫⁻ x in F, U.indicator (fun _ => (1 : ℝ≥0∞)) x :=
      hFy.setLIntegral_eq hF _ hi
    _ = volume (U ∩ F) := by simp [lintegral_indicator hU, Measure.restrict_apply hU]

private theorem covered_integral (U : Set Space) (hU : MeasurableSet U) (p : Space)
    (R : PositiveRadius) :
    volume (U ∩ Metric.ball p (R : ℝ)) =
      ∫⁻ y in Metric.ball (0 : Space) (R : ℝ), U.indicator (fun _ => (1 : ℝ≥0∞)) (p + y) := by
  classical
  have hB : MeasurableSet (Metric.ball p (R : ℝ)) := Metric.isOpen_ball.measurableSet
  calc
    _ = ∫⁻ x, (U ∩ Metric.ball p (R : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      simp [lintegral_indicator (hU.inter hB)]
    _ = ∫⁻ y, (U ∩ Metric.ball p (R : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) (p + y) :=
      (lintegral_add_left_eq_self _ p).symm
    _ = _ := by
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
      apply lintegral_congr
      intro y
      have : p + y ∈ Metric.ball p (R : ℝ) ↔ y ∈ Metric.ball (0 : Space) (R : ℝ) := by
        simp [Metric.mem_ball, dist_eq_norm]
      simp only [Set.indicator, Set.mem_inter_iff, this]
      split_ifs <;> simp_all

private theorem average_covered (b : Module.Basis (Fin 4) ℝ Space) (U : Set Space)
    (hU : MeasurableSet U)
    (hper : ∀ (g : Submodule.span ℤ (Set.range b)) (x : Space),
      g +ᵥ x ∈ U ↔ x ∈ U) (R : PositiveRadius) :
    ∫⁻ p in ZSpan.fundamentalDomain b, volume (U ∩ Metric.ball p (R : ℝ)) =
      volume (Metric.ball (0 : Space) (R : ℝ)) * volume (U ∩ ZSpan.fundamentalDomain b) := by
  simp_rw [covered_integral U hU]
  rw [lintegral_lintegral_swap]
  · simp_rw [add_comm, integral_translate b U hU hper]
    simp [mul_comm]
  · exact ((measurable_const.indicator hU).comp
      (measurable_fst.add measurable_snd)).aemeasurable

private theorem cell_density_le (b : Module.Basis (Fin 4) ℝ Space) (P : Packing)
    (U : Set Space) (hU : MeasurableSet U) (hsub : U ⊆ packingRegion P)
    (hper : ∀ (g : Submodule.span ℤ (Set.range b)) (x : Space),
      g +ᵥ x ∈ U ↔ x ∈ U) (R : PositiveRadius) :
    volume (U ∩ ZSpan.fundamentalDomain b) / volume (ZSpan.fundamentalDomain b) ≤
      centeredRadiusDensity P R := by
  let V := volume (Metric.ball (0 : Space) (R : ℝ))
  let D := centeredRadiusDensity P R
  have hV0 : V ≠ 0 := observationVolume_ne_zero 0 R
  have hVtop : V ≠ ⊤ := observationVolume_ne_top 0 R
  have hF0 := ZSpan.measure_fundamentalDomain_ne_zero b (μ := volume)
  have hFtop : volume (ZSpan.fundamentalDomain b) ≠ ⊤ :=
    ne_of_lt (ZSpan.fundamentalDomain_isBounded b).measure_lt_top
  apply (ENNReal.div_le_iff hF0 hFtop).mpr
  have hnum : ∀ p : Space, volume (U ∩ Metric.ball p (R : ℝ)) ≤ D * V := by
    intro p
    have hp : volume (Metric.ball p (R : ℝ)) = V := by
      simp only [V, EuclideanSpace.volume_ball]
    have h := (ENNReal.div_le_iff (observationVolume_ne_zero p R)
      (observationVolume_ne_top p R)).mp (le_iSup (fun p => finiteRadiusDensity P p R) p)
    exact (measure_mono (Set.inter_subset_inter_left _ hsub)).trans (hp ▸ h)
  have hi := lintegral_mono hnum (μ := volume.restrict (ZSpan.fundamentalDomain b))
  rw [average_covered b U hU hper R, lintegral_const, Measure.restrict_apply_univ] at hi
  apply (ENNReal.mul_le_mul_iff_right hV0 hVtop).mp
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hi

private def periodBasis : Module.Basis (Fin 4) ℝ Space :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.isUnitSMul
    (w := fun _ => (2 : ℝ)) (fun _ => isUnit_iff_ne_zero.mpr (by norm_num))

private abbrev periodLattice := Submodule.span ℤ (Set.range periodBasis)

private def offset : Space := WithLp.toLp 2 (fun _ => (1 : ℝ))

private def latticeCenters : Set Space :=
  (periodLattice : Set Space) ∪ (fun x : Space => offset + x) '' periodLattice

private theorem lattice_coord (x : Space) (hx : x ∈ periodLattice) (i : Fin 4) :
    ∃ z : ℤ, x i = 2 * z := by
  obtain ⟨z, hz⟩ := (periodBasis.mem_span_iff_repr_mem ℤ x).mp hx i
  refine ⟨z, ?_⟩
  norm_num [periodBasis, Module.Basis.repr_isUnitSMul, Units.smul_def,
    EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr] at hz
  linarith

private theorem lattice_norm (x : Space) (hx : x ∈ periodLattice) (hne : x ≠ 0) :
    2 ≤ ‖x‖ := by
  by_contra! h
  apply hne
  ext i
  obtain ⟨z, hz⟩ := lattice_coord x hx i
  have hc : |x i| < 2 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans_lt h
  rw [hz] at hc
  have hi : (-1 : ℝ) < z ∧ (z : ℝ) < 1 := by
    have := abs_lt.mp hc
    constructor <;> linarith
  have hi' : (-1 : ℤ) < z ∧ z < 1 := by exact_mod_cast hi
  have hz0 : z = 0 := by omega
  simpa [hz0] using hz

private theorem offset_lattice_norm (x : Space) (hx : x ∈ periodLattice) :
    2 ≤ ‖offset + x‖ := by
  have hc : ∀ i : Fin 4, 1 ≤ ((offset + x) i) ^ 2 := by
    intro i
    obtain ⟨z, hz⟩ := lattice_coord x hx i
    change 1 ≤ (1 + x i) ^ 2
    rw [hz]
    by_cases h : 0 ≤ z
    · have h' : (0 : ℝ) ≤ z := by exact_mod_cast h
      nlinarith
    · have h' : z ≤ -1 := by omega
      have h'' : (z : ℝ) ≤ -1 := by exact_mod_cast h'
      nlinarith
  have hn : 4 ≤ ‖offset + x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    calc
      4 = ∑ _ : Fin 4, (1 : ℝ) := by norm_num
      _ ≤ _ := Finset.sum_le_sum fun i _ => hc i
  nlinarith [norm_nonneg (offset + x)]

private theorem centers_separated :
    latticeCenters.Pairwise (fun x y => (1 : ℝ) + 1 ≤ dist x y) := by
  intro x hx y hy hxy
  norm_num only
  rcases hx with hx | ⟨a, ha, rfl⟩ <;> rcases hy with hy | ⟨b, hb, rfl⟩
  · simpa [dist_eq_norm] using lattice_norm (x - y) (periodLattice.sub_mem hx hy)
      (sub_ne_zero.mpr hxy)
  · rw [dist_comm, dist_eq_norm]
    simpa only [add_sub_assoc] using offset_lattice_norm (b - x) (periodLattice.sub_mem hb hx)
  · rw [dist_eq_norm]
    simpa only [add_sub_assoc] using offset_lattice_norm (a - y) (periodLattice.sub_mem ha hy)
  · rw [dist_eq_norm, add_sub_add_left_eq_sub]
    exact lattice_norm (a - b) (periodLattice.sub_mem ha hb)
      (sub_ne_zero.mpr (fun h => hxy (congrArg (offset + ·) h)))

private def latticePacking : Packing where
  radius := 1
  radius_pos := zero_lt_one
  centers := latticeCenters
  interior_disjoint := MathlibExt.Geometry.isBallPacking_iff_pairwise_dist.mpr centers_separated

private def site (q : Bool × periodLattice) : Space :=
  if q.1 then offset + q.2 else q.2

private def occupied : Set Space := ⋃ q : Bool × periodLattice, Metric.ball (site q) 1

private theorem site_mem (q : Bool × periodLattice) : site q ∈ latticeCenters := by
  cases q with
  | mk t g =>
    cases t
    · exact Or.inl g.property
    · exact Or.inr ⟨g, g.property, rfl⟩

private theorem site_injective : Function.Injective site := by
  rintro ⟨t, g⟩ ⟨u, h⟩ he
  cases t <;> cases u
  · congr 1
    exact Subtype.ext he
  · have hn := offset_lattice_norm ((h : Space) - g) (periodLattice.sub_mem h.property g.property)
    have hz : offset + ((h : Space) - g) = 0 := by
      change (g : Space) = offset + h at he
      rw [← add_sub_assoc, ← he, sub_self]
    rw [hz, norm_zero] at hn
    norm_num at hn
  · have hn := offset_lattice_norm ((g : Space) - h) (periodLattice.sub_mem g.property h.property)
    have hz : offset + ((g : Space) - h) = 0 := by
      change offset + g = (h : Space) at he
      rw [← add_sub_assoc, he, sub_self]
    rw [hz, norm_zero] at hn
    norm_num at hn
  · congr 1
    exact Subtype.ext (add_left_cancel he)

private theorem occupied_sub : occupied ⊆ packingRegion latticePacking := by
  intro x hx
  obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨site q, Set.mem_iUnion.mpr ⟨site_mem q,
    Metric.ball_subset_closedBall hq⟩⟩

private theorem occupied_add (g : periodLattice) (x : Space) (hx : x ∈ occupied) :
    (g : Space) + x ∈ occupied := by
  obtain ⟨⟨t, h⟩, hh⟩ := Set.mem_iUnion.mp hx
  refine Set.mem_iUnion.mpr ⟨(t, g + h), ?_⟩
  have hs : site (t, g + h) = (g : Space) + site (t, h) := by
    cases t <;> simp [site, add_left_comm]
  rw [hs, Metric.mem_ball, dist_add_left]
  exact hh

private theorem occupied_periodic (g : periodLattice) (x : Space) :
    g +ᵥ x ∈ occupied ↔ x ∈ occupied := by
  constructor
  · intro h
    simpa using occupied_add (-g) ((g : Space) + x) h
  · exact occupied_add g x

private theorem occupied_cell_volume :
    volume (occupied ∩ ZSpan.fundamentalDomain periodBasis) = 2 * unitBallVolume4 := by
  let F := ZSpan.fundamentalDomain periodBasis
  let : VAddInvariantMeasure periodLattice Space volume :=
    inferInstanceAs (VAddInvariantMeasure periodLattice.toAddSubgroup Space volume)
  have hd : Pairwise (fun q r : Bool × periodLattice =>
      Disjoint (Metric.ball (site q) 1) (Metric.ball (site r) 1)) := by
    intro q r hqr
    exact latticePacking.interior_disjoint (site_mem q) (site_mem r) (site_injective.ne hqr)
  have hF := ZSpan.isAddFundamentalDomain periodBasis volume
  have hsum : ∀ c : Space, (∑' g : periodLattice, volume (Metric.ball ((g : Space) + c) 1 ∩ F)) =
      volume (Metric.ball c 1) := by
    intro c
    have hv : ∀ g : periodLattice, g +ᵥ Metric.ball c 1 = Metric.ball ((g : Space) + c) 1 := by
      intro g
      change (g : Space) +ᵥ Metric.ball c 1 = _
      rw [Metric.vadd_ball, vadd_eq_add]
    simpa only [hv] using (hF.measure_eq_tsum (Metric.ball c 1)).symm
  calc
    _ = ∑' q : Bool × periodLattice, volume (Metric.ball (site q) 1 ∩ F) := by
      rw [occupied, Set.iUnion_inter]
      exact measure_iUnion (hd.mono fun _ _ h => h.mono Set.inter_subset_left Set.inter_subset_left)
        (fun _ => Metric.isOpen_ball.measurableSet.inter (ZSpan.fundamentalDomain_measurableSet _))
    _ = (∑' g : periodLattice, volume (Metric.ball ((g : Space) + 0) 1 ∩ F)) +
        ∑' g : periodLattice, volume (Metric.ball ((g : Space) + offset) 1 ∩ F) := by
      simp only [site]
      rw [tsum_prod (f := fun (t : Bool) (g : periodLattice) =>
        volume (Metric.ball (if t then offset + g else g) 1 ∩ F)), tsum_bool]
      simp [add_comm]
    _ = volume (Metric.ball (0 : Space) 1) + volume (Metric.ball offset 1) := by rw [hsum, hsum]
    _ = 2 * unitBallVolume4 := by
      simp only [EuclideanSpace.volume_ball, unitBallVolume4, two_mul]

private theorem period_cell_volume : volume (ZSpan.fundamentalDomain periodBasis) = 16 := by
  let F := ZSpan.fundamentalDomain periodBasis
  have hp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).symm
  have hpre : (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)) ⁻¹' F =
      Set.pi Set.univ (fun _ : Fin 4 => Set.Ico (0 : ℝ) 2) := by
    ext x
    simp only [Set.mem_preimage, F, ZSpan.mem_fundamentalDomain, periodBasis,
      Module.Basis.repr_isUnitSMul, Units.smul_def, EuclideanSpace.basisFun_toBasis,
      PiLp.basisFun_repr, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico]
    norm_num
    constructor <;> intro h i <;> have := h i <;> constructor <;> linarith
  rw [← hp.measure_preimage (ZSpan.fundamentalDomain_measurableSet periodBasis).nullMeasurableSet,
    hpre, volume_pi, Measure.pi_pi]
  norm_num [Real.volume_Ico]

/-- **Lower bound for sphere packing in dimension four.** The sphere packing density $\Delta_4$
of $\mathbb{R}^4$, the supremum of the upper densities of all packings of congruent balls in
$\mathbb{R}^4$, satisfies $\frac{\pi^2}{16} \le \Delta_4$.

Source: dLOV2014 Table 1. Known literature bound; no Lean proof supplied. -/
public theorem lowerBound_dLOV2014_wanted : lowerBound_dLOV2014 := by
  have hcell : 2 * unitBallVolume4 / 16 = ENNReal.ofReal (Real.pi ^ 2 / 16) := by
    rw [unitBallVolume4_eq]
    calc
      _ = ENNReal.ofReal (2 * (Real.pi ^ 2 / 2) / 16) := by
        rw [ENNReal.ofReal_div_of_pos (x := 2 * (Real.pi ^ 2 / 2)) (by norm_num),
          ENNReal.ofReal_mul (p := 2) (by norm_num)]
        norm_num
      _ = _ := by congr 1; ring
  have hR (R : PositiveRadius) :
      ENNReal.ofReal (Real.pi ^ 2 / 16) ≤ centeredRadiusDensity latticePacking R := by
    have h := cell_density_le periodBasis latticePacking occupied
      (isOpen_iUnion (fun _ => Metric.isOpen_ball)).measurableSet occupied_sub occupied_periodic R
    simpa only [occupied_cell_volume, period_cell_volume, hcell] using h
  exact (le_limsup_of_frequently_le (Filter.Eventually.of_forall hR).frequently
    (isBoundedUnder_of ⟨1, centeredRadiusDensity_le_one latticePacking⟩)).trans
    (le_iSup upperDensity latticePacking)

end
end MathlibExt.Geometry.SpherePackingDensityFourWanted
