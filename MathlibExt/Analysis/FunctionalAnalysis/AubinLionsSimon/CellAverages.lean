/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Bochner cell averages and step trajectories
-/

public section

namespace AubinLionsSimon

section

open MeasureTheory
open scoped ENNReal

variable {α X₀ X : Type*} [MeasurableSpace α] {μ ν : Measure α}
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Compactness of the normalized integral on a cell, after a compact spatial embedding. -/
theorem isCompactOperator_smul_integralCLM
    (i : X₀ →L[ℝ] X) (hi : IsCompactOperator (i : X₀ → X)) (c : ℝ) :
    IsCompactOperator
      (i.comp (c • L1.integralCLM (α := α) (E := X₀) (μ := μ)) :
        (α →₁[μ] X₀) →L[ℝ] X) :=
  hi.comp_clm _

/-- The normalized integrals of a bounded `L¹` family have compact closure. -/
theorem isCompact_closure_image_smul_integralCLM
    (i : X₀ →L[ℝ] X) (hi : IsCompactOperator (i : X₀ → X)) (c : ℝ)
    {F : Set (α →₁[μ] X₀)} (hF : Bornology.IsBounded F) :
    IsCompact (closure ((fun u : α →₁[μ] X₀ => i (c • L1.integralCLM u)) '' F)) := by
  let A : (α →₁[μ] X₀) →L[ℝ] X :=
    i.comp (c • L1.integralCLM (α := α) (E := X₀) (μ := μ))
  have hA : IsCompactOperator (A : (α →₁[μ] X₀) → X) :=
    isCompactOperator_smul_integralCLM i hi c
  exact hA.isCompact_closure_image_of_bounded (f := A.toLinearMap) hF

section FiniteMeasure

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [IsFiniteMeasure ν]

omit [CompleteSpace X₀] in
/-- Restriction to a finite dominated measure and weakening the exponent to one. -/
noncomputable def restrictToL1 (hν : ν ≤ μ) (u : Lp X₀ p μ) : α →₁[ν] X₀ :=
  ((Lp.memLp u).mono_measure hν |>.mono_exponent (Fact.out : 1 ≤ p)).toLp u

omit [CompleteSpace X₀] in
omit [NormedSpace ℝ X₀] in
/-- The restricted trajectory agrees almost everywhere with the original representative. -/
theorem coeFn_restrictToL1 (hν : ν ≤ μ) (u : Lp X₀ p μ) :
    restrictToL1 hν u =ᵐ[ν] u :=
  MemLp.coeFn_toLp _

omit [CompleteSpace X₀] in
omit [NormedSpace ℝ X₀] in
/-- Hölder's bound for the `L¹` norm on a finite dominated measure. -/
theorem norm_restrictToL1_le (hν : ν ≤ μ) (u : Lp X₀ p μ) :
    ‖restrictToL1 hν u‖ ≤ (ν Set.univ ^ (1 - 1 / p.toReal)).toReal * ‖u‖ := by
  have hp' : 0 ≤ 1 - 1 / p.toReal := by
    by_cases hp : p = ⊤
    · simp [hp]
    · have hpR : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hpR)
  have hν' : ν Set.univ ^ (1 - 1 / p.toReal) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg hp' (measure_lt_top ν Set.univ).ne
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_restrictToL1 hν u), Lp.norm_def, mul_comm,
    ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_lt_top (Lp.memLp u).eLpNorm_lt_top hν').ne
  have hm : AEStronglyMeasurable (⇑u) ν :=
    (Lp.aestronglyMeasurable u).mono_measure hν
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 1) (q := p) (Fact.out : 1 ≤ p) hm
  exact (by simpa using h : eLpNorm u 1 ν ≤
    eLpNorm u p ν * ν Set.univ ^ (1 - 1 / p.toReal)).trans
    (by gcongr)

/-- The Bochner mean of a trajectory on a cell is the integral of its restricted `L¹` class. -/
theorem integralCLM_restrictToL1 (hν : ν ≤ μ) (u : Lp X₀ p μ) :
    L1.integralCLM (restrictToL1 hν u) = ∫ t, u t ∂ν := by
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (coeFn_restrictToL1 hν u)

/-- On any finite-measure cell, the averages of a bounded `Lᵖ` family have compact closure
after the compact spatial embedding. No bound on the time derivative is needed here. -/
theorem isCompact_closure_image_average (hν : ν ≤ μ)
    (i : X₀ →L[ℝ] X) (hi : IsCompactOperator (i : X₀ → X)) (c : ℝ)
    {F : Set (Lp X₀ p μ)} (hF : Bornology.IsBounded F) :
    IsCompact (closure ((fun u : Lp X₀ p μ => i (c • ∫ t, u t ∂ν)) '' F)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hF
  have hb : Bornology.IsBounded (restrictToL1 hν '' F) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨(ν Set.univ ^ (1 - 1 / p.toReal)).toReal * R, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (norm_restrictToL1_le hν u).trans (mul_le_mul_of_nonneg_left (hR u hu)
      ENNReal.toReal_nonneg)
  have H := isCompact_closure_image_smul_integralCLM i hi c hb
  simpa only [Set.image_image, Function.comp_apply, integralCLM_restrictToL1] using H

end FiniteMeasure

end

section

open MeasureTheory Set Filter
open scoped ENNReal

variable {A X Y : Type*} [MeasurableSpace A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The mean relative to a finite measure; this is the average on a cell when
the measure is a restriction. -/
noncomputable def cellMean (ν : Measure A) (f : A → X) : X :=
  (ν.real univ)⁻¹ • ∫ t, f t ∂ν

/-- The normalized Bochner integral commutes with the spatial inclusion. -/
theorem map_cellMean {ν : Measure A} {f : A → X} (hf : Integrable f ν) (i : X →L[ℝ] Y) :
    i (cellMean ν f) = cellMean ν (fun t => i (f t)) := by
  rw [cellMean, cellMean, map_smul, i.integral_comp_comm hf]

omit [CompleteSpace X] in
/-- Hölder's estimate on a single cell, with the normalization and measure
factor already cancelled. -/
theorem rpow_measure_mul_norm_cellMean_le {ν : Measure A} [IsFiniteMeasure ν]
    (hν : 0 < ν.real univ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Lp X p ν) :
    (ν.real univ) ^ (1 / p.toReal) * ‖cellMean ν u‖ ≤ ‖u‖ := by
  let v := restrictToL1 (le_refl ν) u
  have he : ∫ t, ‖u t‖ ∂ν = ‖v‖ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae ((coeFn_restrictToL1 (le_refl ν) u).symm.fun_comp norm)
  have hm : ‖∫ t, u t ∂ν‖ ≤ (ν.real univ) ^ (1 - 1 / p.toReal) * ‖u‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [he]
    simpa only [v, measureReal_def, ENNReal.toReal_rpow] using
      norm_restrictToL1_le (le_refl ν) u
  rw [cellMean, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν)]
  calc
    _ ≤ (ν.real univ) ^ (1 / p.toReal) *
        ((ν.real univ)⁻¹ * ((ν.real univ) ^ (1 - 1 / p.toReal) * ‖u‖)) := by
      gcongr
    _ = ((ν.real univ)⁻¹ * ((ν.real univ) ^ (1 / p.toReal) *
        (ν.real univ) ^ (1 - 1 / p.toReal))) * ‖u‖ := by ring
    _ = _ := by
      rw [← Real.rpow_add hν, add_sub_cancel, Real.rpow_one, inv_mul_cancel₀ hν.ne', one_mul]

/-- A bound on the distance from a point to almost every value in a cell
also bounds its distance from the mean. -/
theorem norm_sub_cellMean_le {ν : Measure A} [IsFiniteMeasure ν] (hν : 0 < ν.real univ)
    {f : A → X} (hf : Integrable f ν) (x : X) {M : ℝ}
    (h : ∀ᵐ t ∂ν, ‖x - f t‖ ≤ M) : ‖x - cellMean ν f‖ ≤ M := by
  let m := ν.real univ
  have he : x - cellMean ν f = m⁻¹ • ∫ t, (x - f t) ∂ν := by
    rw [integral_sub (integrable_const x) hf, integral_const, smul_sub, smul_smul]
    simp only [m, inv_mul_cancel₀ hν.ne', one_smul, cellMean]
  have hb : ‖∫ t, (x - f t) ∂ν‖ ≤ m * M := by
    simpa only [m, mul_comm] using norm_integral_le_of_norm_le_const h
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν)]
  calc
    _ ≤ m⁻¹ * (m * M) := mul_le_mul_of_nonneg_left hb (inv_pos.mpr hν).le
    _ = M := by rw [← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul]

end

section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Function

variable {A I X : Type*} [MeasurableSpace A] [Fintype I]
  [NormedAddCommGroup X] {μ : Measure A} [IsFiniteMeasure μ]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : I → Set A}

/-- Assemble a tuple of spatial values into a time step function. -/
noncomputable def cellStep (hC : ∀ j, MeasurableSet (C j)) (v : I → X) : Lp X p μ :=
  ∑ j, indicatorConstLp p (hC j) (measure_ne_top μ (C j)) (v j)

/-- Assembly of finitely many cell values is continuous. -/
theorem continuous_cellStep (hC : ∀ j, MeasurableSet (C j)) :
    Continuous (cellStep (μ := μ) (p := p) (X := X) hC) := by
  unfold cellStep
  refine continuous_finsetSum _ fun j _ => ?_
  suffices h : Continuous (fun x : X => indicatorConstLp (μ := μ) p (hC j)
      (measure_ne_top μ (C j)) x) by
    exact h.comp (continuous_apply j)
  let B : ℝ≥0 := (μ (C j)).toNNReal ^ (1 / p.toReal)
  apply LipschitzWith.continuous (K := B)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, indicatorConstLp_sub, dist_eq_norm]
  rw [show (B : ℝ) = (μ.real (C j)) ^ (1 / p.toReal) from NNReal.coe_rpow _ _, mul_comm]
  exact
    (norm_indicatorConstLp_le (μ := μ) (p := p) (hs := hC j) (c := x - y))

omit [Fact (1 ≤ p)] in
/-- On disjoint cells a step function agrees almost everywhere with its
coefficient for each cell. -/
theorem ae_cellStep_eq (hC : ∀ j, MeasurableSet (C j))
    (hd : Pairwise (Disjoint on C)) (v : I → X) :
    ∀ᵐ t ∂μ, ∀ j, t ∈ C j → cellStep (μ := μ) (p := p) hC v t = v j := by
  classical
  have h : ∀ᵐ t ∂μ, ∀ j, (indicatorConstLp (μ := μ) p (hC j)
      (measure_ne_top μ (C j)) (v j)) t = (C j).indicator (fun _ => v j) t :=
    ae_all_iff.mpr fun j => indicatorConstLp_coeFn
  have hsum := Lp.coeFn_finsetSum (μ := μ) Finset.univ
    (fun j => indicatorConstLp p (hC j) (measure_ne_top μ (C j)) (v j))
  filter_upwards [h, hsum] with t ht he j hj
  change (∑ k, indicatorConstLp p (hC k) (measure_ne_top μ (C k)) (v k) : Lp X p μ) t = _
  rw [he]
  simp_rw [Finset.sum_apply, ht]
  rw [Finset.sum_eq_single j]
  · exact indicator_of_mem hj _
  · intro k _ hkj
    exact indicator_of_notMem (fun hk => disjoint_left.mp (hd hkj) hk hj) _
  · simp

variable {X₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
  [NormedSpace ℝ X]

/-- A fixed finite partition gives a relatively compact set of spatially
embedded step approximants of a bounded Lᵖ family. -/
theorem isCompact_closure_cellAverages (hC : ∀ j, MeasurableSet (C j))
    (i : X₀ →L[ℝ] X) (hi : IsCompactOperator (i : X₀ → X))
    {F : Set (Lp X₀ p μ)} (hF : Bornology.IsBounded F) :
    IsCompact (closure ((fun u : Lp X₀ p μ => cellStep (μ := μ) (p := p) hC
      (fun j => i (cellMean (μ.restrict (C j)) u))) '' F)) := by
  let S (j : I) := closure ((fun u : Lp X₀ p μ => i (cellMean (μ.restrict (C j)) u)) '' F)
  have hS (j : I) : IsCompact (S j) :=
    isCompact_closure_image_average (Measure.restrict_le_self (μ := μ) (s := C j)) i hi
      ((μ.restrict (C j)).real univ)⁻¹ hF
  have hc := (isCompact_univ_pi hS).image (continuous_cellStep (μ := μ) (p := p) hC)
  apply hc.of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ hc.isClosed
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨_, fun j _ => subset_closure ⟨u, hu, rfl⟩, rfl⟩

end

section

open Set MeasureTheory Filter
open scoped ENNReal Function

variable {A I X : Type*} [MeasurableSpace A] [Fintype I]
  [NormedAddCommGroup X] {μ : Measure A} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For finite exponent the power of the Lᵖ norm is the norm-power integral. -/
theorem norm_Lp_rpow_eq_integral (hp : p ≠ ∞) (u : Lp X p μ) :
    ‖u‖ ^ p.toReal = ∫ t, ‖u t‖ ^ p.toReal ∂μ := by
  have hp₀ : p ≠ 0 := ((zero_lt_one : (0 : ℝ≥0∞) < 1).trans_le Fact.out).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hi : 0 ≤ ∫ t, ‖u t‖ ^ p.toReal ∂μ :=
    integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm hp₀ hp,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hi _), ← Real.rpow_mul hi,
    inv_mul_cancel₀ hr.ne', Real.rpow_one]

variable [NormedSpace ℝ X] [IsFiniteMeasure μ] {C : I → Set A}

/-- On a finite measurable partition the step approximation is an Lᵖ contraction. -/
theorem norm_cellStep_cellMean_le (hp : p ≠ ∞) (hC : ∀ j, MeasurableSet (C j))
    (hd : Pairwise (Disjoint on C)) (hc : ∀ᵐ t ∂μ, t ∈ ⋃ j, C j)
    (hpos : ∀ j, 0 < (μ.restrict (C j)).real univ) (u : Lp X p μ) :
    ‖cellStep (μ := μ) (p := p) hC (fun j => cellMean (μ.restrict (C j)) u)‖ ≤ ‖u‖ := by
  let ν (j : I) := μ.restrict (C j)
  let m (j : I) := cellMean (ν j) u
  let w : Lp X p μ := cellStep hC m
  have hp₀ : p ≠ 0 := ((zero_lt_one : (0 : ℝ≥0∞) < 1).trans_le Fact.out).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hsplit (z : Lp X p μ) :
      ‖z‖ ^ p.toReal = ∑ j, ∫ t, ‖z t‖ ^ p.toReal ∂ν j := by
    rw [norm_Lp_rpow_eq_integral hp z, ← integral_iUnion_fintype hC hd
      (fun j => ((Lp.memLp z).integrable_norm_rpow hp₀ hp).restrict (s := C j)),
      Measure.restrict_eq_self_of_ae_mem hc]
  have hlocal (j : I) :
      (ν j).real univ * ‖m j‖ ^ p.toReal ≤ ∫ t, ‖u t‖ ^ p.toReal ∂ν j := by
    let v : Lp X p (ν j) := ((Lp.memLp u).mono_measure Measure.restrict_le_self).toLp u
    have ha : v =ᵐ[ν j] u := MemLp.coeFn_toLp _
    have he : cellMean (ν j) v = m j := by
      change cellMean (ν j) v = cellMean (ν j) u
      unfold cellMean
      rw [integral_congr_ae ha]
    have h := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hpos j).le _) (norm_nonneg _))
      (rpow_measure_mul_norm_cellMean_le (hpos j) v) hr.le
    rw [he, Real.mul_rpow (Real.rpow_nonneg (hpos j).le _) (norm_nonneg _),
      ← Real.rpow_mul (hpos j).le, one_div_mul_cancel hr.ne', Real.rpow_one,
      norm_Lp_rpow_eq_integral hp v] at h
    exact h.trans_eq (integral_congr_ae (ha.mono
      (fun _ ht => congrArg (fun x : X => ‖x‖ ^ p.toReal) ht)))
  apply (Real.rpow_le_rpow_iff (norm_nonneg w) (norm_nonneg u) hr).mp
  rw [hsplit w, hsplit u]
  refine Finset.sum_le_sum fun j _ => ?_
  have hconst : ∀ᵐ t ∂ν j, w t = m j := by
    rw [ae_restrict_iff' (hC j)]
    exact (ae_cellStep_eq (μ := μ) (p := p) hC hd m).mono (fun _ h hn => h j hn)
  have he : (∫ t, ‖w t‖ ^ p.toReal ∂ν j) = ∫ _, ‖m j‖ ^ p.toReal ∂ν j :=
    integral_congr_ae (hconst.mono fun _ ht => congrArg (fun x : X => ‖x‖ ^ p.toReal) ht)
  rw [he, integral_const]
  change (ν j).real univ * ‖m j‖ ^ p.toReal ≤ _
  exact hlocal j

end

section

open Set MeasureTheory Filter
open scoped ENNReal Function

variable {A I Y : Type*} [MeasurableSpace A] [Finite I] [NormedAddCommGroup Y]
  {μ : Measure A} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If a function on each cell is bounded by the integral of a nonnegative
density on that cell, its Lᵖ norm is small when the cell measure is small. -/
theorem norm_Lp_le_of_cellwise_integral (hp : p ≠ ∞) {C : I → Set A}
    (hC : ∀ j, MeasurableSet (C j)) (hd : Pairwise (Disjoint on C))
    (hc : ∀ᵐ t ∂μ, t ∈ ⋃ j, C j) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ j, (μ.restrict (C j)).real univ ≤ δ)
    {b : A → ℝ} (hb : Integrable b μ) (hb₀ : ∀ᵐ t ∂μ, 0 ≤ b t)
    (u : Lp Y p μ) (hu : ∀ j, ∀ᵐ t ∂μ.restrict (C j), ‖u t‖ ≤ ∫ r in C j, b r ∂μ) :
    ‖u‖ ≤ δ ^ (1 / p.toReal) * ∫ r, b r ∂μ := by
  let := Fintype.ofFinite I
  let ν (j : I) := μ.restrict (C j)
  let N (j : I) := ∫ r, b r ∂ν j
  let B := ∫ r, b r ∂μ
  have hB : 0 ≤ B := integral_nonneg_of_ae hb₀
  have hN (j : I) : 0 ≤ N j := integral_nonneg_of_ae (ae_restrict_of_ae hb₀)
  have hNB (j : I) : N j ≤ B := setIntegral_le_integral hb hb₀
  have hsum : ∑ j, N j = B := by
    rw [← integral_iUnion_fintype hC hd (fun j => hb.restrict (s := C j)),
      Measure.restrict_eq_self_of_ae_mem hc]
  have hp₀ : p ≠ 0 := ((zero_lt_one : (0 : ℝ≥0∞) < 1).trans_le Fact.out).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hr' : 0 < p.toReal := zero_lt_one.trans_le hr
  have e (x : ℝ) (hx : 0 ≤ x) : x ^ p.toReal = x * x ^ (p.toReal - 1) := by
    have he := Real.rpow_add_of_nonneg hx zero_le_one (sub_nonneg.mpr hr)
    simpa only [add_sub_cancel, Real.rpow_one] using he
  have hlocal (j : I) :
      (∫ t, ‖u t‖ ^ p.toReal ∂ν j) ≤ δ * (N j * B ^ (p.toReal - 1)) := by
    calc
      _ ≤ ∫ _, N j ^ p.toReal ∂ν j := by
        apply integral_mono_ae ((Lp.memLp u).integrable_norm_rpow hp₀ hp).restrict
          (integrable_const _)
        exact (hu j).mono fun _ ht => Real.rpow_le_rpow (norm_nonneg _) ht hr'.le
      _ = (ν j).real univ * N j ^ p.toReal := by rw [integral_const, smul_eq_mul]
      _ ≤ δ * (N j * B ^ (p.toReal - 1)) := by
        rw [e (N j) (hN j)]
        exact mul_le_mul (hm j) (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hN j) (hNB j) (sub_nonneg.mpr hr)) (hN j))
          (mul_nonneg (hN j) (Real.rpow_nonneg (hN j) _)) hδ
  apply (Real.rpow_le_rpow_iff (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hδ _) hB) hr').mp
  have hs : (∫ t, ‖u t‖ ^ p.toReal ∂μ) = ∑ j, ∫ t, ‖u t‖ ^ p.toReal ∂ν j := by
    have H := integral_iUnion_fintype hC hd
      (fun j => ((Lp.memLp u).integrable_norm_rpow hp₀ hp).restrict (s := C j))
    exact (congrArg (fun ν' : Measure A => ∫ t, ‖u t‖ ^ p.toReal ∂ν')
      (Measure.restrict_eq_self_of_ae_mem hc)).symm.trans H
  rw [Real.mul_rpow (Real.rpow_nonneg hδ _) hB, ← Real.rpow_mul hδ,
    one_div_mul_cancel hr'.ne', Real.rpow_one, norm_Lp_rpow_eq_integral hp u, hs]
  calc
    _ ≤ ∑ j, δ * (N j * B ^ (p.toReal - 1)) := Finset.sum_le_sum fun j _ => hlocal j
    _ = δ * (B * B ^ (p.toReal - 1)) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, hsum]
    _ = δ * B ^ p.toReal := by rw [← e B hB]

end

end AubinLionsSimon
