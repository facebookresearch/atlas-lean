/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Gaussian.PosDef
public import MathlibExt.LinearAlgebra.Matrix.PosDef.InhomogeneousMinimum
public import MathlibExt.LinearAlgebra.Matrix.PosDef.PeriodizedGaussian

/-!
# Monotonicity and mean logarithm of the periodized Gaussian

Let `Y` be a real symmetric positive definite `g × g` matrix, `ψ_Y` the distance to `ℤ^g` for the
norm `‖x‖_Y = √(ᵗx Y x)` (`Matrix.PosDef.intLatticeDist`), `f_Y` the periodized Gaussian
(`Matrix.PosDef.periodizedGaussian`) and `F = [0, 1]^g` with Lebesgue measure. This module proves
`Matrix.PosDef.periodizedGaussian_antitoneOn_and_integral_log_le`:

* for every `x`, `t ↦ f_Y(t; x) exp(π t ψ_Y(x)²)` is nonincreasing on `t > 0`, being
  `√(det Y)` times a sum of nonincreasing exponentials `exp(-π t (‖x - m‖_Y² - ψ_Y(x)²))`;
* for every `t > 0`, `∫_F log f_Y(t; x) dx ≤ -(g/2) log t`.

For the second part, `log y ≤ log A + y/A - 1` with `A = t^(-g/2)` replaces Jensen's inequality,
and the integral of `f_Y(t; ·)` over `F` is bounded by unfolding the sum over `ℤ^g` into the
Gaussian integral over `ℝ^g` (`Matrix.PosDef.integral_exp_neg_two_pi_dotProduct_mulVec`).

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, §2, Lemme 2.3
and its proof, pp. 3–4.
-/

public section

open Matrix MeasureTheory

namespace Matrix

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

namespace PosDef

-- The first part: monotonicity in `t`.

private theorem quad_nonneg (hY : Y.PosDef) (v : Fin g → ℝ) : 0 ≤ v ⬝ᵥ Y *ᵥ v := by
  simpa using hY.posSemidef.dotProduct_mulVec_nonneg v

private theorem sq_intLatticeDist_le (hY : Y.PosDef) (x : Fin g → ℝ) (m : Fin g → ℤ) :
    hY.intLatticeDist x ^ 2 ≤ (x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m) :=
  (Real.le_sqrt (hY.intLatticeDist_nonneg x) (quad_nonneg hY _)).mp (hY.intLatticeDist_le x m)

private theorem periodizedGaussian_mul_exp_eq (hY : Y.PosDef) (t : ℝ) (x : Fin g → ℝ) :
    hY.periodizedGaussian t x * Real.exp (Real.pi * t * hY.intLatticeDist x ^ 2) =
      √Y.det * ∑' m : Fin g → ℤ, Real.exp (-Real.pi * t *
        ((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m) - hY.intLatticeDist x ^ 2)) := by
  rw [periodizedGaussian, mul_assoc, ← tsum_mul_right]
  congr 1
  refine tsum_congr fun m => ?_
  rw [← Real.exp_add]
  congr 1
  ring

private theorem antitoneOn_periodizedGaussian_mul_exp (hY : Y.PosDef) (x : Fin g → ℝ) :
    AntitoneOn
      (fun t => hY.periodizedGaussian t x * Real.exp (Real.pi * t * hY.intLatticeDist x ^ 2))
      (Set.Ioi 0) := by
  intro s hs t ht hst
  dsimp only
  rw [periodizedGaussian_mul_exp_eq, periodizedGaussian_mul_exp_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hsum : ∀ u : ℝ, 0 < u → Summable fun m : Fin g → ℤ => Real.exp (-Real.pi * u *
      ((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m) - hY.intLatticeDist x ^ 2)) :=
    fun u hu => ((hY.summable_periodizedGaussian hu x).mul_right
      (Real.exp (Real.pi * u * hY.intLatticeDist x ^ 2))).congr fun m => by
        rw [← Real.exp_add]
        congr 1
        ring
  refine Summable.tsum_le_tsum (fun m => Real.exp_le_exp.mpr ?_) (hsum t ht) (hsum s hs)
  have hd := sub_nonneg.mpr (sq_intLatticeDist_le hY x m)
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hst)) hd]

-- The second part: the mean logarithm over `F = [0, 1]^g`.

private theorem continuous_term (t : ℝ) (m : Fin g → ℤ) :
    Continuous fun x : Fin g → ℝ =>
      Real.exp (-Real.pi * t * ((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m))) := by
  have h : Continuous fun x : Fin g → ℝ => x - Int.cast ∘ m := continuous_id.sub continuous_const
  exact Real.continuous_exp.comp
    (continuous_const.mul (h.dotProduct (continuous_const.matrix_mulVec h)))

-- On `F = [0, 1]^g`, the terms of the series are bounded by those of a convergent Gaussian series,
-- so `f_Y(t; ·)` is continuous on `F` for `t > 0`.
theorem continuousOn_periodizedGaussian (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (hY.periodizedGaussian t) (Set.Icc 0 1) := by
  obtain ⟨c, hc, hcY⟩ := Javanpeykar.PosDef.exists_pos_mul_sum_sq_le hY
  have hu := (Javanpeykar.summable_exp_neg_sum_mul_add_sq (a := fun _ => Real.pi * t * c / 2)
    (fun _ => by positivity) (0 : Fin g → ℝ)).mul_left (Real.exp (Real.pi * t * c * g))
  refine continuousOn_const.mul (continuousOn_tsum (fun m => (continuous_term t m).continuousOn)
    hu fun m x hx => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  simp only [Pi.zero_apply, add_zero]
  have hq := hcY (x - Int.cast ∘ m)
  have hsq : ∑ i, ((m i : ℝ) ^ 2 / 2 - 1) ≤ ∑ i, (x - (Int.cast ∘ m : Fin g → ℝ)) i ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ x i := hx.1 i
    have h1 : x i ≤ 1 := hx.2 i
    simp only [Pi.sub_apply, Function.comp_apply]
    nlinarith [sq_nonneg (2 * x i - m i)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.sum_div] at hsq
  rw [← Finset.mul_sum]
  have hpc : 0 < Real.pi * t * c := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]

-- `∫_{ℝ^g} exp(-π t ‖v‖_Y²) dv = (tᵍ det Y)^(-1/2)`.
private theorem integral_gaussian (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) :
    ∫ v : Fin g → ℝ, Real.exp (-Real.pi * t * (v ⬝ᵥ Y *ᵥ v)) =
      ((t ^ g * Y.det) ^ (1 / 2 : ℝ))⁻¹ := by
  have h := Matrix.PosDef.integral_exp_neg_two_pi_dotProduct_mulVec (hY.smul (half_pos ht))
  rw [smul_smul, show (2 : ℝ) * (t / 2) = t by ring, det_smul, Fintype.card_fin] at h
  rw [← h]
  congr 1
  ext v
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring_nf

private theorem sqrt_det_mul_inv (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) :
    √Y.det * ((t ^ g * Y.det) ^ (1 / 2 : ℝ))⁻¹ = t ^ (-(g : ℝ) / 2) := by
  have hd := hY.det_pos
  rw [Real.mul_rpow (by positivity) hd.le, ← Real.sqrt_eq_rpow Y.det, ← Real.rpow_natCast,
    ← Real.rpow_mul ht.le, mul_inv, ← mul_assoc, mul_comm √Y.det, mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hd).ne', mul_one, ← Real.rpow_neg ht.le]
  congr 1
  ring

-- The translates `[0, 1)^g - m`, `m ∈ ℤ^g`, are pairwise disjoint.
private theorem pairwise_disjoint_translates :
    Pairwise (Function.onFun Disjoint fun m : Fin g → ℤ =>
      (fun x : Fin g → ℝ => x - Int.cast ∘ m) '' Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  rintro y ⟨x, hx, rfl⟩ ⟨x', hx', hxy⟩
  apply hmn
  funext i
  have hxi : x i ∈ Set.Ico (0 : ℝ) 1 := hx i (Set.mem_univ i)
  have hxi' : x' i ∈ Set.Ico (0 : ℝ) 1 := hx' i (Set.mem_univ i)
  have e : x' i = x i + ((n i - m i : ℤ) : ℝ) := by
    have := congrFun hxy i
    simp only [Pi.sub_apply, Function.comp_apply] at this
    push_cast
    linarith
  have hf := Int.floor_add_intCast (x i) (n i - m i)
  rw [← e, Int.floor_eq_zero_iff.mpr hxi', Int.floor_eq_zero_iff.mpr hxi] at hf
  omega

-- `∫_F f_Y(t; x) dx ≤ t^(-g/2)`, by unfolding the sum over `ℤ^g` into the Gaussian integral.
private theorem integral_periodizedGaussian_le (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) :
    ∫ x in Set.Icc (0 : Fin g → ℝ) 1, hY.periodizedGaussian t x ≤ t ^ (-(g : ℝ) / 2) := by
  set h : (Fin g → ℝ) → ℝ := fun v => Real.exp (-Real.pi * t * (v ⬝ᵥ Y *ᵥ v)) with hh
  have hhc : Continuous h := by
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))
  have hint := integral_gaussian hY ht
  have hhi : Integrable h := Integrable.of_integral_ne_zero (by
    rw [hint]
    exact inv_ne_zero (Real.rpow_pos_of_pos (by have := hY.det_pos; positivity) _).ne')
  set P : Set (Fin g → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1 with hP
  have hPm : MeasurableSet P := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hPF : P =ᵐ[volume] Set.Icc (0 : Fin g → ℝ) 1 := Measure.univ_pi_Ico_ae_eq_Icc
  set S : (Fin g → ℤ) → Set (Fin g → ℝ) := fun m => (fun x => x - Int.cast ∘ m) '' P with hS
  have hemb : ∀ m : Fin g → ℤ, MeasurableEmbedding fun x : Fin g → ℝ => x - Int.cast ∘ m :=
    fun m => (MeasurableEquiv.subRight (Int.cast ∘ m : Fin g → ℝ)).measurableEmbedding
  have hSm : ∀ m, MeasurableSet (S m) := fun m => (hemb m).measurableSet_image.mpr hPm
  have hterm : ∀ m : Fin g → ℤ, ∫⁻ x in P, ENNReal.ofReal (h (x - Int.cast ∘ m)) =
      ∫⁻ y in S m, ENNReal.ofReal (h y) := fun m =>
    (measurePreserving_sub_right volume (Int.cast ∘ m : Fin g → ℝ)).setLIntegral_comp_emb
      (hemb m) (fun y => ENNReal.ofReal (h y)) P
  have hlin : ∫⁻ x in Set.Icc (0 : Fin g → ℝ) 1, ENNReal.ofReal (hY.periodizedGaussian t x) ≤
      ENNReal.ofReal (√Y.det * ∫ v, h v) := by
    rw [← setLIntegral_congr hPF]
    have hpt : ∀ x : Fin g → ℝ, ENNReal.ofReal (hY.periodizedGaussian t x) =
        ENNReal.ofReal √Y.det * ∑' m : Fin g → ℤ, ENNReal.ofReal (h (x - Int.cast ∘ m)) := by
      intro x
      rw [periodizedGaussian, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
          (hY.summable_periodizedGaussian ht x)]
    simp_rw [hpt]
    have hmeas : ∀ m : Fin g → ℤ, Measurable fun x : Fin g → ℝ =>
        ENNReal.ofReal (h (x - Int.cast ∘ m)) := fun m =>
      ENNReal.measurable_ofReal.comp
        (hhc.comp (continuous_id.sub continuous_const)).measurable
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum fun m => (hmeas m).aemeasurable, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hhi (Filter.Eventually.of_forall fun _ =>
        (Real.exp_pos _).le)]
    gcongr
    simp_rw [hterm]
    rw [← lintegral_iUnion hSm pairwise_disjoint_translates]
    exact setLIntegral_le_lintegral _ _
  have hnn : 0 ≤ √Y.det * ∫ v, h v := mul_nonneg (Real.sqrt_nonneg _)
    (integral_nonneg fun _ => (Real.exp_pos _).le)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => (hY.periodizedGaussian_pos ht x).le)
    ((continuousOn_periodizedGaussian hY ht).aestronglyMeasurable measurableSet_Icc)]
  calc _ ≤ (ENNReal.ofReal (√Y.det * ∫ v, h v)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    _ = t ^ (-(g : ℝ) / 2) := by
        rw [ENNReal.toReal_ofReal hnn, hint, sqrt_det_mul_inv hY ht]

-- `∫_F log f_Y(t; x) dx ≤ -(g/2) log t`, from `log y ≤ log A + y/A - 1` with `A = t^(-g/2)`.
private theorem setIntegral_log_periodizedGaussian_le (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) :
    ∫ x in Set.Icc (0 : Fin g → ℝ) 1, Real.log (hY.periodizedGaussian t x) ≤
      -(g : ℝ) / 2 * Real.log t := by
  set A := t ^ (-(g : ℝ) / 2) with hAdef
  have hA : 0 < A := Real.rpow_pos_of_pos ht _
  have hcont := continuousOn_periodizedGaussian hY ht
  have hK : IsCompact (Set.Icc (0 : Fin g → ℝ) 1) := isCompact_Icc
  have hfi : IntegrableOn (hY.periodizedGaussian t) (Set.Icc 0 1) :=
    hcont.integrableOn_compact hK
  have hli : IntegrableOn (fun x => Real.log (hY.periodizedGaussian t x)) (Set.Icc 0 1) :=
    (hcont.log fun x _ => (hY.periodizedGaussian_pos ht x).ne').integrableOn_compact hK
  have hci : IntegrableOn (fun _ : Fin g → ℝ => Real.log A - 1) (Set.Icc 0 1) :=
    continuousOn_const.integrableOn_compact hK
  have hvol : volume.real (Set.Icc (0 : Fin g → ℝ) 1) = 1 := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal zero_le_one]
    simp
  have hpt : ∀ x ∈ Set.Icc (0 : Fin g → ℝ) 1,
      Real.log (hY.periodizedGaussian t x) ≤ (Real.log A - 1) + hY.periodizedGaussian t x / A := by
    intro x _
    have hfx := hY.periodizedGaussian_pos ht x
    have h := Real.log_le_sub_one_of_pos (div_pos hfx hA)
    rw [Real.log_div hfx.ne' hA.ne'] at h
    linarith
  calc ∫ x in Set.Icc (0 : Fin g → ℝ) 1, Real.log (hY.periodizedGaussian t x)
      ≤ ∫ x in Set.Icc (0 : Fin g → ℝ) 1, ((Real.log A - 1) + hY.periodizedGaussian t x / A) :=
        setIntegral_mono_on hli (hci.add (hfi.div_const A)) measurableSet_Icc hpt
    _ = (Real.log A - 1) + (∫ x in Set.Icc (0 : Fin g → ℝ) 1, hY.periodizedGaussian t x) / A := by
        rw [integral_add hci (hfi.div_const A), setIntegral_const, hvol, one_smul, integral_div]
    _ ≤ (Real.log A - 1) + A / A := by
        gcongr
        exact integral_periodizedGaussian_le hY ht
    _ = Real.log A := by
        rw [div_self hA.ne']
        ring
    _ = -(g : ℝ) / 2 * Real.log t := Real.log_rpow ht _

/-- **Monotonicity and mean logarithm of the periodized Gaussian.** Let `Y` be a real positive
definite `g × g` matrix, `ψ_Y` the distance to `ℤ^g` for the norm `‖x‖_Y = √(ᵗx Y x)`
(`Matrix.PosDef.intLatticeDist`), `f_Y` the periodized Gaussian
(`Matrix.PosDef.periodizedGaussian`), and `F = [0, 1]^g` with Lebesgue measure.

1. For every `x ∈ ℝ^g`, the function `t ↦ f_Y(t; x) exp(π t ψ_Y(x)²)` is nonincreasing on
   `t > 0`.
2. For every `t > 0`, `∫_F log f_Y(t; x) dx ≤ -(g/2) log t`.

The source has `g ≥ 1`; that is not needed here.

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, §2, Lemme 2.3
(α) and (β) and its proof, pp. 3–4. -/
theorem periodizedGaussian_antitoneOn_and_integral_log_le (hY : Y.PosDef) :
    (∀ x : Fin g → ℝ, AntitoneOn
      (fun t => hY.periodizedGaussian t x * Real.exp (Real.pi * t * hY.intLatticeDist x ^ 2))
      (Set.Ioi 0)) ∧
    ∀ t : ℝ, 0 < t →
      ∫ x in Set.Icc (0 : Fin g → ℝ) 1, Real.log (hY.periodizedGaussian t x) ≤
        -(g : ℝ) / 2 * Real.log t :=
  ⟨antitoneOn_periodizedGaussian_mul_exp hY, fun _ ht =>
    setIntegral_log_periodizedGaussian_le hY ht⟩

end PosDef

end Matrix
