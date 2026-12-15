/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Probability.StrongLaw


/-!
# Consistency of the spike-triggered average

This module defines spherical and elliptical laws, the uncentered second-moment matrix, and
the spike-triggered average, and proves its almost-sure limit for elliptical stimuli.

Sources: L. Paninski, "Convergence properties of three spike-triggered analysis techniques",
Network: Comput. Neural Syst. 14 (2003) 437–464, Theorem 1 and Appendix A.1.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.SpikeTriggeredAverageWanted

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset Function

variable {n : ℕ}

/-- A law `ν` on `ℝⁿ` is **spherically symmetric** if `O x` has law `ν` for every orthogonal
matrix `O`. -/
def IsSpherical (ν : Measure (Fin n → ℝ)) : Prop :=
  ∀ O ∈ Matrix.orthogonalGroup (Fin n) ℝ, ν.map (fun x => O *ᵥ x) = ν

/-- A law `ν` on `ℝⁿ` is **elliptically symmetric** if `ν` is the image of a spherically
symmetric law under an invertible matrix `A`. -/
def IsElliptical (ν : Measure (Fin n → ℝ)) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℝ, IsUnit A.det ∧ ∃ ρ : Measure (Fin n → ℝ), IsSpherical ρ ∧
    ν = ρ.map (fun z => A *ᵥ z)

/-- **Uncentered second-moment matrix**: `Σ_ij = ∫ x_i x_j dν` for a measure `ν` on `ℝⁿ`. For a
centered probability law (`∫ x_i dν = 0`) with finite second moments, this agrees with the
covariance matrix of `ν` (on uncentered laws such as a point mass at `1`, it differs from
covariance). -/
noncomputable def covMatrix (ν : Measure (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x, x i * x j ∂ν

/-- **Spike-triggered average.** The response-weighted average
`(∑_{i<N} y_i)⁻¹ ∑_{i<N} y_i x_i` of the first `N` stimuli. It is `0` when
`∑_{i<N} y_i = 0` (for nonnegative responses, when none of the first `N` pairs has a spike), by
the convention `0⁻¹ = 0`. -/
noncomputable def spikeTriggeredAverage {Ω : Type*} (Z : ℕ → Ω → (Fin n → ℝ) × ℝ) (N : ℕ)
    (ω : Ω) : Fin n → ℝ :=
  (∑ i ∈ range N, (Z i ω).2)⁻¹ • ∑ i ∈ range N, (Z i ω).2 • (Z i ω).1

private lemma response_weighted_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → (Fin n → ℝ) × ℝ)
    (hmeas : ∀ i, Measurable (Z i)) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on Z))
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hy : ∀ ω, 0 ≤ (Z 0 ω).2) (hyint : Integrable (fun ω => (Z 0 ω).2) P)
    (hyx : Integrable (fun ω => (Z 0 ω).2 * ‖(Z 0 ω).1‖) P)
    (hpos : 0 < ∫ ω, (Z 0 ω).2 ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun N => spikeTriggeredAverage Z N ω) atTop
      (𝓝 ((∫ ω, (Z 0 ω).2 ∂P)⁻¹ • ∫ ω, (Z 0 ω).2 • (Z 0 ω).1 ∂P)) := by
  let f : ((Fin n → ℝ) × ℝ) → (Fin n → ℝ) := fun z => z.2 • z.1
  have hf : Measurable f := measurable_snd.smul measurable_fst
  have hint : Integrable (fun ω => f (Z 0 ω)) P := by
    apply hyx.mono' ((hf.comp (hmeas 0)).aestronglyMeasurable)
    exact ae_of_all P fun ω => by simp [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hy ω)]
  have hnum := strong_law_ae (fun i ω => f (Z i ω)) hint
    (fun i j hij => (hindep hij).comp hf hf) (fun i => (hident i).comp hf)
  have hden := strong_law_ae (fun i ω => (Z i ω).2) hyint
    (fun i j hij => (hindep hij).comp measurable_snd measurable_snd)
    (fun i => (hident i).comp measurable_snd)
  filter_upwards [hnum, hden] with ω hn hd
  have h := (hd.inv₀ hpos.ne').smul hn
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  dsimp [spikeTriggeredAverage, f]
  simp [_root_.mul_inv_rev, smul_smul, hN']

private lemma weighted_laws_equal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → (Fin n → ℝ)) (y b : Ω → ℝ)
    (hX : Measurable X) (hy : Measurable y) (hb : Measurable b)
    (hy0 : ∀ ω, 0 ≤ y ω) (hb0 : ∀ ω, 0 ≤ b ω)
    (hyint : Integrable y P) (hbint : Integrable b P)
    (hLN : ∀ φ : (Fin n → ℝ) → ℝ, Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) →
      ∫ ω, y ω * φ (X ω) ∂P = ∫ ω, b ω * φ (X ω) ∂P) :
    (P.withDensity (fun ω => ENNReal.ofReal (y ω))).map X =
      (P.withDensity (fun ω => ENNReal.ofReal (b ω))).map X := by
  have : IsFiniteMeasure (P.withDensity (fun ω => ENNReal.ofReal (y ω))) :=
    isFiniteMeasure_withDensity
      ((lintegral_ofReal_ne_top_iff_integrable hyint.1 (ae_of_all P hy0)).2 hyint)
  have : IsFiniteMeasure (P.withDensity (fun ω => ENNReal.ofReal (b ω))) :=
    isFiniteMeasure_withDensity
      ((lintegral_ofReal_ne_top_iff_integrable hbint.1 (ae_of_all P hb0)).2 hbint)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [integral_map hX.aemeasurable φ.continuous.aestronglyMeasurable,
    integral_map hX.aemeasurable φ.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (hy.ennreal_ofReal)
      (ae_of_all P fun ω => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (hb.ennreal_ofReal)
      (ae_of_all P fun ω => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hy0 _), ENNReal.toReal_ofReal (hb0 _), smul_eq_mul]
  exact hLN φ φ.continuous.measurable
    ⟨‖φ‖, fun x => by simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm x⟩

private lemma weighted_first_moments_equal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → (Fin n → ℝ)) (y b : Ω → ℝ)
    (hX : Measurable X) (hy : Measurable y) (hb : Measurable b)
    (hy0 : ∀ ω, 0 ≤ y ω) (hb0 : ∀ ω, 0 ≤ b ω)
    (hyint : Integrable y P) (hbint : Integrable b P)
    (hyX : Integrable (fun ω => y ω • X ω) P)
    (hLN : ∀ φ : (Fin n → ℝ) → ℝ, Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) →
      ∫ ω, y ω * φ (X ω) ∂P = ∫ ω, b ω * φ (X ω) ∂P) :
    Integrable (fun ω => b ω • X ω) P ∧
      ∫ ω, y ω • X ω ∂P = ∫ ω, b ω • X ω ∂P := by
  have h := weighted_laws_equal P X y b hX hy hb hy0 hb0 hyint hbint hLN
  have hidy : Integrable (fun x : Fin n → ℝ => x)
      ((P.withDensity (fun ω => ENNReal.ofReal (y ω))).map X) := by
    rw [integrable_map_measure
      (measurable_id' : Measurable (fun x : Fin n → ℝ => x)).aestronglyMeasurable
      hX.aemeasurable]
    change Integrable X _
    rw [integrable_withDensity_iff_integrable_smul' (hy.ennreal_ofReal)
      (ae_of_all P fun ω => ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (hy0 _)] using hyX
  have hidb : Integrable (fun x : Fin n → ℝ => x)
      ((P.withDensity (fun ω => ENNReal.ofReal (b ω))).map X) := h ▸ hidy
  have hbX : Integrable (fun ω => b ω • X ω) P := by
    rw [integrable_map_measure
      (measurable_id' : Measurable (fun x : Fin n → ℝ => x)).aestronglyMeasurable
      hX.aemeasurable] at hidb
    change Integrable X _ at hidb
    rw [integrable_withDensity_iff_integrable_smul' (hb.ennreal_ofReal)
      (ae_of_all P fun ω => ENNReal.ofReal_lt_top)] at hidb
    simpa [ENNReal.toReal_ofReal (hb0 _)] using hidb
  refine ⟨hbX, ?_⟩
  have heq := congrArg (fun μ => ∫ x, x ∂μ) h
  rw [integral_map hX.aemeasurable
      (measurable_id' : Measurable (fun x : Fin n → ℝ => x)).aestronglyMeasurable,
    integral_map hX.aemeasurable
      (measurable_id' : Measurable (fun x : Fin n → ℝ => x)).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (hy.ennreal_ofReal)
      (ae_of_all P fun ω => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (hb.ennreal_ofReal)
      (ae_of_all P fun ω => ENNReal.ofReal_lt_top)] at heq
  simpa [ENNReal.toReal_ofReal (hy0 _), ENNReal.toReal_ofReal (hb0 _)] using heq

open scoped Classical in
private lemma elliptical_reflection (ν : Measure (Fin n → ℝ)) (hell : IsElliptical ν)
    (k : Fin n → ℝ) :
    ∃ (T : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (d : Fin n → ℝ),
      ν.map T = ν ∧ (∀ x, k ⬝ᵥ T x = k ⬝ᵥ x) ∧
      (∀ v, T v = v → ∃ a : ℝ, v = a • d) := by
  obtain ⟨A, hA, ρ, hρ, rfl⟩ := hell
  let e := (A.toLinearEquiv (Pi.basisFun ℝ (Fin n)) hA).toContinuousLinearEquiv
  let c := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let q := c.symm (Aᵀ *ᵥ k)
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {q}
  let R := K.reflection
  let O := R.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hO : O ∈ orthogonalGroup (Fin n) ℝ := R.toMatrix_mem_unitaryGroup _ _
  have hrepr (v : EuclideanSpace ℝ (Fin n)) :
      ⇑((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr v) = c v := by
    ext i
    simp [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, c]
  have hact (x : Fin n → ℝ) : O *ᵥ x = c (R (c.symm x)) := by
    have h := R.toLinearMap.toMatrix_mulVec_repr
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (c.symm x)
    simpa only [hrepr, c.apply_symm_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, O] using h
  have he (x : Fin n → ℝ) : e x = A *ᵥ x := by
    simp [e, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
  have hq : R q = q := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_span_singleton_self q)
  have hinner (x : Fin n → ℝ) : k ⬝ᵥ e x = inner ℝ q (c.symm x) := by
    rw [he]
    change k ⬝ᵥ A *ᵥ x = x ⬝ᵥ (Aᵀ *ᵥ k)
    exact (dotProduct_transpose_mulVec A x k).symm
  let T := e.symm.trans (c.symm.trans (R.toContinuousLinearEquiv.trans (c.trans e)))
  refine ⟨T, e (c q), ?_, ?_, ?_⟩
  · have hm : Measurable (fun x => A *ᵥ x) := by simpa only [← he] using e.continuous.measurable
    rw [Measure.map_map T.continuous.measurable hm]
    change ρ.map (fun x => T (A *ᵥ x)) = ρ.map (fun x => A *ᵥ x)
    have hc : (fun x => T (A *ᵥ x)) = (fun x => A *ᵥ (O *ᵥ x)) := by
      ext x
      simp [T, ← he, ← hact]
    have hmO : Measurable (fun x => O *ᵥ x) :=
      (continuous_const.matrix_mulVec continuous_id).measurable
    rw [hc]
    change ρ.map ((fun x => A *ᵥ x) ∘ (fun x => O *ᵥ x)) = ρ.map (fun x => A *ᵥ x)
    rw [← Measure.map_map hm hmO]
    rw [hρ O hO]
  · intro x
    obtain ⟨z, rfl⟩ := e.surjective x
    simp only [T, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [hinner, c.symm_apply_apply]
    change inner ℝ q (R (c.symm z)) = k ⬝ᵥ e z
    rw [← hq, R.inner_map_map, ← hinner]
  · intro v hv
    have hf : R (c.symm (e.symm v)) = c.symm (e.symm v) := by
      apply (c.trans e).injective
      simpa [T] using hv
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.reflection_eq_self_iff _).mp hf)
    refine ⟨a, ?_⟩
    have h := congrArg (fun x => e (c x)) ha
    simpa using h.symm

private lemma covariance_moment (ν : Measure (Fin n → ℝ))
    (hsq : ∀ i j, Integrable (fun x => x i * x j) ν) (k : Fin n → ℝ) :
    Integrable (fun x => (k ⬝ᵥ x) • x) ν ∧
      covMatrix ν *ᵥ k = ∫ x, (k ⬝ᵥ x) • x ∂ν := by
  have hi (i : Fin n) : Integrable (fun x => (k ⬝ᵥ x) * x i) ν := by
    simp only [dotProduct, Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ => by
      simpa only [mul_assoc] using (hsq j i).const_mul (k j)
  have hiv (i : Fin n) : Integrable (fun x => ((k ⬝ᵥ x) • x) i) ν := by
    simpa only [Pi.smul_apply, smul_eq_mul] using hi i
  refine ⟨Integrable.of_eval hiv, ?_⟩
  ext i
  rw [eval_integral hiv]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, covMatrix, Matrix.of_apply,
    Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => by
    simpa only [mul_assoc] using (hsq j i).const_mul (k j)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_assoc]
  rw [integral_const_mul, mul_comm (k j)]
  congr 1
  exact integral_congr_ae (ae_of_all ν fun x => mul_comm (x i) (x j))

private lemma invariant_weighted_moment (ν : Measure (Fin n → ℝ))
    (T : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (hT : ν.map T = ν)
    (k : Fin n → ℝ) (hk : ∀ x, k ⬝ᵥ T x = k ⬝ᵥ x)
    (f : ℝ → ℝ) (hf : Measurable f) :
    T (∫ x, f (k ⬝ᵥ x) • x ∂ν) = ∫ x, f (k ⬝ᵥ x) • x ∂ν := by
  have hm : Measurable (fun x : Fin n → ℝ => f (k ⬝ᵥ x) • x) :=
    (hf.comp (continuous_const.dotProduct continuous_id).measurable).smul
      (measurable_id' : Measurable (fun x : Fin n → ℝ => x))
  calc
    T (∫ x, f (k ⬝ᵥ x) • x ∂ν) = ∫ x, f (k ⬝ᵥ x) • T x ∂ν := by
      simpa only [map_smul] using (T.integral_comp_comm (fun x => f (k ⬝ᵥ x) • x)).symm
    _ = ∫ x, f (k ⬝ᵥ x) • x ∂ν.map T := by
      rw [integral_map T.continuous.measurable.aemeasurable hm.aestronglyMeasurable]
      simp only [hk]
    _ = ∫ x, f (k ⬝ᵥ x) • x ∂ν := by rw [hT]

private lemma elliptical_population_moment (ν : Measure (Fin n → ℝ))
    (hell : IsElliptical ν) (hsq : ∀ i j, Integrable (fun x => x i * x j) ν)
    (k : Fin n → ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (hint : Integrable (fun x => g (k ⬝ᵥ x) • x) ν)
    (hkSk : 0 < k ⬝ᵥ covMatrix ν *ᵥ k)
    (hgain : ∫ x, g (k ⬝ᵥ x) * (k ⬝ᵥ x) ∂ν ≠ 0) :
    (∫ x, g (k ⬝ᵥ x) * (k ⬝ᵥ x) ∂ν) / (k ⬝ᵥ covMatrix ν *ᵥ k) ≠ 0 ∧
    ∫ x, g (k ⬝ᵥ x) • x ∂ν =
      ((∫ x, g (k ⬝ᵥ x) * (k ⬝ᵥ x) ∂ν) / (k ⬝ᵥ covMatrix ν *ᵥ k)) •
        (covMatrix ν *ᵥ k) := by
  refine ⟨div_ne_zero hgain hkSk.ne', ?_⟩
  obtain ⟨T, d, hT, hk, hline⟩ := elliptical_reflection ν hell k
  obtain ⟨a, ha⟩ := hline _ (invariant_weighted_moment ν T hT k hk g hg)
  have hcov := (covariance_moment ν hsq k).2
  have hfixed : T (covMatrix ν *ᵥ k) = covMatrix ν *ᵥ k := by
    rw [hcov]
    exact invariant_weighted_moment ν T hT k hk id measurable_id
  obtain ⟨b, hb⟩ := hline _ hfixed
  have hbk : b * (k ⬝ᵥ d) ≠ 0 := by
    simpa only [hb, dotProduct_smul, smul_eq_mul] using hkSk.ne'
  have hgain : k ⬝ᵥ (∫ x, g (k ⬝ᵥ x) • x ∂ν) =
      ∫ x, g (k ⬝ᵥ x) * (k ⬝ᵥ x) ∂ν := by
    let L := (dotProductBilin ℝ ℝ k).toContinuousLinearMap
    have h := L.integral_comp_comm hint
    change (∫ x, k ⬝ᵥ (g (k ⬝ᵥ x) • x) ∂ν) =
      k ⬝ᵥ (∫ x, g (k ⬝ᵥ x) • x ∂ν) at h
    simpa only [dotProduct_smul, smul_eq_mul] using h.symm
  rw [← hgain, ha, hb, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    smul_smul]
  congr 1
  field_simp [mul_ne_zero_iff.mp hbk |>.1, mul_ne_zero_iff.mp hbk |>.2]

/-- **Consistency of the spike-triggered average** (Paninski 2003). Let `P` be a probability
measure and `Z i = (x_i, y_i)` stimulus–response pairs that are pairwise independent and
identically distributed. Assume the stimulus law `ν` of `x_0` is elliptically symmetric with
finite second moments, `y_0 ≥ 0`, `y_0` and `y_0 ‖x_0‖` are integrable, and the LN model holds:
`E[y_0 φ(x_0)] = E[g(k · x_0) φ(x_0)]` for every bounded measurable `φ`, for a measurable
`g ≥ 0` with `g(k · x_0)` and `g(k · x_0) (k · x_0)` integrable, `E[g(k · x_0)] > 0`,
`kᵀ Σ k > 0`, and nonzero gain `E[g(k · x_0) (k · x_0)] ≠ 0`. Then almost surely
`STA_N → κ Σ k` with nonzero scalar
`κ = E[g(k · x_0) (k · x_0)] / (E[g(k · x_0)] · kᵀ Σ k) ≠ 0`. Since `ν` is elliptically symmetric
(`Σ = α A Aᵀ` with `A` invertible) and `kᵀ Σ k > 0` forces `α > 0`, `Σ` is invertible and
`Σ⁻¹ STA_N` converges almost surely to the nonzero multiple `κ k` of the filter `k`.

Source: L. Paninski, "Convergence properties of three spike-triggered analysis techniques",
Network: Comput. Neural Syst. 14 (2003) 437–464, Theorem 1. -/
public theorem tendsto_spikeTriggeredAverage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → (Fin n → ℝ) × ℝ)
    (hmeas : ∀ i, Measurable (Z i)) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on Z))
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hell : IsElliptical (P.map fun ω => (Z 0 ω).1))
    (hsq : ∀ i j, Integrable (fun ω => (Z 0 ω).1 i * (Z 0 ω).1 j) P)
    (hy : ∀ ω, 0 ≤ (Z 0 ω).2) (hyint : Integrable (fun ω => (Z 0 ω).2) P)
    (hyx : Integrable (fun ω => (Z 0 ω).2 * ‖(Z 0 ω).1‖) P)
    (k : Fin n → ℝ) (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ s, 0 ≤ g s)
    (hgint : Integrable (fun ω => g (k ⬝ᵥ (Z 0 ω).1)) P)
    (hgs : Integrable (fun ω => g (k ⬝ᵥ (Z 0 ω).1) * (k ⬝ᵥ (Z 0 ω).1)) P)
    (hLN : ∀ φ : (Fin n → ℝ) → ℝ, Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) →
      ∫ ω, (Z 0 ω).2 * φ (Z 0 ω).1 ∂P = ∫ ω, g (k ⬝ᵥ (Z 0 ω).1) * φ (Z 0 ω).1 ∂P)
    (hgpos : 0 < ∫ ω, g (k ⬝ᵥ (Z 0 ω).1) ∂P)
    (hkSk : 0 < k ⬝ᵥ covMatrix (P.map fun ω => (Z 0 ω).1) *ᵥ k)
    (hgain : ∫ ω, g (k ⬝ᵥ (Z 0 ω).1) * (k ⬝ᵥ (Z 0 ω).1) ∂P ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun N => spikeTriggeredAverage Z N ω) atTop
      (𝓝 (((∫ ω', g (k ⬝ᵥ (Z 0 ω').1) * (k ⬝ᵥ (Z 0 ω').1) ∂P) /
          ((∫ ω', g (k ⬝ᵥ (Z 0 ω').1) ∂P) *
            (k ⬝ᵥ covMatrix (P.map fun ω' => (Z 0 ω').1) *ᵥ k))) •
        (covMatrix (P.map fun ω' => (Z 0 ω').1) *ᵥ k))) := by
  have hX : Measurable (fun ω => (Z 0 ω).1) := (hmeas 0).fst
  have hY : Measurable (fun ω => (Z 0 ω).2) := (hmeas 0).snd
  have hdot : Measurable (fun x : Fin n → ℝ => k ⬝ᵥ x) :=
    (continuous_const.dotProduct continuous_id).measurable
  have hgm : Measurable (fun x : Fin n → ℝ => g (k ⬝ᵥ x) • x) :=
    (hg.comp hdot).smul measurable_id'
  have hyX : Integrable (fun ω => (Z 0 ω).2 • (Z 0 ω).1) P := by
    apply hyx.mono' ((hY.smul hX).aestronglyMeasurable)
    exact ae_of_all P fun ω => by
      simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hy ω)]
  obtain ⟨hgX, hmoment⟩ := weighted_first_moments_equal P (fun ω => (Z 0 ω).1)
    (fun ω => (Z 0 ω).2) (fun ω => g (k ⬝ᵥ (Z 0 ω).1)) hX hY
    (hg.comp (hdot.comp hX)) hy (fun ω => hg0 _) hyint hgint hyX hLN
  have hmean : ∫ ω, (Z 0 ω).2 ∂P = ∫ ω, g (k ⬝ᵥ (Z 0 ω).1) ∂P := by
    simpa only [mul_one] using
      hLN (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
  have hsqν (i j : Fin n) :
      Integrable (fun x => x i * x j) (P.map fun ω => (Z 0 ω).1) := by
    apply (integrable_map_measure
      ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable
      hX.aemeasurable).2
    exact hsq i j
  have hgXν : Integrable (fun x => g (k ⬝ᵥ x) • x)
      (P.map fun ω => (Z 0 ω).1) := by
    exact (integrable_map_measure hgm.aestronglyMeasurable hX.aemeasurable).2 hgX
  have hgsν : Integrable (fun x => g (k ⬝ᵥ x) * (k ⬝ᵥ x))
      (P.map fun ω => (Z 0 ω).1) := by
    exact (integrable_map_measure
      ((hg.comp hdot).mul hdot).aestronglyMeasurable hX.aemeasurable).2 hgs
  have hgainν : ∫ x, g (k ⬝ᵥ x) * (k ⬝ᵥ x) ∂(P.map fun ω => (Z 0 ω).1) ≠ 0 := by
    rwa [integral_map hX.aemeasurable hgsν.aestronglyMeasurable]
  have hpopulation := (elliptical_population_moment (P.map fun ω => (Z 0 ω).1)
    hell hsqν k g hg hgXν hkSk hgainν).2
  rw [integral_map hX.aemeasurable hgm.aestronglyMeasurable,
    integral_map hX.aemeasurable hgsν.aestronglyMeasurable] at hpopulation
  have hpos : 0 < ∫ ω, (Z 0 ω).2 ∂P := hmean.symm ▸ hgpos
  have hlimit := response_weighted_limit P Z hmeas hindep hident hy hyint hyx hpos
  have hcoeff (a b c : ℝ) : b⁻¹ * (a / c) = a / (b * c) := by
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  simpa only [hmean, hmoment, hpopulation, smul_smul, hcoeff] using hlimit

end WantedExt.Biology.Neuroscience.SpikeTriggeredAverageWanted
