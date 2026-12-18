/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DrugWindowTumorControl
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Well-posedness of the tumor-density state equation

The weak Dirichlet formulation of the tumor-density equation is the one in
Kovtanyuk, Kuttler, Koshel and Chebotarev, *Inverse extremal problem for an anti-tumor
therapy model*, arXiv:2407.08345 (2024), Lemma 2.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff Distributions RealInnerProductSpace
open Domains.Biology.CancerGenomics.DrugWindowConcentration
  Domains.Biology.CancerGenomics.DrugWindowTumorControl

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted

private theorem continuous_growth {n : ℕ} {M : Model n} (hM : M.Hypotheses) :
    Continuous M.d := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨L, hL⟩ := hM.lipschitzOnWith_d (|x| + 1)
  refine hL.continuousOn.continuousAt ?_
  exact Icc_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])

private theorem continuousOn_reaction {n : ℕ} {M : Model n} (hM : M.Hypotheses)
    {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 M.T))) :
    ContinuousOn (fun t => M.d (drugConcentration M.M₀ u t)) (Icc 0 M.T) := by
  have hu' : IntegrableOn u (Icc 0 M.T) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) M.T)) :=
      isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])
    exact hu.integrable (by norm_num)
  exact (continuous_growth hM).comp_continuousOn
    (continuousOn_drugConcentration hM.T_pos.le hu')

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Point (n : ℕ) := ℝ × Space n
private abbrev Graph (n : ℕ) (μ : Measure (Point n)) :=
  WithLp 2 (Lp ℝ 2 μ × Lp (Space n) 2 μ)

private noncomputable abbrev testSpatial {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    (φ : 𝓓(U, ℝ)) (p : Point n) : Space n :=
  (InnerProductSpace.toDual ℝ (Space n)).symm
    ((fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ (Space n)))

private theorem testSpatial_eq {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    (φ : 𝓓(U, ℝ)) (p : Point n) :
    testSpatial φ p = gradient (fun x => φ (p.1, x)) p.2 := by
  unfold testSpatial gradient
  congr 1
  let F : Space n → Point n := fun x => (p.1, x)
  have hF : HasFDerivAt F (ContinuousLinearMap.inr ℝ ℝ (Space n)) p.2 := by
    exact (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact ((φ.contDiff.differentiable (by simp) (F p.2)).hasFDerivAt.comp p.2 hF).fderiv.symm

private theorem spatial_memLp {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    (φ : 𝓓(U, ℝ)) (μ : Measure (Point n)) [IsFiniteMeasureOnCompacts μ] :
    MemLp (testSpatial φ) 2 μ := by
  have hd : Continuous (fderiv ℝ φ) := φ.contDiff.continuous_fderiv (by simp)
  have hcomp : Continuous (fun p => (fderiv ℝ φ p).comp
      (ContinuousLinearMap.inr ℝ ℝ (Space n))) := by
    fun_prop
  have hcont : Continuous (testSpatial φ) :=
    (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp hcomp
  refine hcont.memLp_of_hasCompactSupport ?_
  refine (φ.hasCompactSupport.fderiv ℝ).mono ?_
  intro p hp hf
  exact hp (by simp [testSpatial, hf])

private theorem test_memLp {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    (φ : 𝓓(U, ℝ)) (μ : Measure (Point n)) [IsFiniteMeasureOnCompacts μ] :
    MemLp φ 2 μ :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

private noncomputable def testGraph {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    (μ : Measure (Point n)) [IsFiniteMeasureOnCompacts μ] : 𝓓(U, ℝ) →ₗ[ℝ] Graph n μ where
  toFun φ := WithLp.toLp 2 ((test_memLp φ μ).toLp φ, (spatial_memLp φ μ).toLp (testSpatial φ))
  map_add' φ ψ := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    apply Prod.ext
    · exact MemLp.toLp_add (test_memLp φ μ) (test_memLp ψ μ)
    · change (spatial_memLp (φ + ψ) μ).toLp (testSpatial (φ + ψ)) =
        (spatial_memLp φ μ).toLp (testSpatial φ) + (spatial_memLp ψ μ).toLp (testSpatial ψ)
      have h : testSpatial (φ + ψ) = testSpatial φ + testSpatial ψ := by
        funext p
        simp [testSpatial, FunLike.coe_add, fderiv_add,
          φ.contDiff.differentiable (by simp) p, ψ.contDiff.differentiable (by simp) p]
      apply Lp.ext
      filter_upwards [(spatial_memLp (φ + ψ) μ).coeFn_toLp,
        Lp.coeFn_add ((spatial_memLp φ μ).toLp (testSpatial φ))
          ((spatial_memLp ψ μ).toLp (testSpatial ψ)),
        (spatial_memLp φ μ).coeFn_toLp, (spatial_memLp ψ μ).coeFn_toLp] with p h₁ h₂ h₃ h₄
      rw [h₁, h₂, Pi.add_apply, h₃, h₄, h]
      rfl
  map_smul' a φ := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    apply Prod.ext
    · exact MemLp.toLp_const_smul a (test_memLp φ μ)
    · change (spatial_memLp (a • φ) μ).toLp (testSpatial (a • φ)) =
        a • (spatial_memLp φ μ).toLp (testSpatial φ)
      have h : testSpatial (a • φ) = a • testSpatial φ := by
        funext p
        simp [testSpatial, FunLike.coe_smul, fderiv_const_smul,
          φ.contDiff.differentiable (by simp) p]
      apply Lp.ext
      filter_upwards [(spatial_memLp (a • φ) μ).coeFn_toLp,
        Lp.coeFn_smul a ((spatial_memLp φ μ).toLp (testSpatial φ)),
        (spatial_memLp φ μ).coeFn_toLp] with p h₁ h₂ h₃
      rw [h₁, h₂, Pi.smul_apply, h₃, h]
      rfl

private abbrev testRegion {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω) :
    TopologicalSpace.Opens (Point n) := ⟨univ ×ˢ Ω, isOpen_univ.prod hΩ⟩

-- The closure keeps the density and its spatial gradient as separate L² representatives.
private noncomputable abbrev dirichletGraph {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω) (T : ℝ) :=
  (testGraph (U := testRegion hΩ) (volume.restrict (cylinder Ω T))).range.topologicalClosure

private theorem norm_sub_toLp_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {f g : α → E} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
    with x hsub hfx hgx
  rw [hsub, Pi.sub_apply, hfx, hgx, real_inner_self_eq_norm_sq]

private theorem energy_of_mem_graph {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω) (T : ℝ)
    (v : dirichletGraph hΩ T) :
    IsDirichletEnergy Ω T (Function.curry v.val.fst) (Function.curry v.val.snd) := by
  let μ := (volume : Measure (Point n)).restrict (cylinder Ω T)
  have hv₁ := Lp.memLp v.val.fst
  have hv₂ := Lp.memLp v.val.snd
  refine ⟨hv₁, hv₂, ?_⟩
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp v.property
  choose φ hφ using ha
  refine ⟨fun m => Function.curry (φ m), fun m => ?_, ?_⟩
  · unfold IsTestFunction
    simp only [Function.uncurry_curry]
    refine ⟨(φ m).contDiff, (φ m).hasCompactSupport, ?_⟩
    change tsupport (φ m : Point n → ℝ) ⊆ (testRegion hΩ : Set (Point n))
    exact (φ m).tsupport_subset
  · have hnorm : Tendsto (fun m => ‖a m - v.val‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((hlim.sub (tendsto_const_nhds (x := v.val))).norm.pow 2)
    convert hnorm using 1
    ext m
    rw [← hφ m, WithLp.prod_norm_sq_eq_of_L2]
    have h₁ := norm_sub_toLp_sq (test_memLp (φ m) μ) hv₁
    have h₂ := norm_sub_toLp_sq (spatial_memLp (φ m) μ) hv₂
    rw [Lp.toLp_coeFn] at h₁ h₂
    change _ = ‖(test_memLp (φ m) μ).toLp (φ m) - v.val.fst‖ ^ 2 +
      ‖(spatial_memLp (φ m) μ).toLp (testSpatial (φ m)) - v.val.snd‖ ^ 2
    have hi₁ : Integrable (fun p => ‖φ m p - v.val.fst p‖ ^ 2) μ :=
      ((test_memLp (φ m) μ).sub hv₁).integrable_norm_pow (by norm_num)
    have hi₂ : Integrable (fun p => ‖testSpatial (φ m) p - v.val.snd p‖ ^ 2) μ :=
      ((spatial_memLp (φ m) μ).sub hv₂).integrable_norm_pow (by norm_num)
    rw [h₁, h₂, ← integral_add hi₁ hi₂]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      dsimp
      rw [testSpatial_eq, sq_abs]
      rfl

-- The trace functional descends to the range of the weak operator.
private theorem exists_pairing_of_bound {V F : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [AddCommGroup F] [Module ℝ F]
    (A : F →ₗ[ℝ] StrongDual ℝ V) (L : F →ₗ[ℝ] ℝ) {C : ℝ}
    (h : ∀ f, ‖L f‖ ≤ C * ‖A f‖) :
    ∃ v : V, ∀ f, A f v = L f := by
  have hk : LinearMap.ker A ≤ LinearMap.ker L := by
    intro f hf
    apply LinearMap.mem_ker.mpr
    have hle := h f
    rw [LinearMap.mem_ker.mp hf, norm_zero, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  let B : LinearMap.range A →ₗ[ℝ] ℝ :=
    ((LinearMap.ker A).liftQ L hk).comp A.quotKerEquivRange.symm.toLinearMap
  have heq (f : F) : B (A.rangeRestrict f) = L f := by
    change (LinearMap.ker A).liftQ L hk (A.quotKerEquivRange.symm (A.rangeRestrict f)) = L f
    rw [show A.rangeRestrict f = A.quotKerEquivRange (Submodule.Quotient.mk f) from rfl,
      LinearEquiv.symm_apply_apply]
    rfl
  have hB (w : LinearMap.range A) : ‖B w‖ ≤ C * ‖w‖ := by
    obtain ⟨f, hf⟩ := w.property
    have hw : A.rangeRestrict f = w := Subtype.ext hf
    rw [← hw, heq]
    exact h f
  obtain ⟨J, hJ, -⟩ := exists_extension_norm_eq (LinearMap.range A) (B.mkContinuous C hB)
  let D := InnerProductSpace.toDual ℝ V
  refine ⟨D.symm (J.comp D.toContinuousLinearEquiv.toContinuousLinearMap), fun f => ?_⟩
  have hJf := hJ (A.rangeRestrict f)
  change J (A f) = B (A.rangeRestrict f) at hJf
  rw [heq] at hJf
  calc
    A f (D.symm (J.comp D.toContinuousLinearEquiv.toContinuousLinearMap)) =
        ⟪D.symm (A f), D.symm (J.comp D.toContinuousLinearEquiv.toContinuousLinearMap)⟫ := by
      rw [InnerProductSpace.toDual_symm_apply]
    _ = ⟪D.symm (J.comp D.toContinuousLinearEquiv.toContinuousLinearMap), D.symm (A f)⟫ :=
      real_inner_comm _ _
    _ = J (A f) := by
      rw [InnerProductSpace.toDual_symm_apply]
      change J (D (D.symm (A f))) = J (A f)
      rw [LinearIsometryEquiv.apply_symm_apply]
    _ = L f := hJf

private theorem memLp_weighted {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {b : α → ℝ} {f : α → E} {C : ℝ}
    (hb : AEStronglyMeasurable b μ) (hC : ∀ᵐ x ∂μ, ‖b x‖ ≤ C) (hf : MemLp f 2 μ) :
    MemLp (fun x => b x • f x) 2 μ := by
  refine hf.of_le_mul (c := C) (hb.smul hf.aestronglyMeasurable) ?_
  filter_upwards [hC] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private noncomputable def mulLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {b : α → ℝ} {C : ℝ}
    (hb : AEStronglyMeasurable b μ) (hC : ∀ᵐ x ∂μ, ‖b x‖ ≤ C) :
    Lp E 2 μ →ₗ[ℝ] Lp E 2 μ where
  toFun f := (memLp_weighted hb hC (Lp.memLp f)).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_weighted hb hC (Lp.memLp (f + g))).coeFn_toLp,
      (memLp_weighted hb hC (Lp.memLp f)).coeFn_toLp,
      (memLp_weighted hb hC (Lp.memLp g)).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_weighted hb hC (Lp.memLp f)).toLp _)
        ((memLp_weighted hb hC (Lp.memLp g)).toLp _)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply, smul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(memLp_weighted hb hC (Lp.memLp (a • f))).coeFn_toLp,
      (memLp_weighted hb hC (Lp.memLp f)).coeFn_toLp, Lp.coeFn_smul a f,
      Lp.coeFn_smul a ((memLp_weighted hb hC (Lp.memLp f)).toLp _)] with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply, smul_comm]

private theorem mulLp_ae {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {b : α → ℝ} {C : ℝ}
    (hb : AEStronglyMeasurable b μ) (hC : ∀ᵐ x ∂μ, ‖b x‖ ≤ C)
    {f : Lp E 2 μ} {g : α → E} (hfg : ⇑f =ᵐ[μ] g) :
    ⇑(mulLp hb hC f) =ᵐ[μ] fun x => b x • g x :=
  (memLp_weighted hb hC (Lp.memLp f)).coeFn_toLp.trans (hfg.mono fun x hx => congrArg (b x • ·) hx)

private noncomputable def scalarTestLp {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    (μ : Measure (Point n)) [IsFiniteMeasureOnCompacts μ] : 𝓓(U, ℝ) →ₗ[ℝ] Lp ℝ 2 μ where
  toFun φ := (test_memLp φ μ).toLp φ
  map_add' φ ψ := MemLp.toLp_add (test_memLp φ μ) (test_memLp ψ μ)
  map_smul' a φ := MemLp.toLp_const_smul a (test_memLp φ μ)

private noncomputable def timeDerivative {n : ℕ} {U : TopologicalSpace.Opens (Point n)} :
    𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
  TestFunction.lineDerivCLM ℝ (1, 0)

private theorem timeDerivative_eq {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    (φ : 𝓓(U, ℝ)) (p : Point n) :
    timeDerivative φ p = deriv (fun t => φ (t, p.2)) p.1 := by
  rw [timeDerivative, TestFunction.lineDerivCLM_apply_of_le (by simp)]
  have hφ := (φ.contDiff.differentiable (by simp) p).hasFDerivAt
  rw [hφ.differentiableAt.lineDeriv_eq_fderiv]
  let F : ℝ → Point n := fun t => (t, p.2)
  have hF : HasDerivAt F (1, 0) p.1 := (hasDerivAt_id p.1).prodMk
    (hasDerivAt_const p.1 p.2)
  exact (hφ.comp_hasDerivAt p.1 hF).deriv.symm

private abbrev weakRegion {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω) (T : ℝ) :
    TopologicalSpace.Opens (Point n) := ⟨Iio T ×ˢ Ω, isOpen_Iio.prod hΩ⟩

private noncomputable def weakVector {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    {μ : Measure (Point n)} [IsFiniteMeasureOnCompacts μ]
    {k c : Point n → ℝ} {K C : ℝ}
    (hk : AEStronglyMeasurable k μ) (hK : ∀ᵐ p ∂μ, ‖k p‖ ≤ K)
    (hc : AEStronglyMeasurable c μ) (hC : ∀ᵐ p ∂μ, ‖c p‖ ≤ C) :
    𝓓(U, ℝ) →ₗ[ℝ] Graph n μ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toLinearEquiv.toLinearMap.comp
    ((-((scalarTestLp μ).comp timeDerivative.toLinearMap) -
      (mulLp hc hC).comp (scalarTestLp μ)).prod
      ((mulLp hk hK).comp ((WithLp.sndL 2 ℝ _ _).toLinearMap.comp (testGraph μ))))

private theorem weakVector_pair {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    {μ : Measure (Point n)} [IsFiniteMeasureOnCompacts μ]
    {k c : Point n → ℝ} {K C : ℝ}
    (hk : AEStronglyMeasurable k μ) (hK : ∀ᵐ p ∂μ, ‖k p‖ ≤ K)
    (hc : AEStronglyMeasurable c μ) (hC : ∀ᵐ p ∂μ, ‖c p‖ ≤ C)
    (φ : 𝓓(U, ℝ)) (v : Graph n μ) :
    ⟪v, weakVector hk hK hc hC φ⟫ =
      ∫ p, (-(v.fst p * timeDerivative φ p) +
        k p * ⟪v.snd p, testSpatial φ p⟫ - c p * v.fst p * φ p) ∂μ := by
  let a := (scalarTestLp μ) (timeDerivative φ)
  let b := mulLp hc hC (scalarTestLp μ φ)
  let d := mulLp hk hK (testGraph μ φ).snd
  change ⟪v.fst, -a - b⟫ + ⟪v.snd, d⟫ = _
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (-a) b, Lp.coeFn_neg a,
    (test_memLp (timeDerivative φ) μ).coeFn_toLp,
    mulLp_ae hc hC (test_memLp φ μ).coeFn_toLp,
    mulLp_ae hk hK (spatial_memLp φ μ).coeFn_toLp] with p h₁ h₂ h₃ h₄ h₅
  change a p = timeDerivative φ p at h₃
  change b p = c p • φ p at h₄
  change d p = k p • testSpatial φ p at h₅
  rw [h₁, Pi.sub_apply, h₂, Pi.neg_apply, h₃, h₄, h₅, real_inner_smul_right,
    Real.inner_apply, smul_eq_mul]
  ring

private theorem testTrace_memLp {n : ℕ} {Ω : Set (Space n)} {T : ℝ} (hΩ : IsOpen Ω)
    (φ : 𝓓(weakRegion hΩ T, ℝ)) :
    MemLp (fun x => φ (0, x)) 2 (volume.restrict Ω) := by
  have hcont : Continuous (fun x => φ (0, x)) :=
    φ.continuous.comp (continuous_const.prodMk continuous_id)
  apply hcont.memLp_of_hasCompactSupport
  refine HasCompactSupport.intro' (φ.hasCompactSupport.image continuous_snd)
    (φ.hasCompactSupport.image continuous_snd).isClosed ?_
  intro x hx
  exact image_eq_zero_of_notMem_tsupport fun hp => hx ⟨(0, x), hp, rfl⟩

private noncomputable def traceTestLp {n : ℕ} {Ω : Set (Space n)} {T : ℝ} (hΩ : IsOpen Ω) :
    𝓓(weakRegion hΩ T, ℝ) →ₗ[ℝ] Lp ℝ 2 (volume.restrict Ω) where
  toFun φ := (testTrace_memLp hΩ φ).toLp _
  map_add' φ ψ := MemLp.toLp_add (testTrace_memLp hΩ φ) (testTrace_memLp hΩ ψ)
  map_smul' a φ := MemLp.toLp_const_smul a (testTrace_memLp hΩ φ)

private noncomputable def expTest {n : ℕ} {Ω : Set (Space n)} {T : ℝ} {hΩ : IsOpen Ω}
    (a : ℝ) (φ : 𝓓(weakRegion hΩ T, ℝ)) : 𝓓(testRegion hΩ, ℝ) where
  toFun p := exp (a * p.1) * φ p
  contDiff' := (contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.mul_left
  tsupport_subset' := tsupport_mul_subset_right.trans
    (φ.tsupport_subset.trans (Set.prod_mono (subset_univ _) Subset.rfl))

private theorem expTest_spatial {n : ℕ} {Ω : Set (Space n)} {T : ℝ} {hΩ : IsOpen Ω}
    (a : ℝ) (φ : 𝓓(weakRegion hΩ T, ℝ)) (p : Point n) :
    testSpatial (expTest a φ) p = exp (a * p.1) • testSpatial φ p := by
  rw [testSpatial_eq, testSpatial_eq]
  change gradient (fun x => exp (a * p.1) • φ (p.1, x)) p.2 =
    exp (a * p.1) • gradient (fun x => φ (p.1, x)) p.2
  have hd : Differentiable ℝ (fun x => φ (p.1, x)) :=
    (φ.contDiff.differentiable (by simp)).comp
      ((differentiable_const (c := p.1)).prodMk differentiable_id)
  change gradient (exp (a * p.1) • (fun x => φ (p.1, x))) p.2 = _
  unfold gradient
  rw [fderiv_const_smul hd.differentiableAt, map_smul]

private theorem time_integration {n : ℕ} {Ω : Set (Space n)} {T : ℝ} {hΩ : IsOpen Ω}
    (hT : 0 ≤ T) (a : ℝ) (φ : 𝓓(weakRegion hΩ T, ℝ)) :
    (∫ p in cylinder Ω T, exp (a * p.1) *
        (-(φ p * timeDerivative φ p) - a / 2 * φ p ^ 2)) =
      (∫ x in Ω, (φ (0, x)) ^ 2) / 2 := by
  let f : Point n → ℝ := fun p => exp (a * p.1) *
    (-(φ p * timeDerivative φ p) - a / 2 * φ p ^ 2)
  have hcont : Continuous f := by
    dsimp [f]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      ((φ.continuous.mul (timeDerivative φ).continuous).neg.sub
        (continuous_const.mul (φ.continuous.pow 2)))
  have hsupp : HasCompactSupport f := by
    exact ((φ.hasCompactSupport.mul_right).neg.sub
      ((show HasCompactSupport (fun p => φ p ^ 2) from by
        rw [show (fun p => φ p ^ 2) = (φ : Point n → ℝ) * φ from funext fun p => sq (φ p)]
        exact φ.hasCompactSupport.mul_right).mul_left)).mul_left
  have hf : Integrable f ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) := by
    rw [Measure.prod_restrict]
    exact (hcont.integrable_of_hasCompactSupport hsupp).restrict
  change (∫ p, f p ∂(volume : Measure (Point n)).restrict (cylinder Ω T)) = _
  rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm f hf]
  rw [div_eq_mul_inv, ← integral_mul_const]
  congr 1
  funext x
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT]
  have hφT : φ (T, x) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have ht : (T, x) ∈ Iio T ×ˢ Ω := φ.tsupport_subset h
    exact (lt_irrefl T) ht.1
  have hdiff : Differentiable ℝ (fun t => φ (t, x)) :=
    (φ.contDiff.differentiable (by simp)).comp (differentiable_id.prodMk
      (differentiable_const (c := x)))
  have hderiv (t : ℝ) :
      HasDerivAt (fun s => -(exp (a * s) * φ (s, x) ^ 2) / 2) (f (t, x)) t := by
    have he := (((hasDerivAt_id t).const_mul a).exp)
    convert ((he.mul ((hdiff t).hasDerivAt.pow 2)).neg.div_const 2) using 1 <;>
      simp [f, timeDerivative_eq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    ((hcont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 T)]
  simp [hφT]
  ring

private theorem norm_sq_toLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem weakVector_pair_ae {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    {μ : Measure (Point n)} [IsFiniteMeasureOnCompacts μ]
    {k c : Point n → ℝ} {K C : ℝ}
    (hk : AEStronglyMeasurable k μ) (hK : ∀ᵐ p ∂μ, ‖k p‖ ≤ K)
    (hc : AEStronglyMeasurable c μ) (hC : ∀ᵐ p ∂μ, ‖c p‖ ≤ C)
    (φ : 𝓓(U, ℝ)) (v : Graph n μ) :
    (fun p => ⟪v.fst p, (weakVector hk hK hc hC φ).fst p⟫ +
      ⟪v.snd p, (weakVector hk hK hc hC φ).snd p⟫) =ᵐ[μ]
      fun p => -(v.fst p * timeDerivative φ p) +
        k p * ⟪v.snd p, testSpatial φ p⟫ - c p * v.fst p * φ p := by
  let a := (scalarTestLp μ) (timeDerivative φ)
  let b := mulLp hc hC (scalarTestLp μ φ)
  let d := mulLp hk hK (testGraph μ φ).snd
  change (fun p => ⟪v.fst p, (-a - b) p⟫ + ⟪v.snd p, d p⟫) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub (-a) b, Lp.coeFn_neg a,
    (test_memLp (timeDerivative φ) μ).coeFn_toLp,
    mulLp_ae hc hC (test_memLp φ μ).coeFn_toLp,
    mulLp_ae hk hK (spatial_memLp φ μ).coeFn_toLp] with p h₁ h₂ h₃ h₄ h₅
  change a p = timeDerivative φ p at h₃
  change b p = c p • φ p at h₄
  change d p = k p • testSpatial φ p at h₅
  rw [h₁, Pi.sub_apply, h₂, Pi.neg_apply, h₃, h₄, h₅, real_inner_smul_right,
    Real.inner_apply, smul_eq_mul]
  ring

-- The positive exponential supplies a coercive term while preserving the initial trace.
private theorem trace_energy_le {n : ℕ} {Ω : Set (Space n)} {T : ℝ} (hΩ : IsOpen Ω)
    (hT : 0 ≤ T) {k c : Point n → ℝ} {K C k₀ : ℝ} (hk₀ : 0 < k₀)
    (hk : AEStronglyMeasurable k (volume.restrict (cylinder Ω T)))
    (hK : ∀ᵐ p ∂volume.restrict (cylinder Ω T), ‖k p‖ ≤ K)
    (hc : AEStronglyMeasurable c (volume.restrict (cylinder Ω T)))
    (hC : ∀ᵐ p ∂volume.restrict (cylinder Ω T), ‖c p‖ ≤ C)
    (hklo : ∀ᵐ p ∂volume.restrict (cylinder Ω T), k₀ ≤ k p)
    (ha : 0 ≤ C + 1) (φ : 𝓓(weakRegion hΩ T, ℝ)) :
    let a := 2 * (C + 1)
    let β := min 1 k₀ * exp (-a * T)
    let v := testGraph (volume.restrict (cylinder Ω T)) (expTest a φ)
    ‖traceTestLp hΩ φ‖ ^ 2 / 2 + β * ‖v‖ ^ 2 ≤
      ⟪v, weakVector hk hK hc hC φ⟫ := by
  intro a β v
  let μ := (volume : Measure (Point n)).restrict (cylinder Ω T)
  let W := weakVector hk hK hc hC φ
  let f : Point n → ℝ := fun p => exp (a * p.1) *
    (-(φ p * timeDerivative φ p) - a / 2 * φ p ^ 2)
  let v₁ : Point n → ℝ := fun p => exp (a * p.1) * φ p
  let v₂ : Point n → Space n := fun p => exp (a * p.1) • testSpatial φ p
  have h₁ : MemLp v₁ 2 μ := test_memLp (expTest a φ) μ
  have h₂eq : testSpatial (expTest a φ) = v₂ := funext (expTest_spatial a φ)
  have h₂ : MemLp v₂ 2 μ := h₂eq ▸ spatial_memLp (expTest a φ) μ
  have hv₁ : ⇑v.fst =ᵐ[μ] v₁ := h₁.coeFn_toLp
  have hv₂ : ⇑v.snd =ᵐ[μ] v₂ :=
    (spatial_memLp (expTest a φ) μ).coeFn_toLp.trans (EventuallyEq.of_eq h₂eq)
  have hcont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      ((φ.continuous.mul (timeDerivative φ).continuous).neg.sub
        (continuous_const.mul (φ.continuous.pow 2)))
  have hf : Integrable f μ := (hcont.integrable_of_hasCompactSupport
    (((φ.hasCompactSupport.mul_right).neg.sub
      ((show HasCompactSupport (fun p => φ p ^ 2) from by
        rw [show (fun p => φ p ^ 2) = (φ : Point n → ℝ) * φ from funext fun p => sq (φ p)]
        exact φ.hasCompactSupport.mul_right).mul_left)).mul_left)).restrict
  have hi₁ := h₁.integrable_norm_pow (by norm_num)
  have hi₂ := h₂.integrable_norm_pow (by norm_num)
  have hnorm : ‖v‖ ^ 2 = ∫ p, (‖v₁ p‖ ^ 2 + ‖v₂ p‖ ^ 2) ∂μ := by
    rw [WithLp.prod_norm_sq_eq_of_L2, integral_add hi₁ hi₂]
    change ‖h₁.toLp v₁‖ ^ 2 + ‖(spatial_memLp (expTest a φ) μ).toLp _‖ ^ 2 = _
    rw [norm_sq_toLp, norm_sq_toLp]
    rw [h₂eq]
  have htrace : ‖traceTestLp hΩ φ‖ ^ 2 / 2 = ∫ p, f p ∂μ := by
    change ‖(testTrace_memLp hΩ φ).toLp _‖ ^ 2 / 2 = _
    rw [norm_sq_toLp, time_integration hT a φ]
    simp only [Real.norm_eq_abs, sq_abs]
  have hW : Integrable
      (fun p => ⟪v.fst p, W.fst p⟫ + ⟪v.snd p, W.snd p⟫) μ :=
    (L2.integrable_inner _ _).add (L2.integrable_inner _ _)
  have hβint : Integrable (fun p => β * (‖v₁ p‖ ^ 2 + ‖v₂ p‖ ^ 2)) μ :=
    (hi₁.add hi₂).const_mul β
  rw [htrace, hnorm, ← integral_const_mul, ← integral_add hf hβint]
  change _ ≤ ⟪v.fst, W.fst⟫ + ⟪v.snd, W.snd⟫
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)]
  refine integral_mono_ae (hf.add ((hi₁.add hi₂).const_mul β)) hW ?_
  have hmem : ∀ᵐ p ∂μ, p ∈ cylinder Ω T :=
    ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet)
  filter_upwards [weakVector_pair_ae hk hK hc hC φ v, hv₁, hv₂, hC, hklo, hmem]
    with p hpair hval hgrad hcp hkp hp
  rw [hpair, hval, hgrad]
  have hap : 0 ≤ a := by dsimp [a]; positivity
  have hwt : exp (a * p.1) ≤ exp (a * T) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.1.2.le hap)
  have he : exp (-a * T) * exp (a * p.1) ≤ 1 := by
    calc
      _ ≤ exp (-a * T) * exp (a * T) :=
        mul_le_mul_of_nonneg_left hwt (exp_nonneg _)
      _ = 1 := by rw [← exp_add]; ring_nf; simp
  have hδ : 0 ≤ min 1 k₀ := le_min zero_le_one hk₀.le
  have hβ : β * exp (a * p.1) ≤ min 1 k₀ := by
    calc
      _ = min 1 k₀ * (exp (-a * T) * exp (a * p.1)) := by dsimp [β]; ring
      _ ≤ min 1 k₀ := by simpa using mul_le_mul_of_nonneg_left he hδ
  have hdc : 1 ≤ a / 2 - c p := by
    have := (le_abs_self (c p)).trans (by simpa [Real.norm_eq_abs] using hcp)
    dsimp [a]
    linarith
  have hval' := mul_le_mul_of_nonneg_right ((hβ.trans (min_le_left _ _)).trans hdc)
    (sq_nonneg (φ p))
  have hgrad' := mul_le_mul_of_nonneg_right ((hβ.trans (min_le_right _ _)).trans hkp)
    (sq_nonneg ‖testSpatial φ p‖)
  have he' := mul_le_mul_of_nonneg_left (add_le_add hval' hgrad') (exp_nonneg (a * p.1))
  dsimp [f, v₁, v₂]
  rw [abs_mul, abs_of_pos (exp_pos _), mul_pow, sq_abs,
    norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_pow,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith only [he']

set_option maxHeartbeats 800000 in
-- The estimate uses the norm on the dual of a closed subspace of a product of two L² spaces.
set_option synthInstance.maxHeartbeats 100000 in
private theorem exists_weakSolution {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    (hΩ : IsOpen Ω) (hT : 0 ≤ T) {k : Space n → ℝ} (hk : Measurable k)
    {k₀ K : ℝ} (hk₀ : 0 < k₀) (hK : ∀ x ∈ Ω, k₀ ≤ k x ∧ k x ≤ K)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 T))
    {y₀ : Space n → ℝ} (hy₀ : MemLp y₀ 2 (volume.restrict Ω)) :
    ∃ y g, IsWeakSolution Ω k c y₀ T y g := by
  let μ := (volume : Measure (Point n)).restrict (cylinder Ω T)
  let V := dirichletGraph hΩ T
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hmem : ∀ᵐ p ∂μ, p ∈ cylinder Ω T :=
    ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let C := max C₀ 0
  have hCpos : 0 ≤ C := le_max_right _ _
  have hc' : AEStronglyMeasurable (fun p : Point n => c p.1) μ := by
    have hcont : ContinuousOn (fun p : Point n => c p.1) (cylinder Ω T) :=
      hc.comp continuous_fst.continuousOn fun _ hp => Ioo_subset_Icc_self hp.1
    exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod hΩ.measurableSet)
  have hC : ∀ᵐ p ∂μ, ‖c p.1‖ ≤ C := hmem.mono fun p hp =>
    (hC₀ p.1 (Ioo_subset_Icc_self hp.1)).trans (le_max_left _ _)
  have hk' : AEStronglyMeasurable (fun p : Point n => k p.2) μ :=
    (hk.comp measurable_snd).aestronglyMeasurable
  have hK' : ∀ᵐ p ∂μ, ‖k p.2‖ ≤ K := hmem.mono fun p hp => by
    obtain ⟨hl, hu⟩ := hK p.2 hp.2
    simpa only [Real.norm_eq_abs, abs_of_pos (hk₀.trans_le hl)] using hu
  have hklo : ∀ᵐ p ∂μ, k₀ ≤ k p.2 := hmem.mono fun p hp => (hK p.2 hp.2).1
  let W := weakVector (U := weakRegion hΩ T) hk' hK' hc' hC
  let A : 𝓓(weakRegion hΩ T, ℝ) →ₗ[ℝ] StrongDual ℝ V :=
    ((innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _) V.subtypeL).toLinearMap.comp W
  let L : 𝓓(weakRegion hΩ T, ℝ) →ₗ[ℝ] ℝ :=
    (innerSL ℝ (hy₀.toLp y₀)).toLinearMap.comp (traceTestLp hΩ)
  let a := 2 * (C + 1)
  let β := min 1 k₀ * exp (-a * T)
  have hβ : 0 < β := mul_pos (lt_min one_pos hk₀) (exp_pos _)
  have hb (φ : 𝓓(weakRegion hΩ T, ℝ)) :
      ‖L φ‖ ≤ (‖hy₀.toLp y₀‖ * Real.sqrt (2 / β)) * ‖A φ‖ := by
    let v : V := ⟨testGraph μ (expTest a φ),
      Submodule.le_topologicalClosure _ ⟨expTest a φ, rfl⟩⟩
    have h₁ := trace_energy_le hΩ hT hk₀ hk' hK' hc' hC hklo (by positivity) φ
    change ‖traceTestLp hΩ φ‖ ^ 2 / 2 + β * ‖v‖ ^ 2 ≤ ⟪v.val, W φ⟫ at h₁
    rw [real_inner_comm (W φ) v.val] at h₁
    change ‖traceTestLp hΩ φ‖ ^ 2 / 2 + β * ‖v‖ ^ 2 ≤ A φ v at h₁
    have h₂ := (le_norm_self (A φ v)).trans ((A φ).le_opNorm v)
    have hv : ‖v‖ ≤ ‖A φ‖ / β := by
      by_cases hz : ‖v‖ = 0
      · rw [hz]
        positivity
      · have hn : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
        apply (le_div_iff₀ hβ).2
        refine le_of_mul_le_mul_right ?_ hn
        nlinarith only [h₁, h₂, sq_nonneg ‖traceTestLp hΩ φ‖]
    have h₃ := mul_le_mul_of_nonneg_left hv (norm_nonneg (A φ))
    have hsqr : (Real.sqrt (2 / β) * ‖A φ‖) ^ 2 = 2 * (‖A φ‖ * (‖A φ‖ / β)) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) hβ.le)]
      ring
    have ht : ‖traceTestLp hΩ φ‖ ≤ Real.sqrt (2 / β) * ‖A φ‖ := by
      have hnonneg : 0 ≤ Real.sqrt (2 / β) * ‖A φ‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (A φ).opNorm_nonneg
      apply (sq_le_sq₀ (norm_nonneg _) hnonneg).1
      rw [hsqr]
      nlinarith only [h₁, h₂, h₃, mul_nonneg hβ.le (sq_nonneg ‖v‖)]
    change ‖⟪hy₀.toLp y₀, traceTestLp hΩ φ⟫‖ ≤ _
    calc
      _ ≤ ‖hy₀.toLp y₀‖ * ‖traceTestLp hΩ φ‖ := norm_inner_le_norm _ _
      _ ≤ ‖hy₀.toLp y₀‖ * (Real.sqrt (2 / β) * ‖A φ‖) :=
        mul_le_mul_of_nonneg_left ht (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨v, hv⟩ := exists_pairing_of_bound A L hb
  refine ⟨Function.curry v.val.fst, Function.curry v.val.snd,
    energy_of_mem_graph hΩ T v, fun φ hφ => ?_⟩
  let ψ : 𝓓(weakRegion hΩ T, ℝ) := ⟨Function.uncurry φ, hφ.1, hφ.2.1, hφ.2.2⟩
  have heq := hv ψ
  change ⟪W ψ, v.val⟫ = ⟪hy₀.toLp y₀, traceTestLp hΩ ψ⟫ at heq
  rw [real_inner_comm v.val (W ψ), weakVector_pair hk' hK' hc' hC] at heq
  have hload : ⟪hy₀.toLp y₀, traceTestLp hΩ ψ⟫ = ∫ x in Ω, y₀ x * φ 0 x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hy₀.coeFn_toLp, (testTrace_memLp hΩ ψ).coeFn_toLp] with x h₁ h₂
    change traceTestLp hΩ ψ x = ψ (0, x) at h₂
    rw [h₁, h₂, Real.inner_apply]
    rfl
  rw [hload] at heq
  simpa only [timeDerivative_eq, testSpatial_eq, ψ, TestFunction.coe_mk, Function.uncurry,
    Function.curry] using heq

private noncomputable def backwardIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (T : ℝ) (f : Point n → E) (p : Point n) : E :=
  ∫ s in p.1..T, f (s, p.2)

private theorem contDiff_backwardIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : Point n → E} (hf : ContDiff ℝ ∞ f) (T : ℝ) :
    ContDiff ℝ ∞ (backwardIntegral T f) := by
  let F (p : Point n) (r : ℝ) := f (p.1 + (T - p.1) * r, p.2)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := by
    unfold F Function.uncurry
    exact hf.comp
      ((contDiff_fst.fst.add ((contDiff_const.sub contDiff_fst.fst).mul contDiff_snd)).prodMk
        contDiff_fst.snd)
  have hInt : ContDiff ℝ ∞ (fun p => ∫ r in (0 : ℝ)..1, F p r) := by
    rw [show (fun p => ∫ r in (0 : ℝ)..1, F p r) =
        (fun p => ∫ r in Ioc (0 : ℝ) 1, F p r) from
      funext fun _ => intervalIntegral.integral_of_le zero_le_one]
    exact hF.parametric_integral isCompact_Icc Ioc_subset_Icc_self (by simp [Real.volume_Ioc])
  have heq (p : Point n) :
      (T - p.1) • (∫ r in (0 : ℝ)..1, F p r) = backwardIntegral T f p := by
    have h := intervalIntegral.smul_integral_comp_add_mul
      (f := fun s => f (s, p.2)) (a := 0) (b := 1) (T - p.1) p.1
    have he : p.1 + (T - p.1) * 1 = T := by ring
    simpa [F, backwardIntegral, he] using h
  rw [← funext heq]
  exact (contDiff_const.sub contDiff_fst).smul hInt

private theorem hasDerivAt_backwardIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {f : Point n → E} (hf : Continuous f)
    (T : ℝ) (p : Point n) :
    HasDerivAt (fun t => backwardIntegral T f (t, p.2)) (-f p) p.1 := by
  have hcont : Continuous (fun t => f (t, p.2)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_left (hcont.intervalIntegrable p.1 T)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

private theorem spatial_backwardIntegral {n : ℕ} {f : Point n → ℝ} (hf : ContDiff ℝ ∞ f)
    (T : ℝ) (p : Point n) :
    gradient (fun x => backwardIntegral T f (p.1, x)) p.2 =
      ∫ t in p.1..T, gradient (fun x => f (t, x)) p.2 := by
  let F (x : Space n) (t : ℝ) := f (t, x)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst)
  have hdiff := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := F) (a := p.1) (b := T) (x₀ := p.2) univ_mem
    (hF.contDiffOn.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
  have hcont : Continuous (fun t => fderiv ℝ (F · t) p.2) := by
    have hh := hF.continuous_fderiv (by simp)
    let j := ContinuousLinearMap.inl ℝ (Space n) ℝ
    have heq (t : ℝ) : fderiv ℝ (F · t) p.2 = (fderiv ℝ (Function.uncurry F) (p.2, t)).comp j := by
      have hJ : HasFDerivAt (fun x => (x, t)) j p.2 :=
        (hasFDerivAt_id p.2).prodMk (hasFDerivAt_const t p.2)
      exact ((hF.differentiable (by simp) (p.2, t)).hasFDerivAt.comp p.2 hJ).fderiv
    simp_rw [heq]
    fun_prop
  change gradient (fun x => ∫ t in p.1..T, F x t) p.2 = _
  unfold gradient
  rw [hdiff.fderiv]
  let L := (InnerProductSpace.toDual ℝ (Space n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (L.intervalIntegral_comp_comm (hcont.intervalIntegrable p.1 T)).symm

private theorem exists_time_upper_bound {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {hΩ : IsOpen Ω} (φ : 𝓓(weakRegion hΩ T, ℝ)) :
    ∃ b < T, ∀ p ∈ tsupport (φ : Point n → ℝ), p.1 ≤ b := by
  rcases (tsupport (φ : Point n → ℝ)).eq_empty_or_nonempty with he | hn
  · exact ⟨T - 1, by linarith, by simp [he]⟩
  · obtain ⟨p, hp, hmax⟩ := φ.hasCompactSupport.exists_isMaxOn hn continuous_fst.continuousOn
    have hpt : p ∈ Iio T ×ˢ Ω := φ.tsupport_subset hp
    exact ⟨p.1, hpt.1, fun q hq => hmax hq⟩

private noncomputable def leftCutoff (T : ℝ) : ContDiffBump (0 : ℝ) where
  rIn := |T| + 1
  rOut := |T| + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

private theorem leftCutoff_locally_one {t T : ℝ} (ht : t ∈ Icc 0 T) :
    (leftCutoff T : ℝ → ℝ) =ᶠ[𝓝 t] (fun _ => 1) := by
  apply (leftCutoff T).eventuallyEq_one_of_mem_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact ht.2.trans_lt (by dsimp [leftCutoff]; linarith [le_abs_self T])

private noncomputable def cutPrimitive {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {hΩ : IsOpen Ω} (φ : 𝓓(weakRegion hΩ T, ℝ)) : 𝓓(weakRegion hΩ T, ℝ) := by
  let f : Point n → ℝ := fun p => leftCutoff T p.1 * backwardIntegral T φ p
  let b := Classical.choose (exists_time_upper_bound φ)
  have hbT := (Classical.choose_spec (exists_time_upper_bound φ)).1
  have hb := (Classical.choose_spec (exists_time_upper_bound φ)).2
  let K := Metric.closedBall (0 : ℝ) (leftCutoff T).rOut ∩ Iic b
  let S := Prod.snd '' tsupport (φ : Point n → ℝ)
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_Iic
  have hS : IsCompact S := φ.hasCompactSupport.image continuous_snd
  have hsupp : tsupport f ⊆ K ×ˢ S := by
    apply closure_minimal _ ((hK.prod hS).isClosed)
    intro p hp
    by_contra hout
    have hzero : f p = 0 := by
      by_cases ht : p.1 ∈ Metric.closedBall (0 : ℝ) (leftCutoff T).rOut
      · have hvanish (s : ℝ) (hs : s ∈ uIcc p.1 T) : φ (s, p.2) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro h
          apply hout
          refine ⟨⟨ht, ?_⟩, ⟨(s, p.2), h, rfl⟩⟩
          have hsb := hb (s, p.2) h
          change p.1 ≤ b
          rcases le_total p.1 T with hle | hle
          · exact (show p.1 ≤ s from (uIcc_of_le hle ▸ hs).1).trans hsb
          · exact False.elim (not_lt_of_ge ((uIcc_of_ge hle ▸ hs).1.trans hsb) hbT)
        change leftCutoff T p.1 * backwardIntegral T φ p = 0
        rw [show backwardIntegral T φ p = 0 from
          calc
            _ = ∫ s in p.1..T, (0 : ℝ) := intervalIntegral.integral_congr hvanish
            _ = 0 := intervalIntegral.integral_zero]
        exact mul_zero _
      · have hzero' : leftCutoff T p.1 = 0 :=
          (leftCutoff T).zero_of_le_dist (le_of_lt (lt_of_not_ge ht))
        simp [f, hzero']
    exact hp hzero
  refine ⟨f, ((leftCutoff T).contDiff.comp contDiff_fst).mul
    (contDiff_backwardIntegral φ.contDiff T),
    (hK.prod hS).of_isClosed_subset isClosed_closure hsupp,
    hsupp.trans ?_⟩
  intro p hp
  obtain ⟨q, hq, hqp⟩ := hp.2
  exact ⟨lt_of_le_of_lt hp.1.2 hbT, hqp ▸ (φ.tsupport_subset hq).2⟩

private theorem cutPrimitive_time {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {hΩ : IsOpen Ω} (φ : 𝓓(weakRegion hΩ T, ℝ)) (p : Point n) (hp : p.1 ∈ Icc 0 T) :
    timeDerivative (cutPrimitive φ) p = -φ p := by
  rw [timeDerivative_eq]
  apply (HasDerivAt.congr_of_eventuallyEq
    (hasDerivAt_backwardIntegral φ.continuous T p) ?_).deriv
  filter_upwards [leftCutoff_locally_one hp] with t ht
  change leftCutoff T t * _ = _
  rw [ht, one_mul]

private theorem cutPrimitive_spatial {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {hΩ : IsOpen Ω} (φ : 𝓓(weakRegion hΩ T, ℝ)) (p : Point n) (hp : p.1 ∈ Icc 0 T) :
    testSpatial (cutPrimitive φ) p = backwardIntegral T (testSpatial φ) p := by
  rw [testSpatial_eq]
  have hcut : leftCutoff T p.1 = 1 := (leftCutoff_locally_one hp).eq_of_nhds
  change gradient (fun x => leftCutoff T p.1 * backwardIntegral T φ (p.1, x)) p.2 = _
  simp only [hcut, one_mul, spatial_backwardIntegral φ.contDiff]
  unfold backwardIntegral
  apply intervalIntegral.integral_congr
  exact fun t _ => (testSpatial_eq φ (t, p.2)).symm

private theorem testGraph_tendsto_iff {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    {μ : Measure (Point n)} [IsFiniteMeasureOnCompacts μ] (φ : ℕ → 𝓓(U, ℝ))
    {y : Point n → ℝ} {g : Point n → Space n} (hy : MemLp y 2 μ) (hg : MemLp g 2 μ) :
    Tendsto (fun m => testGraph μ (φ m)) atTop (𝓝 (WithLp.toLp 2 (hy.toLp y, hg.toLp g))) ↔
      Tendsto (fun m => ∫ p, ((φ m p - y p) ^ 2 + ‖testSpatial (φ m) p - g p‖ ^ 2) ∂μ)
        atTop (𝓝 0) := by
  let u := WithLp.toLp 2 (hy.toLp y, hg.toLp g)
  let d (m : ℕ) := ‖testGraph μ (φ m) - u‖
  have heq (m : ℕ) : d m ^ 2 =
      ∫ p, ((φ m p - y p) ^ 2 + ‖testSpatial (φ m) p - g p‖ ^ 2) ∂μ := by
    change ‖testGraph μ (φ m) - u‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(test_memLp (φ m) μ).toLp (φ m) - hy.toLp y‖ ^ 2 +
      ‖(spatial_memLp (φ m) μ).toLp (testSpatial (φ m)) - hg.toLp g‖ ^ 2 = _
    have hi₁ : Integrable (fun p => ‖φ m p - y p‖ ^ 2) μ :=
      ((test_memLp (φ m) μ).sub hy).integrable_norm_pow (by norm_num)
    have hi₂ : Integrable (fun p => ‖testSpatial (φ m) p - g p‖ ^ 2) μ :=
      ((spatial_memLp (φ m) μ).sub hg).integrable_norm_pow (by norm_num)
    rw [norm_sub_toLp_sq, norm_sub_toLp_sq, ← integral_add hi₁ hi₂]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      change ‖φ m p - y p‖ ^ 2 + _ = _
      rw [Real.norm_eq_abs, sq_abs]
  simp_rw [← heq]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto d atTop (𝓝 0) ↔ Tendsto (fun m => d m ^ 2) atTop (𝓝 0)
  constructor
  · intro h
    simpa using h.pow 2
  · intro h
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp h
    have hs (m : ℕ) : √(d m ^ 2) = d m := Real.sqrt_sq (norm_nonneg _)
    simpa only [Function.comp_def, Real.sqrt_zero, hs] using hh

private theorem mem_graph_of_energy {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    (hΩ : IsOpen Ω) {y : ℝ → Space n → ℝ} {g : ℝ → Space n → Space n}
    (h : IsDirichletEnergy Ω T y g) :
    WithLp.toLp 2 (h.1.toLp (Function.uncurry y), h.2.1.toLp (Function.uncurry g)) ∈
      dirichletGraph hΩ T := by
  obtain ⟨ψ, hψ, hlim⟩ := h.2.2
  let φ (m : ℕ) : 𝓓(testRegion hΩ, ℝ) :=
    ⟨Function.uncurry (ψ m), (hψ m).1, (hψ m).2.1, (hψ m).2.2⟩
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun m => testGraph _ (φ m), fun m => ⟨φ m, rfl⟩, ?_⟩
  apply (testGraph_tendsto_iff φ h.1 h.2.1).2
  convert hlim using 1
  funext m
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    change ((φ m p - y p.1 p.2) ^ 2 + ‖testSpatial (φ m) p - g p.1 p.2‖ ^ 2) = _
    rw [testSpatial_eq]
    rfl

private noncomputable def rightCutoff {T : ℝ} (hT : 0 < T) (m : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := T * (1 - 2 / ((m : ℝ) + 3))
  rOut := T * (1 - 1 / ((m : ℝ) + 3))
  rIn_pos := by
    apply mul_pos hT (sub_pos.mpr ((div_lt_iff₀ (by positivity)).2 ?_))
    norm_num
    linarith [show 0 ≤ (m : ℝ) by positivity]
  rIn_lt_rOut := mul_lt_mul_of_pos_left
    (sub_lt_sub_left (div_lt_div_of_pos_right one_lt_two (by positivity)) _) hT

private noncomputable def cutoffTest {n : ℕ} {Ω : Set (Space n)} {T : ℝ} {hΩ : IsOpen Ω}
    (hT : 0 < T) (m : ℕ) (φ : 𝓓(testRegion hΩ, ℝ)) : 𝓓(weakRegion hΩ T, ℝ) where
  toFun p := rightCutoff hT m p.1 * φ p
  contDiff' := ((rightCutoff hT m).contDiff.comp contDiff_fst).mul φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.mul_left
  tsupport_subset' := by
    have hrad : (rightCutoff hT m).rOut < T := by
      dsimp [rightCutoff]
      exact mul_lt_of_lt_one_right hT (sub_lt_self _ (by positivity))
    intro p hp
    have hφ := φ.tsupport_subset (tsupport_mul_subset_right hp)
    have hleft : p.1 ∈ tsupport (rightCutoff hT m : ℝ → ℝ) :=
      tsupport_comp_subset_preimage (rightCutoff hT m : ℝ → ℝ)
        continuous_fst (tsupport_mul_subset_left hp)
    rw [(rightCutoff hT m).tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hleft
    exact ⟨(le_abs_self p.1).trans_lt (hleft.trans_lt hrad), hφ.2⟩

private theorem cutoffTest_spatial {n : ℕ} {Ω : Set (Space n)} {T : ℝ} {hΩ : IsOpen Ω}
    (hT : 0 < T) (m : ℕ) (φ : 𝓓(testRegion hΩ, ℝ)) (p : Point n) :
    testSpatial (cutoffTest hT m φ) p = rightCutoff hT m p.1 • testSpatial φ p := by
  rw [testSpatial_eq, testSpatial_eq]
  change gradient (rightCutoff hT m p.1 • (fun x => φ (p.1, x))) p.2 = _
  have hd : Differentiable ℝ (fun x => φ (p.1, x)) :=
    (φ.contDiff.differentiable (by simp)).comp
      ((differentiable_const (c := p.1)).prodMk differentiable_id)
  unfold gradient
  rw [fderiv_const_smul hd.differentiableAt, map_smul]

private theorem cutoff_eventually_eq_one {t T : ℝ} (hT : 0 < T) (ht : t ∈ Ioo 0 T) :
    ∀ᶠ m in atTop, rightCutoff hT m t = 1 := by
  have hlim : Tendsto (fun m : ℕ => T * (1 - 2 / (m + (3 : ℝ)))) atTop (𝓝 T) := by
    have hdiv : Tendsto (fun m : ℕ => 2 / (m + (3 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := T)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)
  filter_upwards [hlim.eventually (Ioi_mem_nhds ht.2)] with m hm
  apply (rightCutoff hT m).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos ht.1]
  exact (show t < (rightCutoff hT m).rIn from hm).le

-- Cutting off near the terminal time changes only a vanishing part of the spatial energy.
private theorem weakGraph_dense {n : ℕ} {Ω : Set (Space n)} {T : ℝ} (hΩ : IsOpen Ω) (hT : 0 < T)
    {v : Graph n (volume.restrict (cylinder Ω T))} (hv : v ∈ dirichletGraph hΩ T) :
    v ∈ (testGraph (U := weakRegion hΩ T)
      (volume.restrict (cylinder Ω T))).range.topologicalClosure := by
  let μ := (volume : Measure (Point n)).restrict (cylinder Ω T)
  refine closure_minimal ?_ isClosed_closure hv
  rintro _ ⟨φ, rfl⟩
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun m => testGraph μ (cutoffTest hT m φ), fun m => ⟨cutoffTest hT m φ, rfl⟩, ?_⟩
  apply (testGraph_tendsto_iff _ (test_memLp φ μ) (spatial_memLp φ μ)).2
  let F (m : ℕ) (p : Point n) :=
    ((cutoffTest hT m φ p - φ p) ^ 2 + ‖testSpatial (cutoffTest hT m φ) p - testSpatial φ p‖ ^ 2)
  have hbase : Integrable (fun p => ‖φ p‖ ^ 2 + ‖testSpatial φ p‖ ^ 2) μ :=
    ((test_memLp φ μ).integrable_norm_pow (by norm_num)).add
      ((spatial_memLp φ μ).integrable_norm_pow (by norm_num))
  have hsp (m : ℕ) : Continuous (testSpatial (cutoffTest hT m φ)) := by
    rw [show testSpatial (cutoffTest hT m φ) =
      (fun p => rightCutoff hT m p.1 • testSpatial φ p) from funext (cutoffTest_spatial hT m φ)]
    have hd := φ.contDiff.continuous_fderiv (by simp)
    exact ((rightCutoff hT m).continuous.comp continuous_fst).smul
      ((InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp (by fun_prop))
  have hc : Continuous (testSpatial φ) := by
    have hd := φ.contDiff.continuous_fderiv (by simp)
    exact (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp (by fun_prop)
  have hmeas (m : ℕ) : AEStronglyMeasurable (F m) μ :=
    ((((cutoffTest hT m φ).continuous.sub φ.continuous).pow 2).add
      (((hsp m).sub hc).norm.pow 2)).aestronglyMeasurable
  have hb (m : ℕ) : ∀ᵐ p ∂μ, ‖F m p‖ ≤ ‖φ p‖ ^ 2 + ‖testSpatial φ p‖ ^ 2 := by
    filter_upwards [] with p
    let b := rightCutoff hT m p.1
    have hb₀ : 0 ≤ b := ContDiffBump.nonneg _
    have hb₁ : b ≤ 1 := ContDiffBump.le_one _
    have hab : |b - 1| ≤ 1 := by rw [abs_of_nonpos (sub_nonpos.mpr hb₁)]; linarith
    change ‖(b * φ p - φ p) ^ 2 + ‖testSpatial (cutoffTest hT m φ) p - testSpatial φ p‖ ^ 2‖ ≤ _
    have hdiff : b • testSpatial φ p - testSpatial φ p = (b - 1) • testSpatial φ p := by
      rw [sub_smul, one_smul]
    rw [cutoffTest_spatial, show rightCutoff hT m p.1 = b from rfl, hdiff, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      show b * φ p - φ p = (b - 1) * φ p by ring, mul_pow, mul_pow, ← sq_abs (b - 1),
      ← sq_abs (φ p)]
    rw [Real.norm_eq_abs (b - 1), Real.norm_eq_abs (φ p)]
    have hh := (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hab
    have h₁ := mul_le_mul_of_nonneg_right hh (sq_nonneg |φ p|)
    have h₂ := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖testSpatial φ p‖)
    nlinarith only [h₁, h₂]
  have he : ∀ᵐ p ∂μ, Tendsto (fun m => F m p) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet)] with p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventually_eq_one hT hp.1] with m hm
    change 0 = ((cutoffTest hT m φ p - φ p) ^ 2 +
      ‖testSpatial (cutoffTest hT m φ) p - testSpatial φ p‖ ^ 2)
    rw [cutoffTest_spatial, hm, one_smul, sub_self, norm_zero]
    change 0 = (rightCutoff hT m p.1 * φ p - φ p) ^ 2 + (0 : ℝ) ^ 2
    simp [hm]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence _ hmeas hbase hb he

private theorem memLp_cylinder {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {E : Type*} [NormedAddCommGroup E] {f : Point n → E} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (cylinder Ω T)) := by
  have hcompact : IsCompact (Icc 0 T ×ˢ closure Ω) :=
    isCompact_Icc.prod hΩb.isCompact_closure
  have hsub : cylinder Ω T ⊆ Icc 0 T ×ˢ closure Ω :=
    Set.prod_mono Ioo_subset_Icc_self subset_closure
  have : IsFiniteMeasure (volume.restrict (cylinder Ω T)) :=
    isFiniteMeasure_restrict.2 ((measure_mono hsub).trans_lt hcompact.measure_lt_top).ne
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C <|
    (ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet)).mono fun p hp => hC p (hsub hp)

private theorem integrable_inner_of_memLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α} {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun p => ⟪f p, g p⟫) μ := by
  refine (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p h₁ h₂
  simp only [h₁, h₂]

private theorem toLp_inner_eq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ p, ⟪f p, g p⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p h₁ h₂
  simp only [h₁, h₂]

private theorem norm_toLp_le_of_ae_bound {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ p ∂μ, ‖f p‖ ≤ C * ‖g p‖) :
    ‖hf.toLp f‖ ≤ C * ‖hg.toLp g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1
  rw [mul_pow, norm_sq_toLp, norm_sq_toLp, ← integral_const_mul]
  refine integral_mono_ae (hf.integrable_norm_pow (by norm_num))
    ((hg.integrable_norm_pow (by norm_num)).const_mul (C ^ 2)) ?_
  filter_upwards [h] with p hp
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2 hp

private noncomputable def dampedPrimitive {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a T : ℝ) (f : Point n → E) (p : Point n) : E :=
  exp (a * p.1) • backwardIntegral T (fun q => exp (-a * q.1) • f q) p

private theorem contDiff_dampedPrimitive {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Point n → E} (hf : ContDiff ℝ ∞ f) (a T : ℝ) :
    ContDiff ℝ ∞ (dampedPrimitive a T f) :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul
    (contDiff_backwardIntegral
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul hf) T)

private theorem hasDerivAt_dampedPrimitive {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : Point n → E} (hf : Continuous f)
    (a T : ℝ) (p : Point n) :
    HasDerivAt (fun t => dampedPrimitive a T f (t, p.2))
      (a • dampedPrimitive a T f p - f p) p.1 := by
  have hweight : Continuous (fun q : Point n => exp (-a * q.1)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hderiv := hasDerivAt_backwardIntegral (hweight.smul hf) T p
  have he := (((hasDerivAt_id p.1).const_mul a).exp)
  convert he.smul hderiv using 1
  · rfl
  change a • dampedPrimitive a T f p - f p =
    exp (a * p.1) • -(exp (-a * p.1) • f p) +
      (exp (a * p.1) * (a * 1)) • backwardIntegral T (fun q => exp (-a * q.1) • f q) p
  have hmul : exp (a * p.1) * exp (-a * p.1) = 1 := by
    rw [← exp_add, show a * p.1 + -a * p.1 = 0 by ring, exp_zero]
  rw [dampedPrimitive, smul_smul, mul_one, mul_comm a, smul_neg, smul_smul, hmul,
    one_smul, sub_eq_add_neg, add_comm]

private theorem dampedPrimitive_energy {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : Point n → E} (hf : ContDiff ℝ ∞ f)
    {Ω : Set (Space n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {T : ℝ} (hT : 0 ≤ T) (a : ℝ)
    {k : Space n → ℝ} {K : ℝ} (hk : Measurable k)
    (hkB : ∀ x ∈ Ω, ‖k x‖ ≤ K) (hk₀ : ∀ x ∈ Ω, 0 ≤ k x) :
    a * (∫ p in cylinder Ω T, k p.2 * ‖dampedPrimitive a T f p‖ ^ 2) ≤
      ∫ p in cylinder Ω T, k p.2 * ⟪f p, dampedPrimitive a T f p⟫ := by
  let P := dampedPrimitive a T f
  let μ := (volume : Measure (Point n)).restrict (cylinder Ω T)
  have hP := (contDiff_dampedPrimitive hf a T).continuous
  have hk' : AEStronglyMeasurable (fun p : Point n => k p.2) μ :=
    (hk.comp measurable_snd).aestronglyMeasurable
  have hkB' : ∀ᵐ p ∂μ, ‖k p.2‖ ≤ K :=
    (ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet)).mono fun p hp => hkB p.2 hp.2
  have hP₂ := memLp_cylinder (T := T) hΩ hΩb hP
  have hF₂ := memLp_cylinder (T := T) hΩ hΩb hf.continuous
  have hkP := memLp_weighted hk' hkB' hP₂
  have hi₁ : Integrable (fun p => k p.2 * ‖P p‖ ^ 2) μ := by
    simpa only [real_inner_smul_right, real_inner_self_eq_norm_sq] using
      integrable_inner_of_memLp hP₂ hkP
  have hi₂ : Integrable (fun p => k p.2 * ⟪f p, P p⟫) μ := by
    simpa only [real_inner_smul_right] using integrable_inner_of_memLp hF₂ hkP
  let ν := (volume : Measure ℝ).restrict (Ioo 0 T)
  let η := (volume : Measure (Space n)).restrict Ω
  have hμ : μ = ν.prod η := by
    dsimp [μ, ν, η, cylinder]
    exact (Measure.prod_restrict _ _).symm
  have h₁ : Integrable (fun p => a * (k p.2 * ‖P p‖ ^ 2)) (ν.prod η) :=
    hμ ▸ hi₁.const_mul a
  have h₂ : Integrable (fun p => k p.2 * ⟪f p, P p⟫) (ν.prod η) := hμ ▸ hi₂
  change a * (∫ p, k p.2 * ‖P p‖ ^ 2 ∂μ) ≤ ∫ p, k p.2 * ⟪f p, P p⟫ ∂μ
  rw [← integral_const_mul, hμ, integral_prod_symm _ h₁, integral_prod_symm _ h₂]
  refine integral_mono_ae h₁.integral_prod_right h₂.integral_prod_right ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  have hPc : Continuous (fun t => P (t, x)) := hP.comp (continuous_id.prodMk continuous_const)
  have hfc : Continuous (fun t => f (t, x)) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  let D (t : ℝ) := a * ‖P (t, x)‖ ^ 2 - ⟪f (t, x), P (t, x)⟫
  have hD : Continuous D := (continuous_const.mul (hPc.norm.pow 2)).sub (hfc.inner hPc)
  have hderiv (t : ℝ) : HasDerivAt (fun s => ‖P (s, x)‖ ^ 2 / 2) (D t) t := by
    convert (((hasDerivAt_dampedPrimitive hf.continuous a T (t, x)).norm_sq).div_const 2) using 1
    simp only [D, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (f (t, x)) (P (t, x))]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hD.intervalIntegrable 0 T)
  have hPT : P (T, x) = 0 := by simp [P, dampedPrimitive, backwardIntegral]
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo, hPT, norm_zero] at h
  have hi₁x : Integrable (fun t => a * ‖P (t, x)‖ ^ 2) (volume.restrict (Ioo 0 T)) :=
    (((hPc.norm.pow 2).intervalIntegrable 0 T).1.mono_set Ioo_subset_Ioc_self).const_mul a
  have hi₂x : Integrable (fun t => ⟪f (t, x), P (t, x)⟫) (volume.restrict (Ioo 0 T)) :=
    (((hfc.inner (𝕜 := ℝ) hPc).intervalIntegrable 0 T).1.mono_set Ioo_subset_Ioc_self)
  change (∫ t in Ioo 0 T, a * ‖P (t, x)‖ ^ 2 - ⟪f (t, x), P (t, x)⟫) = _ at h
  rw [integral_sub hi₁x hi₂x, integral_const_mul] at h
  simp_rw [mul_left_comm a (k x), integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (hk₀ x hx)
  change a * (∫ t in Ioo 0 T, ‖P (t, x)‖ ^ 2) ≤ ∫ t in Ioo 0 T, ⟪f (t, x), P (t, x)⟫
  nlinarith only [h, sq_nonneg ‖P (0, x)‖]

private theorem dampedPrimitive_norm {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : Point n → E} (hf : ContDiff ℝ ∞ f)
    {Ω : Set (Space n)} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {T : ℝ} (hT : 0 ≤ T) {a : ℝ} (ha : 0 < a) :
    let μ := volume.restrict (cylinder Ω T)
    let hF : MemLp f 2 μ := memLp_cylinder hΩ hΩb hf.continuous
    let hP : MemLp (dampedPrimitive a T f) 2 μ :=
      memLp_cylinder hΩ hΩb (contDiff_dampedPrimitive hf a T).continuous
    ‖hP.toLp (dampedPrimitive a T f)‖ ≤ ‖hF.toLp f‖ / a := by
  intro μ hF hP
  let P := dampedPrimitive a T f
  have h := dampedPrimitive_energy hf hΩ hΩb hT a (k := fun _ => 1) (K := 1)
    measurable_const (fun _ _ => by simp) (fun _ _ => zero_le_one)
  simp only [one_mul] at h
  change a * (∫ p, ‖P p‖ ^ 2 ∂μ) ≤ ∫ p, ⟪f p, P p⟫ ∂μ at h
  rw [← norm_sq_toLp hP, ← toLp_inner_eq hF hP] at h
  have hc := real_inner_le_norm (hF.toLp f) (hP.toLp P)
  apply (le_div_iff₀ ha).2
  by_cases hz : ‖hP.toLp P‖ = 0
  · change ‖hP.toLp P‖ * a ≤ _
    rw [hz, zero_mul]
    exact norm_nonneg _
  · have hp : 0 < ‖hP.toLp P‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    refine le_of_mul_le_mul_right ?_ hp
    nlinarith only [h, hc]

private theorem testSpatial_contDiff {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    (φ : 𝓓(U, ℝ)) : ContDiff ℝ ∞ (testSpatial φ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := φ.contDiff.fderiv_right (by simp)
  have h : ContDiff ℝ ∞ (fun p => (fderiv ℝ φ p).comp
      (ContinuousLinearMap.inr ℝ ℝ (Space n))) := by
    fun_prop
  let R := (InnerProductSpace.toDual ℝ (Space n)).symm.toContinuousLinearEquiv
  exact R.toContinuousLinearMap.contDiff.comp h

private noncomputable def weightTest {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    (a : ℝ) (φ : 𝓓(U, ℝ)) : 𝓓(U, ℝ) where
  toFun p := exp (a * p.1) * φ p
  contDiff' := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.mul_left
  tsupport_subset' := tsupport_mul_subset_right.trans φ.tsupport_subset

private theorem weightTest_spatial {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    (a : ℝ) (φ : 𝓓(U, ℝ)) (p : Point n) :
    testSpatial (weightTest a φ) p = exp (a * p.1) • testSpatial φ p := by
  rw [testSpatial_eq, testSpatial_eq]
  change gradient (exp (a * p.1) • (fun x => φ (p.1, x))) p.2 = _
  have hd : Differentiable ℝ (fun x => φ (p.1, x)) :=
    (φ.contDiff.differentiable (by simp)).comp
      ((differentiable_const (c := p.1)).prodMk differentiable_id)
  unfold gradient
  rw [fderiv_const_smul hd.differentiableAt, map_smul]

private theorem norm_Lp_le_of_ae_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α}
    (v : Lp E 2 μ) {g : α → E} (hg : MemLp g 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ᵐ p ∂μ, ‖v p‖ ≤ C * ‖g p‖) :
    ‖v‖ ≤ C * ‖hg.toLp g‖ := by
  simpa only [Lp.toLp_coeFn] using norm_toLp_le_of_ae_bound (Lp.memLp v) hg hC hle

-- The backward primitive controls the density while the diffusion term is nonnegative.
private theorem dampedTest_form {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 ≤ T)
    {k : Space n → ℝ} {K : ℝ} (hk : Measurable k) (hK : ∀ x ∈ Ω, ‖k x‖ ≤ K)
    (hk₀ : ∀ x ∈ Ω, 0 ≤ k x) (hK₀ : 0 ≤ K)
    {c : ℝ → ℝ} {C : ℝ} (hC₀ : 0 ≤ C)
    (hc : AEStronglyMeasurable (fun p : Point n => c p.1) (volume.restrict (cylinder Ω T)))
    (hC : ∀ᵐ p ∂volume.restrict (cylinder Ω T), ‖c p.1‖ ≤ C)
    (φ : 𝓓(weakRegion hΩ T, ℝ)) :
    let μ := (volume : Measure (Point n)).restrict (cylinder Ω T)
    let hk' : AEStronglyMeasurable (fun p : Point n => k p.2) μ :=
      (hk.comp measurable_snd).aestronglyMeasurable
    let hK' : ∀ᵐ p ∂μ, ‖k p.2‖ ≤ K :=
      (ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet)).mono fun p hp => hK p.2 hp.2
    let a := C + 1
    let w := weakVector hk' hK' hc hC (cutPrimitive (weightTest (-2 * a) φ))
    let v := testGraph μ φ
    (exp (-a * T) ^ 2 / a) * ‖v.fst‖ ^ 2 ≤ ⟪v, w⟫ ∧
      ‖w‖ ≤ (1 + C / a + K / a) * ‖v‖ := by
  intro μ hk' hK' a w v
  let b (p : Point n) := exp (-a * p.1)
  let F (p : Point n) := b p * φ p
  let G (p : Point n) := b p • testSpatial φ p
  let P := dampedPrimitive a T F
  let Q := dampedPrimitive a T G
  let ψ := cutPrimitive (weightTest (-2 * a) φ)
  have ha : 0 < a := by dsimp [a]; linarith
  have hmem : ∀ᵐ p ∂μ, p ∈ cylinder Ω T :=
    ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet)
  have hb : ContDiff ℝ ∞ b := Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  have hF : ContDiff ℝ ∞ F := hb.mul φ.contDiff
  have hG : ContDiff ℝ ∞ G := hb.smul (testSpatial_contDiff φ)
  have hF₂ := memLp_cylinder (T := T) hΩ hΩb hF.continuous
  have hG₂ := memLp_cylinder (T := T) hΩ hΩb hG.continuous
  have hP₂ := memLp_cylinder (T := T) hΩ hΩb (contDiff_dampedPrimitive hF a T).continuous
  have hQ₂ := memLp_cylinder (T := T) hΩ hΩb (contDiff_dampedPrimitive hG a T).continuous
  have hPN : ‖hP₂.toLp P‖ ≤ ‖hF₂.toLp F‖ / a := dampedPrimitive_norm hF hΩ hΩb hT ha
  have hQN : ‖hQ₂.toLp Q‖ ≤ ‖hG₂.toLp G‖ / a := dampedPrimitive_norm hG hΩ hΩb hT ha
  have hbhi (p : Point n) (hp : p ∈ cylinder Ω T) : b p ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hp.1.1.le)
  have hblo (p : Point n) (hp : p ∈ cylinder Ω T) : exp (-a * T) ≤ b p :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp.1.2.le (neg_nonpos.mpr ha.le))
  have hbpos (p : Point n) : 0 < b p := exp_pos _
  have he (p : Point n) : exp (-2 * a * p.1) = b p * b p := by
    rw [← exp_add]
    congr 1
    ring
  have hcancel (p : Point n) : b p * exp (a * p.1) = 1 := by
    change exp (-a * p.1) * exp (a * p.1) = 1
    rw [← exp_add, show -a * p.1 + a * p.1 = 0 by ring, exp_zero]
  have hψ (p : Point n) (hp : p ∈ cylinder Ω T) :
      ψ p = b p * P p ∧ timeDerivative ψ p = -(b p * F p) ∧
        testSpatial ψ p = b p • Q p := by
    have hp' := Ioo_subset_Icc_self hp.1
    have ht : leftCutoff T p.1 = 1 := (leftCutoff_locally_one hp').eq_of_nhds
    refine ⟨?_, ?_, ?_⟩
    · change leftCutoff T p.1 * backwardIntegral T (weightTest (-2 * a) φ) p =
        b p * (exp (a * p.1) * backwardIntegral T (fun q => b q * F q) p)
      rw [ht, one_mul, ← mul_assoc, hcancel, one_mul]
      apply congrArg (fun f => backwardIntegral T f p)
      funext q
      change exp (-2 * a * q.1) * φ q = b q * (b q * φ q)
      rw [he, mul_assoc]
    · rw [cutPrimitive_time _ _ hp']
      change -(exp (-2 * a * p.1) * φ p) = -(b p * (b p * φ p))
      rw [he, mul_assoc]
    · rw [cutPrimitive_spatial _ _ hp']
      change backwardIntegral T (testSpatial (weightTest (-2 * a) φ)) p =
        b p • (exp (a * p.1) • backwardIntegral T (fun q => b q • G q) p)
      rw [smul_smul, hcancel, one_smul]
      apply congrArg (fun f => backwardIntegral T f p)
      funext q
      rw [weightTest_spatial, he]
      change (b q * b q) • testSpatial φ q = b q • (b q • testSpatial φ q)
      rw [mul_smul]
  have hreaction : Integrable (fun p => c p.1 * ⟪F p, P p⟫) μ := by
    simpa only [real_inner_smul_right] using
      integrable_inner_of_memLp hF₂ (memLp_weighted hc hC hP₂)
  have hdiffusion : Integrable (fun p => k p.2 * ⟪G p, Q p⟫) μ := by
    simpa only [real_inner_smul_right] using
      integrable_inner_of_memLp hG₂ (memLp_weighted hk' hK' hQ₂)
  have hpair : ⟪v, w⟫ =
      ‖hF₂.toLp F‖ ^ 2 + (∫ p, k p.2 * ⟪G p, Q p⟫ ∂μ) - ∫ p, c p.1 * ⟪F p, P p⟫ ∂μ := by
    have hsum : Integrable (fun p => ‖F p‖ ^ 2 + k p.2 * ⟪G p, Q p⟫) μ :=
      (hF₂.integrable_norm_pow (by norm_num)).add hdiffusion
    change ⟪v, weakVector hk' hK' hc hC ψ⟫ = _
    rw [weakVector_pair hk' hK' hc hC, norm_sq_toLp hF₂,
      ← integral_add (hF₂.integrable_norm_pow (by norm_num)) hdiffusion,
      ← integral_sub hsum hreaction]
    apply integral_congr_ae
    filter_upwards [(test_memLp φ μ).coeFn_toLp, (spatial_memLp φ μ).coeFn_toLp, hmem]
      with p hv₁ hv₂ hp
    obtain ⟨hψ₁, hψ₂, hψ₃⟩ := hψ p hp
    change v.fst p = φ p at hv₁
    change v.snd p = testSpatial φ p at hv₂
    rw [hv₁, hv₂, hψ₁, hψ₂, hψ₃]
    simp only [F, G, real_inner_smul_left, real_inner_smul_right, Real.inner_apply,
      Real.norm_eq_abs, sq_abs]
    ring
  have hdiffusion₀ : 0 ≤ ∫ p, k p.2 * ⟪G p, Q p⟫ ∂μ := by
    have h := dampedPrimitive_energy hG hΩ hΩb hT a hk hK hk₀
    refine (mul_nonneg ha.le (integral_nonneg_of_ae ?_)).trans h
    exact hmem.mono fun p hp => mul_nonneg (hk₀ _ hp.2) (sq_nonneg _)
  have hPweight := memLp_weighted hc hC hP₂
  have hreact : (∫ p, c p.1 * ⟪F p, P p⟫ ∂μ) ≤ C * (‖hF₂.toLp F‖ ^ 2 / a) := by
    have hn := norm_toLp_le_of_ae_bound hPweight hP₂ hC₀ (hC.mono fun p hp => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    rw [show (∫ p, c p.1 * ⟪F p, P p⟫ ∂μ) = ⟪hF₂.toLp F, hPweight.toLp _⟫ by
      rw [toLp_inner_eq]
      simp only [real_inner_smul_right]
      rfl]
    calc
      _ ≤ ‖hF₂.toLp F‖ * ‖hPweight.toLp _‖ := real_inner_le_norm _ _
      _ ≤ ‖hF₂.toLp F‖ * (C * (‖hF₂.toLp F‖ / a)) :=
        mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left hPN hC₀)) (norm_nonneg _)
      _ = _ := by ring
  have hflo : exp (-a * T) * ‖v.fst‖ ≤ ‖hF₂.toLp F‖ := by
    apply (sq_le_sq₀ (mul_nonneg (exp_nonneg _) (norm_nonneg _)) (norm_nonneg _)).1
    change (exp (-a * T) * ‖(test_memLp φ μ).toLp (φ : Point n → ℝ)‖) ^ 2 ≤ _
    rw [mul_pow, norm_sq_toLp, norm_sq_toLp, ← integral_const_mul]
    apply integral_mono_ae (((test_memLp φ μ).integrable_norm_pow (by norm_num)).const_mul _)
      (hF₂.integrable_norm_pow (by norm_num))
    filter_upwards [hmem] with p hp
    change exp (-a * T) ^ 2 * ‖φ p‖ ^ 2 ≤ ‖b p * φ p‖ ^ 2
    rw [norm_mul, Real.norm_eq_abs (b p), abs_of_pos (hbpos p), ← mul_pow]
    exact (sq_le_sq₀ (by positivity) (by positivity)).2
      (mul_le_mul_of_nonneg_right (hblo p hp) (norm_nonneg _))
  constructor
  · have hcoef : 1 - C / a = 1 / a := by field_simp; dsimp [a]; ring
    have hg := (sq_le_sq₀ (mul_nonneg (exp_nonneg _) (norm_nonneg _)) (norm_nonneg _)).2 hflo
    calc
      _ = (exp (-a * T) * ‖v.fst‖) ^ 2 / a := by ring
      _ ≤ ‖hF₂.toLp F‖ ^ 2 / a := div_le_div_of_nonneg_right hg ha.le
      _ = ‖hF₂.toLp F‖ ^ 2 - C * (‖hF₂.toLp F‖ ^ 2 / a) := by
        calc
          _ = (1 / a) * ‖hF₂.toLp F‖ ^ 2 := by ring
          _ = _ := by rw [← hcoef]; ring
      _ ≤ ⟪v, w⟫ := by linarith only [hpair, hreact, hdiffusion₀]
  · let X := scalarTestLp μ (timeDerivative ψ)
    let Y := mulLp hc hC (scalarTestLp μ ψ)
    let Z := mulLp hk' hK' (testGraph μ ψ).snd
    have hX : ‖X‖ ≤ ‖hF₂.toLp F‖ := by
      apply (norm_Lp_le_of_ae_bound X hF₂ zero_le_one ?_).trans_eq (one_mul _)
      filter_upwards [(test_memLp (timeDerivative ψ) μ).coeFn_toLp, hmem] with p hx hp
      change X p = timeDerivative ψ p at hx
      rw [hx, (hψ p hp).2.1, norm_neg, norm_mul, Real.norm_eq_abs (b p), abs_of_pos (hbpos p)]
      exact mul_le_mul_of_nonneg_right (hbhi p hp) (norm_nonneg _)
    have hY : ‖Y‖ ≤ C * ‖hP₂.toLp P‖ := by
      apply norm_Lp_le_of_ae_bound Y hP₂ hC₀
      filter_upwards [mulLp_ae hc hC (test_memLp ψ μ).coeFn_toLp, hmem, hC] with p hy hp hcp
      change Y p = c p.1 • ψ p at hy
      rw [hy, (hψ p hp).1, norm_smul, norm_mul, Real.norm_eq_abs (b p), abs_of_pos (hbpos p)]
      exact mul_le_mul hcp (mul_le_of_le_one_left (norm_nonneg _) (hbhi p hp))
        (mul_nonneg (hbpos p).le (norm_nonneg _)) hC₀
    have hZ : ‖Z‖ ≤ K * ‖hQ₂.toLp Q‖ := by
      apply norm_Lp_le_of_ae_bound Z hQ₂ hK₀
      filter_upwards [mulLp_ae hk' hK' (spatial_memLp ψ μ).coeFn_toLp, hmem] with p hz hp
      change Z p = k p.2 • testSpatial ψ p at hz
      rw [hz, (hψ p hp).2.2, norm_smul, norm_smul, Real.norm_eq_abs (b p), abs_of_pos (hbpos p)]
      exact mul_le_mul (hK _ hp.2) (mul_le_of_le_one_left (norm_nonneg _) (hbhi p hp))
        (mul_nonneg (hbpos p).le (norm_nonneg _)) hK₀
    have hFN : ‖hF₂.toLp F‖ ≤ ‖v‖ := by
      refine (norm_toLp_le_of_ae_bound hF₂ (test_memLp φ μ) zero_le_one ?_).trans ?_
      · filter_upwards [hmem] with p hp
        change ‖b p * φ p‖ ≤ _
        rw [norm_mul, Real.norm_eq_abs (b p), abs_of_pos (hbpos p)]
        exact mul_le_mul_of_nonneg_right (hbhi p hp) (norm_nonneg _)
      · rw [one_mul]
        change ‖v.fst‖ ≤ ‖v‖
        exact WithLp.norm_fst_le _ v
    have hGN : ‖hG₂.toLp G‖ ≤ ‖v‖ := by
      refine (norm_toLp_le_of_ae_bound hG₂ (spatial_memLp φ μ) zero_le_one ?_).trans ?_
      · filter_upwards [hmem] with p hp
        change ‖b p • testSpatial φ p‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs (b p), abs_of_pos (hbpos p)]
        exact mul_le_mul_of_nonneg_right (hbhi p hp) (norm_nonneg _)
      · rw [one_mul]
        change ‖v.snd‖ ≤ ‖v‖
        exact WithLp.norm_snd_le _ v
    have hw : ‖w‖ ≤ ‖w.fst‖ + ‖w.snd‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).1
      rw [WithLp.prod_norm_sq_eq_of_L2]
      nlinarith only [mul_nonneg (norm_nonneg w.fst) (norm_nonneg w.snd)]
    have hf : ‖w.fst‖ ≤ ‖hF₂.toLp F‖ + C * (‖hF₂.toLp F‖ / a) := by
      change ‖-X - Y‖ ≤ _
      calc
        _ ≤ ‖-X‖ + ‖Y‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_neg]
          exact add_le_add hX (hY.trans (mul_le_mul_of_nonneg_left hPN hC₀))
    have hg : ‖w.snd‖ ≤ K * (‖hG₂.toLp G‖ / a) :=
      hZ.trans (mul_le_mul_of_nonneg_left hQN hK₀)
    calc
      _ ≤ _ := hw
      _ ≤ (‖hF₂.toLp F‖ + C * (‖hF₂.toLp F‖ / a)) + K * (‖hG₂.toLp G‖ / a) :=
        add_le_add hf hg
      _ ≤ (‖v‖ + C * (‖v‖ / a)) + K * (‖v‖ / a) := add_le_add
        (add_le_add hFN (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hFN ha.le) hC₀))
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hGN ha.le) hK₀)
      _ = _ := by ring

private theorem spatial_inner_eq {n : ℕ} {U : TopologicalSpace.Opens (Point n)}
    (φ : 𝓓(U, ℝ)) (p : Point n) (e : Space n) :
    ⟪testSpatial φ p, e⟫ = fderiv ℝ φ p (0, e) := by
  rw [testSpatial, InnerProductSpace.toDual_symm_apply]
  rfl

private theorem graph_gradient_zero {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    (hΩ : IsOpen Ω) {v : Graph n (volume.restrict (cylinder Ω T))}
    (hv : v ∈ dirichletGraph hΩ T) (hz : v.fst = 0) : v.snd = 0 := by
  let U := cylinder Ω T
  let μ := (volume : Measure (Point n)).restrict U
  have hU : IsOpen U := isOpen_Ioo.prod hΩ
  have hcoord (i : Fin n) : ∀ᵐ p ∂μ, v.snd p i = 0 := by
    let e := EuclideanSpace.single i (1 : ℝ)
    let f (p : Point n) := v.snd p i
    have hf : MemLp f 2 μ := by
      refine (Lp.memLp v.snd).of_le_mul (c := 1) ?_ ?_
      · exact (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable v.snd)
      · exact Eventually.of_forall fun p => by simpa using PiLp.norm_apply_le (v.snd p) i
    have ha : ∀ᵐ p ∂μ, p ∈ U → f p = 0 := by
      apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hf.locallyIntegrable (by norm_num)).locallyIntegrableOn U)
      intro ψ hψ hψc hψs
      let θ : 𝓓((⟨U, hU⟩ : TopologicalSpace.Opens (Point n)), ℝ) :=
        ⟨ψ, hψ, hψc, hψs⟩
      let dθ : 𝓓((⟨U, hU⟩ : TopologicalSpace.Opens (Point n)), ℝ) :=
        TestFunction.lineDerivCLM ℝ (0, e) θ
      have hdθ (p : Point n) : dθ p = fderiv ℝ ψ p (0, e) := by
        rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
        exact (hψ.differentiable (by simp) p).lineDeriv_eq_fderiv
      have hgrad : MemLp (fun p => ψ p • e) 2 μ :=
        (continuous_id.smul continuous_const).comp hψ.continuous |>.memLp_of_hasCompactSupport
          (hψc.smul_right)
      let q := hgrad.toLp (fun p => ψ p • e)
      let d := scalarTestLp μ dθ
      have hpairs (φ : 𝓓(testRegion hΩ, ℝ)) :
          ⟪(testGraph μ φ).snd, q⟫ = -⟪(testGraph μ φ).fst, d⟫ := by
        change ⟪(spatial_memLp φ μ).toLp _, hgrad.toLp _⟫ =
          -⟪(test_memLp φ μ).toLp _, (test_memLp dθ μ).toLp _⟫
        rw [toLp_inner_eq, toLp_inner_eq]
        simp_rw [real_inner_smul_right, spatial_inner_eq, Real.inner_apply, hdθ]
        have hzero₁ (p : Point n) (hp : p ∉ U) : ψ p * fderiv ℝ φ p (0, e) = 0 := by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hψs h)), zero_mul]
        have hzero₂ (p : Point n) (hp : p ∉ U) : fderiv ℝ ψ p (0, e) * φ p = 0 := by
          rw [← hdθ, image_eq_zero_of_notMem_tsupport (fun h => hp (dθ.tsupport_subset h)),
            zero_mul]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero₁,
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun p hp => by
            rw [mul_comm, hzero₂ p hp])]
        have hcont : Continuous (fun p : Point n => ψ p * fderiv ℝ φ p (0, e)) :=
          hψ.continuous.mul ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
        rw [show (fun p : Point n => φ p * fderiv ℝ ψ p (0, e)) =
          (fun p => fderiv ℝ ψ p (0, e) * φ p) from funext fun _ => mul_comm _ _]
        have : Measure.IsAddHaarMeasure (volume : Measure (Point n)) := by
          rw [Measure.volume_eq_prod]
          infer_instance
        have hi : Integrable (fun p : Point n => dθ p * φ p) volume :=
          (dθ.continuous.mul φ.continuous).integrable_of_hasCompactSupport
            dθ.hasCompactSupport.mul_right
        have hi' : Integrable (fun p : Point n => fderiv ℝ ψ p (0, e) * φ p) volume := by
          simpa only [hdθ] using hi
        exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
          (μ := volume) (f := ψ) (g := φ) (v := (0, e)) hi'
          (hcont.integrable_of_hasCompactSupport hψc.mul_right)
          ((hψ.continuous.mul φ.continuous).integrable_of_hasCompactSupport hψc.mul_right)
          (fun p _ => hψ.differentiable (by simp) p)
          (fun p _ => φ.contDiff.differentiable (by simp) p)
      have hpair : ⟪v.snd, q⟫ = -⟪v.fst, d⟫ := by
        have hclosed : IsClosed {w : Graph n μ | ⟪w.snd, q⟫ = -⟪w.fst, d⟫} :=
          isClosed_eq (by fun_prop) (by fun_prop)
        exact closure_minimal (by rintro _ ⟨φ, rfl⟩; exact hpairs φ) hclosed hv
      rw [hz, inner_zero_left, neg_zero, L2.inner_def] at hpair
      refine (integral_congr_ae ?_).trans hpair
      filter_upwards [hgrad.coeFn_toLp] with p hp
      change q p = ψ p • e at hp
      rw [hp, real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp [f, smul_eq_mul]
    filter_upwards [ha, ae_restrict_mem hU.measurableSet] with p hp hpU using hp hpU
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hcoord, Lp.coeFn_zero (E := Space n) (p := 2) (μ := μ)]
    with p hp hz
  rw [hz]
  exact PiLp.ext fun i => hp i

private theorem graph_value_zero {n : ℕ} {Ω : Set (Space n)} {T : ℝ} (hΩ : IsOpen Ω)
    (hT : 0 < T) {v : Graph n (volume.restrict (cylinder Ω T))}
    (hv : v ∈ dirichletGraph hΩ T)
    (W : 𝓓(weakRegion hΩ T, ℝ) → Graph n (volume.restrict (cylinder Ω T)))
    (hW : ∀ ψ, ⟪v, W ψ⟫ = 0) {δ D : ℝ} (hδ : 0 < δ)
    (hbound : ∀ φ : 𝓓(weakRegion hΩ T, ℝ), ∃ ψ : 𝓓(weakRegion hΩ T, ℝ),
      let w := testGraph (volume.restrict (cylinder Ω T)) φ
      δ * ‖w.fst‖ ^ 2 ≤ ⟪w, W ψ⟫ ∧ ‖W ψ‖ ≤ D * ‖w‖) :
    v.fst = 0 := by
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp (weakGraph_dense hΩ hT hv)
  choose φ hφ using ha
  have hle (m : ℕ) : δ * ‖(a m).fst‖ ^ 2 ≤ ‖a m - v‖ * (D * ‖a m‖) := by
    obtain ⟨ψ, h₁, h₂⟩ := hbound (φ m)
    change δ * ‖(testGraph (volume.restrict (cylinder Ω T)) (φ m)).fst‖ ^ 2 ≤ _ at h₁
    change ‖W ψ‖ ≤ D * ‖testGraph (volume.restrict (cylinder Ω T)) (φ m)‖ at h₂
    rw [hφ m] at h₁ h₂
    calc
      _ ≤ ⟪a m, W ψ⟫ := h₁
      _ = ⟪a m - v, W ψ⟫ := by rw [inner_sub_left, hW, sub_zero]
      _ ≤ ‖a m - v‖ * ‖W ψ‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
  have hfst := ((WithLp.continuous_fst 2 _ _).tendsto v).comp hlim
  have hl : Tendsto (fun m => δ * ‖(a m).fst‖ ^ 2) atTop (𝓝 (δ * ‖v.fst‖ ^ 2)) :=
    tendsto_const_nhds.mul (hfst.norm.pow 2)
  have hr : Tendsto (fun m => ‖a m - v‖ * (D * ‖a m‖)) atTop (𝓝 0) := by
    simpa using ((hlim.sub (tendsto_const_nhds (x := v))).norm.mul
      ((tendsto_const_nhds (x := D)).mul hlim.norm))
  have h := le_of_tendsto_of_tendsto' hl hr hle
  have hz : ‖v.fst‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h hδ) (sq_nonneg _)
  exact norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hz))

private theorem weakSolution_unique {n : ℕ} {Ω : Set (Space n)} {T : ℝ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hT : 0 < T)
    {k : Space n → ℝ} (hk : Measurable k)
    {k₀ K : ℝ} (hk₀ : 0 < k₀) (hK : ∀ x ∈ Ω, k₀ ≤ k x ∧ k x ≤ K)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 T)) {y₀ : Space n → ℝ}
    {y₁ y₂ : ℝ → Space n → ℝ} {g₁ g₂ : ℝ → Space n → Space n}
    (hs₁ : IsWeakSolution Ω k c y₀ T y₁ g₁)
    (hs₂ : IsWeakSolution Ω k c y₀ T y₂ g₂) :
    Function.uncurry y₁ =ᵐ[volume.restrict (cylinder Ω T)] Function.uncurry y₂ ∧
      Function.uncurry g₁ =ᵐ[volume.restrict (cylinder Ω T)] Function.uncurry g₂ := by
  let μ := (volume : Measure (Point n)).restrict (cylinder Ω T)
  let v₁ : Graph n μ := WithLp.toLp 2
    (hs₁.1.1.toLp (Function.uncurry y₁), hs₁.1.2.1.toLp (Function.uncurry g₁))
  let v₂ : Graph n μ := WithLp.toLp 2
    (hs₂.1.1.toLp (Function.uncurry y₂), hs₂.1.2.1.toLp (Function.uncurry g₂))
  let v := v₁ - v₂
  have hv : v ∈ dirichletGraph hΩ T := (dirichletGraph hΩ T).sub_mem
    (mem_graph_of_energy hΩ hs₁.1) (mem_graph_of_energy hΩ hs₂.1)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let C := max C₀ 0
  let K' := max K 0
  have hCpos : 0 ≤ C := le_max_right _ _
  have hKpos : 0 ≤ K' := le_max_right _ _
  have hKbound (x : Space n) (hx : x ∈ Ω) : ‖k x‖ ≤ K' := by
    obtain ⟨hl, hu⟩ := hK x hx
    rw [Real.norm_eq_abs, abs_of_pos (hk₀.trans_le hl)]
    exact hu.trans (le_max_left _ _)
  have hkpos (x : Space n) (hx : x ∈ Ω) : 0 ≤ k x := hk₀.le.trans (hK x hx).1
  have hmem : ∀ᵐ p ∂μ, p ∈ cylinder Ω T :=
    ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet)
  have hk' : AEStronglyMeasurable (fun p : Point n => k p.2) μ :=
    (hk.comp measurable_snd).aestronglyMeasurable
  have hK' : ∀ᵐ p ∂μ, ‖k p.2‖ ≤ K' := hmem.mono fun p hp => hKbound p.2 hp.2
  have hc' : AEStronglyMeasurable (fun p : Point n => c p.1) μ := by
    have hcont : ContinuousOn (fun p : Point n => c p.1) (cylinder Ω T) :=
      hc.comp continuous_fst.continuousOn fun _ hp => Ioo_subset_Icc_self hp.1
    exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod hΩ.measurableSet)
  have hC : ∀ᵐ p ∂μ, ‖c p.1‖ ≤ C := hmem.mono fun p hp =>
    (hC₀ p.1 (Ioo_subset_Icc_self hp.1)).trans (le_max_left _ _)
  let W := weakVector (U := weakRegion hΩ T) hk' hK' hc' hC
  have hsol (φ : 𝓓(weakRegion hΩ T, ℝ)) (w : Graph n μ)
      {y : ℝ → Space n → ℝ} {g : ℝ → Space n → Space n}
      (hy : ⇑w.fst =ᵐ[μ] Function.uncurry y) (hg : ⇑w.snd =ᵐ[μ] Function.uncurry g)
      (hs : IsWeakSolution Ω k c y₀ T y g) :
      ⟪w, W φ⟫ = ∫ x in Ω, y₀ x * φ (0, x) := by
    have ht : IsTestFunction (Iio T ×ˢ Ω) (Function.curry φ) := by
      unfold IsTestFunction
      simp only [Function.uncurry_curry]
      refine ⟨φ.contDiff, φ.hasCompactSupport, ?_⟩
      change tsupport (φ : Point n → ℝ) ⊆ (weakRegion hΩ T : Set (Point n))
      exact φ.tsupport_subset
    have heq := hs.2 (Function.curry φ) ht
    simp only [Function.curry] at heq
    change ⟪w, weakVector hk' hK' hc' hC φ⟫ = _
    rw [weakVector_pair hk' hK' hc' hC, ← heq]
    apply integral_congr_ae
    filter_upwards [hy, hg] with p hpy hpg
    change _ = -(y p.1 p.2 * deriv (fun t => φ (t, p.2)) p.1) +
      k p.2 * ⟪g p.1 p.2, gradient (fun x => φ (p.1, x)) p.2⟫ -
        c p.1 * y p.1 p.2 * φ p
    rw [hpy, hpg, timeDerivative_eq, testSpatial_eq]
    rfl
  have hW (φ : 𝓓(weakRegion hΩ T, ℝ)) : ⟪v, W φ⟫ = 0 := by
    rw [show v = v₁ - v₂ from rfl, inner_sub_left,
      hsol φ v₁ hs₁.1.1.coeFn_toLp hs₁.1.2.1.coeFn_toLp hs₁,
      hsol φ v₂ hs₂.1.1.coeFn_toLp hs₂.1.2.1.coeFn_toLp hs₂, sub_self]
  let a := C + 1
  have ha : 0 < a := by dsimp [a]; linarith
  have hf : v.fst = 0 := graph_value_zero hΩ hT hv W hW
    (δ := exp (-a * T) ^ 2 / a) (D := 1 + C / a + K' / a) (by positivity) fun φ =>
      ⟨cutPrimitive (weightTest (-2 * a) φ),
        dampedTest_form hΩ hΩb hT.le hk hKbound hkpos hKpos hCpos hc' hC φ⟩
  have hg := graph_gradient_zero hΩ hv hf
  have hfeq : v₁.fst = v₂.fst := sub_eq_zero.mp hf
  have hgeq : v₁.snd = v₂.snd := sub_eq_zero.mp hg
  exact ⟨hs₁.1.1.coeFn_toLp.symm.trans
      ((EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 μ => (z : Point n → ℝ)) hfeq)).trans
        hs₂.1.1.coeFn_toLp),
    hs₁.1.2.1.coeFn_toLp.symm.trans
      ((EventuallyEq.of_eq (congrArg (fun z : Lp (Space n) 2 μ => (z : Point n → Space n))
        hgeq)).trans hs₂.1.2.1.coeFn_toLp)⟩

/-- **Well-posedness of the tumor-density state equation.** Let the model `M` satisfy (i)–(ii)
(`Model.Hypotheses`: `Ω ⊆ ℝⁿ` bounded and open, `k` measurable with `0 < k₀ ≤ k ≤ k₁` on `Ω`,
`y₀ ∈ L²(Ω)`, `d(s) (s - s_m) < 0` for `s ≠ s_m`, `d` Lipschitz on each `[-a, a]`, `M₀ > 0`,
`T > 0`). Then for every supply `u ∈ L²(0, T)` the state equation
`y_t - ∇ · (k ∇y) = d(s(t)) y` in `Q = (0, T) × Ω`, `y = 0` on `∂Ω`, `y(0) = y₀`, with
`s(t) = ∫₀ᵗ e^{-M₀ (t - τ)} u(τ) dτ`, has a weak solution `(y, g)` in `L²(0, T; H¹₀(Ω))`
(`Model.IsState`), and any two weak solutions agree, together with their spatial gradients, almost
everywhere on `Q`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Lemma 2,
https://doi.org/10.48550/arXiv.2407.08345. -/
public theorem existsUnique_isState {n : ℕ} (M : Model n) (hM : M.Hypotheses)
    {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 M.T))) :
    (∃ y g, M.IsState u y g) ∧
      ∀ y₁ g₁ y₂ g₂, M.IsState u y₁ g₁ → M.IsState u y₂ g₂ →
        Function.uncurry y₁ =ᵐ[volume.restrict (cylinder M.Ω M.T)] Function.uncurry y₂ ∧
          Function.uncurry g₁ =ᵐ[volume.restrict (cylinder M.Ω M.T)] Function.uncurry g₂
    := by
  obtain ⟨k₀, K, hk₀, hK⟩ := hM.k_bounds
  have hc := continuousOn_reaction hM hu
  exact ⟨exists_weakSolution hM.isOpen_Ω hM.T_pos.le hM.measurable_k hk₀ hK hc hM.memLp_y₀,
    fun _ _ _ _ h₁ h₂ => weakSolution_unique hM.isOpen_Ω hM.isBounded_Ω hM.T_pos
      hM.measurable_k hk₀ hK hc h₁ h₂⟩

end WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted
