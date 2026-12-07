/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateDamageControl
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Semicontinuity.Basic

/-! Tests for the lactate–damage tumour model.

* `disk` is a bounded `C²` domain (the open unit disk of `ℝ²`) whose defining function is also `C³`
  (`disk_contDiff_three`), and `model₀` on it satisfies
  every hypothesis (H1)–(H9) (`model₀_hypotheses`), with the source's logarithmic potential
  `β̂(r) = r log r + (1 - r) log (1 - r) + log 2` on `[0, 1]` (`+∞` elsewhere), whose derivative
  `β(r) = log r - log (1 - r)` tends to `∓∞` at the endpoints; `cost₀` satisfies (H10)–(H12) and
  `adm₀` the conditions on the admissible set, which contains the zero control.
* `state₀`, the constant state `(φ, σ, u, z) = (0, 0, 0, 1/2)`, is a weak solution for the zero
  control (`isWeakSolution_state₀`). This joint witness is degenerate: a spatially and temporally
  constant state of a model whose rates, forcing and data vanish, with `β(1/2) + π(1/2) = 0`.
  Its cost is `0`.
* `state₀` satisfies `Model.EnergyBound 1` with zero witnesses for the further weak derivatives
  (`energyBound_state₀`): every norm vanishes except `‖z‖_{L²(Q)}` and `‖z‖_{L^∞(0,T;L²)}`, both
  `π^{1/2} / 2 < 1` (`l2Q_state₀_z`, `linftyL2_state₀_z`). Against itself for the zero control,
  whose distance `Model.controlDist` from itself is `0` (`controlDist_control₀`), it satisfies
  `Model.DifferenceBound 0` (`differenceBound_state₀`).
* The cylinder weak derivative rejects a witness outside `L²(Q)`: `g(t, x) = 1 / t`
  (`not_isSliceDeriv_inv`).
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.LactateDamageControl

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open Domains.Biology.CancerGenomics.LactateDamageControl
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (apply4 contract)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)

/-! ### Generic witnesses for the function classes -/

theorem isWeakPartialDerivOn_zero {d : ℕ} (Ω : Set (E d)) (i : Fin d) :
    IsWeakPartialDerivOn Ω i (fun _ => 0) (fun _ => 0) := by
  intro φ _
  simp

theorem isWeakPartialDerivOn_const {d : ℕ} {Ω : Set (E d)} (i : Fin d) (c : ℝ) :
    IsWeakPartialDerivOn Ω i (fun _ => c) (fun _ => 0) := by
  intro φ hφ
  obtain ⟨hsmooth, hcpt, hsupp⟩ := hφ
  have hzero : ∀ x ∉ Ω, c * partialDeriv i φ x = 0 := by
    intro x hx
    have hx' : x ∉ tsupport φ := fun h => hx (hsupp h)
    have : fderiv ℝ φ x = 0 := by
      by_contra h
      exact hx' (support_fderiv_subset ℝ (Function.mem_support.2 h))
    simp [partialDeriv, this]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hcont : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) :=
    (hsmooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcpt' : HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) :=
    hcpt.fderiv_apply (𝕜 := ℝ) _
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E d => c) (g := φ) (v := EuclideanSpace.single i (1 : ℝ))
    (by simp) ((hcont.integrable_of_hasCompactSupport hcpt').const_mul c)
    ((hsmooth.continuous.integrable_of_hasCompactSupport hcpt).const_mul c)
    (fun x _ => differentiableAt_const c)
    (fun x _ => (hsmooth.differentiable (by simp)).differentiableAt)
  simp only [partialDeriv]
  rw [hibp]
  simp

theorem memLp_const_of_lt_top {d : ℕ} {Ω : Set (E d)} (hΩ : volume Ω < ⊤) (c : ℝ) :
    MemLp (fun _ : E d => c) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ⟩
  exact memLp_const c

theorem memNeumannH2_const {d : ℕ} {Ω : Set (E d)} (hΩ : volume Ω < ⊤) (c : ℝ) :
    MemNeumannH2 Ω (fun _ => c) := by
  exact ⟨memLp_const_of_lt_top hΩ c, fun _ _ => 0, fun _ _ _ => 0,
    fun i => ⟨MemLp.zero', isWeakPartialDerivOn_const i c⟩,
    fun _ j => ⟨MemLp.zero', isWeakPartialDerivOn_zero Ω j⟩, fun η _ => by simp⟩

theorem memH2_zero {d : ℕ} (Ω : Set (E d)) : MemH2 Ω (fun _ => 0) :=
  ⟨MemLp.zero', fun _ _ => 0, fun _ _ _ => 0,
    fun i => ⟨MemLp.zero', isWeakPartialDerivOn_zero Ω i⟩,
    fun _ j => ⟨MemLp.zero', isWeakPartialDerivOn_zero Ω j⟩⟩

theorem memH10On_zero {d : ℕ} (Ω : Set (E d)) : MemH10On Ω (fun _ => 0) := by
  refine ⟨MemLp.zero', fun _ _ => 0, fun i => ⟨MemLp.zero', isWeakPartialDerivOn_zero Ω i⟩,
    fun _ _ => 0, fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, ?_, fun i => ?_⟩
  · simp
  · have h : partialDeriv i (fun _ : E d => (0 : ℝ)) = fun _ => 0 :=
      funext fun x => by simp [partialDeriv]
    simp [h]

theorem isSliceDeriv_zero {d : ℕ} (D : C2Domain d) (T : ℝ) (i : Fin d) :
    D.IsSliceDeriv T i (fun _ _ => 0) (fun _ _ => 0) :=
  ⟨MemLp.zero', MemLp.zero', ae_of_all _ fun _ => isWeakPartialDerivOn_zero _ i⟩

theorem volume_cylinder_lt_top {d : ℕ} (D : C2Domain d) (T : ℝ) :
    volume (cylinder T D.carrier) < ⊤ := by
  rw [cylinder, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by simp) D.isBounded.measure_lt_top

theorem isSliceDeriv_const {d : ℕ} (D : C2Domain d) (T : ℝ) (i : Fin d) (c : ℝ) :
    D.IsSliceDeriv T i (fun _ _ => c) (fun _ _ => 0) := by
  have : IsFiniteMeasure (volume.restrict (cylinder T D.carrier)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_cylinder_lt_top D T⟩
  exact ⟨memLp_const c, MemLp.zero', ae_of_all _ fun _ => isWeakPartialDerivOn_const i c⟩

theorem linftyL2_zero {d : ℕ} (D : C2Domain d) (T : ℝ) :
    D.linftyL2 T (fun _ _ => 0) = 0 := by
  have h : (fun t : ℝ => eLpNorm (fun _ : E d => (0 : ℝ)) 2 (volume.restrict D.carrier)) =
      fun _ => 0 := funext fun _ => by simp
  rw [C2Domain.linftyL2, h]
  exact essSup_const_bot

theorem isTimePrimitive_const {d : ℕ} (D : C2Domain d) (T c : ℝ) :
    D.IsTimePrimitive T (fun _ => c) (fun _ _ => 0) (fun _ _ => c) :=
  ⟨MemLp.zero', fun _ _ => ae_of_all _ fun _ => by simp⟩

/-! ### The unit disk -/

theorem ball_eq_setOf : Metric.ball (0 : E 2) 1 = {x | ‖x‖ ^ 2 - 1 < 0} := by
  ext x
  simp only [Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

/-- The open unit disk of `ℝ²`, defined by `ρ(x) = ‖x‖² - 1`. -/
noncomputable def disk : C2Domain 2 where
  carrier := Metric.ball 0 1
  ρ := fun x => ‖x‖ ^ 2 - 1
  contDiff_ρ := (contDiff_norm_sq ℝ).sub contDiff_const
  carrier_eq := ball_eq_setOf
  isBounded := Metric.isBounded_ball
  isConnected := (convex_ball (0 : E 2) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩
  fderiv_ne_zero := by
    intro x hx h0
    have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1 : ℝ)).fderiv
    rw [hd] at h0
    have h1 : x = 0 := by simpa using congrArg (fun L => L x) h0
    subst h1
    simp at hx

theorem disk_contDiff_three : ContDiff ℝ 3 disk.ρ := (contDiff_norm_sq ℝ).sub contDiff_const

/-! ### The symmetrized identity tensor -/

/-- `aᵢⱼₖₗ = (δᵢₖ δⱼₗ + δᵢₗ δⱼₖ) / 2`. -/
noncomputable def idTensor : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun i j k l => ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) / 2

theorem apply4_idTensor (X : Fin 2 → Fin 2 → ℝ) : apply4 idTensor X = symPart X := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [apply4, idTensor, symPart, Fin.sum_univ_two] <;> ring

theorem idTensor_symm : IsSymmetricTensor idTensor := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [idTensor]

theorem contract_pos {X : Fin 2 → Fin 2 → ℝ} (hX : X ≠ 0) : 0 < contract X X := by
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (funext fun i => funext fun j => h i j)
  have hle : X i j * X i j ≤ contract X X := by
    calc X i j * X i j ≤ ∑ j', X i j' * X i j' :=
          Finset.single_le_sum (f := fun j' => X i j' * X i j')
            (fun j' _ => mul_self_nonneg _) (Finset.mem_univ j)
      _ ≤ contract X X :=
          Finset.single_le_sum (f := fun i' => ∑ j', X i' j' * X i' j')
            (fun i' _ => Finset.sum_nonneg fun j' _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact lt_of_lt_of_le (mul_self_pos.2 hij) hle

theorem symPart_of_symm {X : Fin 2 → Fin 2 → ℝ} (hX : ∀ i j, X i j = X j i) : symPart X = X := by
  funext i j
  simp only [symPart, hX j i]
  ring

theorem idTensor_strictlyPosDef : IsStrictlyPosDefTensor idTensor :=
  ⟨1, one_pos, fun X hX => by rw [apply4_idTensor, symPart_of_symm hX, one_mul]⟩

theorem idTensor_posDef : IsPosDefTensor idTensor := fun X hX h0 => by
  rw [apply4_idTensor, symPart_of_symm hX]
  exact contract_pos h0

theorem abs_idTensor_le (i j k l : Fin 2) : |idTensor i j k l| ≤ 1 := by
  unfold idTensor
  split_ifs <;> norm_num

/-! ### The logarithmic potential -/

/-- `β̂(r) = log 2 - h(r)` on `[0, 1]`, with `h(r) = -r log r - (1 - r) log (1 - r)` the binary
entropy (`Real.binEntropy`), and `+∞` elsewhere. -/
noncomputable def βhat₀ (r : ℝ) : ℝ≥0∞ :=
  if r ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (Real.log 2 - Real.binEntropy r) else ⊤

theorem logTwo_sub_binEntropy_nonneg (r : ℝ) : 0 ≤ Real.log 2 - Real.binEntropy r :=
  sub_nonneg.2 Real.binEntropy_le_log_two

theorem toReal_βhat₀ {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (βhat₀ r).toReal = Real.log 2 - Real.binEntropy r := by
  simp [βhat₀, hr, ENNReal.toReal_ofReal (logTwo_sub_binEntropy_nonneg r)]

theorem βhat₀_lsc : LowerSemicontinuous βhat₀ := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases hy : y = ⊤
  · subst hy
    simp
  · have hpre : βhat₀ ⁻¹' Iic y = Icc 0 1 ∩
        (fun r => ENNReal.ofReal (Real.log 2 - Real.binEntropy r)) ⁻¹' Iic y := by
      ext r
      by_cases hr : r ∈ Icc (0 : ℝ) 1 <;> simp [βhat₀, hr, hy]
    rw [hpre]
    exact ContinuousOn.preimage_isClosed_of_isClosed
      (ENNReal.continuous_ofReal.comp
        (continuous_const.sub Real.binEntropy_continuous)).continuousOn isClosed_Icc isClosed_Iic

theorem βhat₀_convex : ConvexOn ℝ≥0 univ βhat₀ := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hab' : (a : ℝ) + b = 1 := by exact_mod_cast hab
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · by_cases hy : y ∈ Icc (0 : ℝ) 1
    · have hxy : a • x + b • y ∈ Icc (0 : ℝ) 1 := by
        rw [NNReal.smul_def, NNReal.smul_def]
        exact convex_Icc 0 1 hx hy a.2 b.2 hab'
      have hconc := Real.strictConcave_binEntropy.concaveOn.2 hx hy a.2 b.2 hab'
      simp only [smul_eq_mul] at hconc
      simp only [βhat₀, hx, hy, hxy, ite_true]
      rw [NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul]
      rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg a), ← ENNReal.ofReal_mul (NNReal.coe_nonneg b),
        ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg a) (logTwo_sub_binEntropy_nonneg x))
          (mul_nonneg (NNReal.coe_nonneg b) (logTwo_sub_binEntropy_nonneg y))]
      apply ENNReal.ofReal_le_ofReal
      have hL : (a : ℝ) * Real.log 2 + b * Real.log 2 = Real.log 2 := by
        rw [← add_mul, hab', one_mul]
      have hexp : (a : ℝ) * (Real.log 2 - Real.binEntropy x) +
          b * (Real.log 2 - Real.binEntropy y) =
          (a * Real.log 2 + b * Real.log 2) - (a * Real.binEntropy x + b * Real.binEntropy y) := by
        ring
      rw [hexp, hL]
      exact sub_le_sub_left hconc _
    · by_cases hb : b = 0
      · subst hb
        have ha : a = 1 := by simpa using hab
        subst ha
        simp
      · have : b • βhat₀ y = ⊤ := by
          simp [βhat₀, hy, ENNReal.smul_def, hb]
        rw [this]
        simp
  · by_cases ha : a = 0
    · subst ha
      have hb : b = 1 := by simpa using hab
      subst hb
      simp
    · have : a • βhat₀ x = ⊤ := by
        simp [βhat₀, hx, ENNReal.smul_def, ha]
      rw [this]
      simp

theorem contDiffAt_binEntropy {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 3 Real.binEntropy r := by
  have h0 : r ≠ 0 := ne_of_gt hr.1
  have h1 : (1 : ℝ) - r ≠ 0 := sub_ne_zero.2 (ne_of_gt hr.2)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub', Real.negMulLog_def]
  exact (contDiffAt_id.neg.mul (contDiffAt_id.log h0)).add
    ((contDiffAt_const.sub contDiffAt_id).neg.mul ((contDiffAt_const.sub contDiffAt_id).log h1))

theorem eventuallyEq_βhat₀ {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (fun s => (βhat₀ s).toReal) =ᶠ[𝓝 r] fun s => Real.log 2 - Real.binEntropy s := by
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
  exact toReal_βhat₀ (Ioo_subset_Icc_self hs)

/-! ### The model -/

/-- A model on the unit disk with `T = N = M₀ = 1`, `p = g = k₁ = S = 0`, `k₂ = 1`, `𝔸 = 𝔹` the
symmetrized identity, `f = ι = Ψ = σ_Γ = 0`, the logarithmic potential `β̂ = βhat₀`, `π̂ = 0`, and
initial data `φ₀ = σ₀ = 0`, `u₀ = 0`, `z₀ = 1/2`. -/
noncomputable def model₀ : Model 2 where
  dom := disk
  T := 1
  N := 1
  p := fun _ _ => 0
  g := fun _ _ => 0
  k₁ := fun _ _ => 0
  k₂ := fun _ _ => 1
  S := fun _ _ => 0
  A := idTensor
  B := fun _ _ => idTensor
  f := fun _ _ _ => 0
  βhat := βhat₀
  πhat := fun _ => 0
  ι := fun _ _ => 0
  Ψ := fun _ => 0
  σΓ := fun _ _ => 0
  M₀ := 1
  φ₀ := fun _ => 0
  σ₀ := fun _ => 0
  u₀ := fun _ _ => 0
  z₀ := fun _ => 1 / 2

theorem model₀_beta {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    model₀.beta r = Real.log r - Real.log (1 - r) := by
  change deriv (fun s => (βhat₀ s).toReal) r = _
  rw [(eventuallyEq_βhat₀ hr).deriv_eq, deriv_const_sub, Real.deriv_binEntropy]
  ring

theorem model₀_beta_half : model₀.beta (1 / 2) = 0 := by
  rw [model₀_beta ⟨by norm_num, by norm_num⟩]
  norm_num

@[simp] theorem model₀_Ψ (y : E 2 × ℝ × (Fin 2 → Fin 2 → ℝ)) : model₀.Ψ y = 0 := rfl

@[simp] theorem model₀_ι (t : ℝ) (x : E 2) : model₀.ι t x = 0 := rfl

theorem model₀_beta_inv_two : model₀.beta 2⁻¹ = 0 := by
  rw [← one_div]
  exact model₀_beta_half

theorem model₀_perturb (r : ℝ) : model₀.perturb r = 0 := by
  simp [Model.perturb, model₀]

theorem tendsto_model₀_beta_zero : Tendsto model₀.beta (𝓝[>] 0) atBot := by
  have hg : Tendsto (fun r : ℝ => -Real.log (1 - r)) (𝓝[>] 0) (𝓝 (-Real.log (1 - 0))) :=
    (((Real.continuousAt_log (by norm_num)).comp
      (continuous_const.sub continuous_id).continuousAt).neg.tendsto).mono_left
      nhdsWithin_le_nhds
  have hlim := Real.tendsto_log_nhdsGT_zero.atBot_add hg
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
  rw [model₀_beta hr]
  ring

theorem tendsto_model₀_beta_one : Tendsto model₀.beta (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.2 hr
  have hlog : Tendsto (fun r : ℝ => -Real.log (1 - r)) (𝓝[<] 1) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)
  have hf : Tendsto Real.log (𝓝[<] 1) (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  refine (hf.add_atTop hlog).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
  rw [model₀_beta hr]
  ring

theorem model₀_hypotheses : model₀.Hypotheses where
  dim := Or.inl rfl
  T_pos := one_pos
  N_pos := one_pos
  p_lipschitz := ⟨0, LipschitzWith.const 0⟩
  p_contDiff := contDiff_const
  p_bounds := ⟨1, one_pos, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  g_lipschitz := ⟨0, LipschitzWith.const 0⟩
  g_contDiff := contDiff_const
  g_bounds := ⟨1, one_pos, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  k₁_lipschitz := ⟨0, LipschitzWith.const 0⟩
  k₁_contDiff := contDiff_const
  k₁_bounds := ⟨0, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
  k₂_lipschitz := ⟨0, LipschitzWith.const 1⟩
  k₂_contDiff := contDiff_const
  k₂_bounds := ⟨1, 1, one_pos, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
  S_lipschitz := ⟨0, LipschitzWith.const 0⟩
  S_contDiff := contDiff_const
  S_bounds := ⟨0, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
  A_symm := idTensor_symm
  A_posDef := idTensor_strictlyPosDef
  B_lipschitz := fun i j k l => ⟨0, LipschitzWith.const _⟩
  B_contDiff := fun i j k l => contDiff_const
  B_bounded := ⟨1, fun _ _ i j k l => abs_idTensor_le i j k l⟩
  B_symm := fun _ _ => idTensor_symm
  B_posDef := fun _ _ => idTensor_posDef
  f_measurable := fun _ => aestronglyMeasurable_const
  f_bounded := fun _ => by
    change disk.linftyL2 1 (fun _ _ => 0) < ⊤
    rw [linftyL2_zero]
    exact ENNReal.zero_lt_top
  βhat_lsc := βhat₀_lsc
  βhat_convex := βhat₀_convex
  βhat_lt_top := fun r hr => by simp [model₀, βhat₀, Ioo_subset_Icc_self hr]
  βhat_contDiffOn := by
    intro r hr
    have h := ((contDiffAt_const (c := Real.log 2)).sub (contDiffAt_binEntropy hr))
    exact (h.congr_of_eventuallyEq (eventuallyEq_βhat₀ hr)).contDiffWithinAt
  beta_tendsto_zero := tendsto_model₀_beta_zero
  beta_tendsto_one := tendsto_model₀_beta_one
  πhat_contDiff := contDiff_const
  πhat_contDiffOn := contDiffOn_const
  πhat_concave := concaveOn_const 0 convex_univ
  perturb_lipschitz := ⟨0, by
    have : model₀.perturb = fun _ => 0 := funext model₀_perturb
    rw [this]
    exact LipschitzWith.const 0⟩
  ι_memLp_top := MemLp.zero'
  ι_H1 := ⟨fun _ => 0, fun _ _ => 0, MemLp.zero', MemLp.zero',
    ae_of_all _ fun _ => by simp [model₀]⟩
  Ψ_contDiffOn := contDiffOn_const
  Ψ_bounded := ⟨0, fun _ _ => by simp [model₀]⟩
  Ψ_fderiv_bounded := ⟨0, fun _ _ => by simp [model₀]⟩
  Ψ_fderiv_lipschitz := ⟨0, by
    change LipschitzOnWith 0 (fderiv ℝ fun _ : E 2 × ℝ × (Fin 2 → Fin 2 → ℝ) => (0 : ℝ)) _
    rw [fderiv_fun_const]
    exact (LipschitzWith.const 0).lipschitzOnWith⟩
  Ψ_lipschitz := ⟨1, one_pos, fun _ _ _ _ _ _ => by
    simp only [model₀_Ψ, sub_self, abs_zero, one_mul]
    positivity⟩
  M₀_pos := one_pos
  σΓ_memLp := MemLp.zero'
  σΓ_bounds := ae_of_all _ fun _ => ⟨le_rfl, zero_le_one⟩
  φ₀_mem := memNeumannH2_const disk.isBounded.measure_lt_top 0
  φ₀_bounds := ae_of_all _ fun _ => ⟨le_rfl, zero_le_one⟩
  σ₀_memLp := MemLp.zero'
  σ₀_bounds := ae_of_all _ fun _ => ⟨le_rfl, zero_le_one⟩
  u₀_mem := fun _ => ⟨memH2_zero _, memH10On_zero _⟩
  z₀_mem := memNeumannH2_const disk.isBounded.measure_lt_top (1 / 2)
  z₀_bounds := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, ae_of_all _ fun _ => ⟨le_rfl, le_rfl⟩⟩

/-! ### Cost data and admissible set -/

/-- Cost data with `α₁ = 1`, all other weights `0`, zero targets and `γ = 0`. -/
noncomputable def cost₀ : CostData 2 where
  α₁ := 1
  α₂ := 0
  α₃ := 0
  α₄ := 0
  α₅ := 0
  α₆ := 0
  α₇ := 0
  α₈ := 0
  α₉ := 0
  φQ := fun _ _ => 0
  σQ := fun _ _ => 0
  zQ := fun _ _ => 0
  φΩ := fun _ => 0
  σΩ := fun _ => 0
  γ := fun _ _ => 0

theorem cost₀_hypotheses : cost₀.Hypotheses model₀ where
  α_nonneg := by simp [cost₀]
  α_ne_zero := Or.inl one_ne_zero
  φQ_mem := MemLp.zero'
  σQ_mem := MemLp.zero'
  zQ_mem := MemLp.zero'
  φΩ_mem := MemLp.zero'
  σΩ_mem := MemLp.zero'
  γ_nonneg := fun _ _ _ => le_rfl
  γ_measurable := fun _ => aestronglyMeasurable_const
  γ_contDiff := ae_of_all _ fun _ => contDiff_const
  γ_bound := ⟨1, one_pos, ae_of_all _ fun _ _ _ => by simp [cost₀]⟩

/-- Admissible data with `C_ad = 1` and all thresholds `0`. -/
noncomputable def adm₀ : AdmissibleData 2 where
  Cad := 1
  lo₁ := fun _ _ => 0
  hi₁ := fun _ _ => 0
  lo₂ := fun _ _ => 0
  hi₂ := fun _ _ => 0

/-- The zero control. -/
noncomputable def control₀ : (ℝ → E 2 → ℝ) × (ℝ → E 2 → ℝ) := (fun _ _ => 0, fun _ _ => 0)

theorem control₀_mem_admissible : control₀ ∈ adm₀.admissible model₀ :=
  ⟨⟨fun _ _ _ => 0, fun i => isSliceDeriv_zero _ _ i, by simp [control₀, adm₀]⟩,
    MemLp.zero', MemLp.zero', ae_of_all _ fun _ => by simp [control₀, adm₀]⟩

theorem adm₀_hypotheses : adm₀.Hypotheses model₀ where
  Cad_pos := one_pos
  lo₁_mem := MemLp.zero'
  hi₁_mem := MemLp.zero'
  lo₂_mem := MemLp.zero'
  hi₂_mem := MemLp.zero'
  nonempty := ⟨control₀, control₀_mem_admissible⟩

theorem control₀_isControl : model₀.IsControl control₀ :=
  ⟨0, ⟨fun _ _ _ => 0, fun i => isSliceDeriv_zero _ _ i, by simp [control₀]⟩,
    aestronglyMeasurable_const, ae_of_all _ fun _ => by simp [control₀]⟩

/-! ### A weak solution -/

/-- The constant state `(φ, σ, u, z) = (0, 0, 0, 1/2)` with zero derivatives and trace. -/
noncomputable def state₀ : State 2 where
  φ := fun _ _ => 0
  φt := fun _ _ => 0
  Dφ := fun _ _ _ => 0
  D2φ := fun _ _ _ _ => 0
  σ := fun _ _ => 0
  Dσ := fun _ _ _ => 0
  σb := fun _ _ => 0
  u := fun _ _ _ => 0
  w := fun _ _ _ => 0
  Du := fun _ _ _ _ => 0
  Dw := fun _ _ _ _ => 0
  z := fun _ _ => 1 / 2
  zt := fun _ _ => 0
  Dz := fun _ _ _ => 0
  D2z := fun _ _ _ _ => 0

theorem isWeakSolution_state₀ : model₀.IsWeakSolution control₀ state₀ where
  φ_time := isTimePrimitive_const _ _ 0
  φ_grad := fun i => isSliceDeriv_zero _ _ i
  φ_grad_bounded := fun i => by
    change disk.linftyL2 1 (fun _ _ => 0) < ⊤
    rw [linftyL2_zero]
    exact ENNReal.zero_lt_top
  φ_hess := fun i j => isSliceDeriv_zero _ _ j
  φ_bounds := ae_of_all _ fun _ => ⟨le_rfl, zero_le_one⟩
  φ_eq := ae_of_all _ fun t η _ => by simp [state₀, control₀, Model.source]
  σ_grad := fun i => isSliceDeriv_zero _ _ i
  σ_slice := fun _ _ => MemLp.zero'
  σ_bounds := ⟨0, ae_of_all _ fun _ => ⟨le_rfl, le_rfl⟩⟩
  σb_memLp := MemLp.zero'
  σb_trace := ae_of_all _ fun t Φ _ => by simp [state₀]
  σ_eq := fun t _ η _ => by simp [state₀, control₀, model₀, Model.uptake]
  u_time := fun i => isTimePrimitive_const _ _ 0
  u_grad := fun i j => isSliceDeriv_zero _ _ j
  w_grad := fun i j => isSliceDeriv_zero _ _ j
  u_bounded := fun i => by
    refine ⟨?_, ?_, fun j => ⟨?_, ?_⟩⟩ <;>
    · change disk.linftyL2 1 (fun _ _ => 0) < ⊤
      rw [linftyL2_zero]
      exact ENNReal.zero_lt_top
  w_dirichlet := ae_of_all _ fun _ _ => memH10On_zero _
  u_eq := ae_of_all _ fun t Θ _ => by
    simp [state₀, model₀, strain, symPart, apply4, contract]
  z_time := isTimePrimitive_const _ _ (1 / 2)
  z_grad := fun i => isSliceDeriv_const _ _ i (1 / 2)
  z_grad_bounded := fun i => by
    change disk.linftyL2 1 (fun _ _ => 0) < ⊤
    rw [linftyL2_zero]
    exact ENNReal.zero_lt_top
  z_hess := fun i j => isSliceDeriv_zero _ _ j
  z_bounds := ae_of_all _ fun _ => ⟨by norm_num [state₀], by norm_num [state₀]⟩
  beta_memLp := by
    change MemLp (fun _ => model₀.beta (1 / 2)) 2 _
    rw [model₀_beta_half]
    exact MemLp.zero'
  z_eq := ae_of_all _ fun t η _ => by
    simp [state₀, model₀_beta_inv_two, model₀_perturb]

/-- The weak solution `state₀` has zero cost for `cost₀`. -/
theorem cost_state₀ : model₀.cost cost₀ state₀ control₀ = 0 := by
  simp [Model.cost, cost₀, state₀, control₀]

/-- The cost of `state₀` is nonnegative, by `Model.cost_nonneg`. -/
theorem cost_state₀_nonneg : 0 ≤ model₀.cost cost₀ state₀ control₀ :=
  model₀.cost_nonneg cost₀ state₀ control₀ cost₀_hypotheses.α_nonneg cost₀_hypotheses.γ_nonneg
    (ae_of_all _ fun _ => le_rfl) (ae_of_all _ fun _ => by norm_num [state₀])

/-- The lactate uptake of `model₀` vanishes. -/
example (φ σ z : ℝ) : model₀.uptake φ σ z = 0 := by simp [Model.uptake, model₀]

/-- `Model.uptake_mem_Icc` at `k₁ = 0`, `k₂ = 1`. -/
example (σ : ℝ) (hσ : 0 ≤ σ) : model₀.uptake 0 σ 0 ∈ Icc 0 0 :=
  model₀.uptake_mem_Icc (by simp [model₀]) (by simp [model₀]) (by simp [model₀]) hσ

/-! ### The energy and difference bounds -/

theorem l2Q_zero {d : ℕ} (D : C2Domain d) (T : ℝ) : D.l2Q T (fun _ _ => 0) = 0 := by
  change eLpNorm (fun _ : ℝ × E d => (0 : ℝ)) 2 _ = 0
  exact eLpNorm_fun_zero

theorem l2Q_zero' {d : ℕ} (D : C2Domain d) (T : ℝ) : D.l2Q T 0 = 0 :=
  l2Q_zero D T

theorem linftyL2_zero' {d : ℕ} (D : C2Domain d) (T : ℝ) : D.linftyL2 T 0 = 0 :=
  linftyL2_zero D T

theorem volume_disk : volume disk.carrier = ENNReal.ofReal Real.pi := by
  change volume (Metric.ball (0 : E 2) 1) = _
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul]

theorem volume_cylinder_disk : volume (cylinder 1 disk.carrier) = ENNReal.ofReal Real.pi := by
  rw [cylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, one_mul, volume_disk]

theorem enorm_half_mul_sqrt_pi :
    ‖(1 / 2 : ℝ)‖ₑ * ENNReal.ofReal Real.pi ^ (1 / (2 : ℝ≥0∞).toReal) =
      ENNReal.ofReal (Real.sqrt Real.pi / 2) := by
  rw [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (p := 1 / 2) Real.pi_pos.le (by norm_num),
    ← ENNReal.ofReal_mul (abs_nonneg _), ← Real.sqrt_eq_rpow]
  congr 1
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

theorem sqrt_pi_div_two_lt_one : Real.sqrt Real.pi / 2 < 1 := by
  have h : Real.sqrt Real.pi < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num [Real.pi_lt_four])
  linarith

/-- The damage `z = 1/2` of `state₀` has `‖z‖_{L²(Q)} = π^{1/2} / 2` on the unit disk over
`(0, 1)`. -/
theorem l2Q_state₀_z : disk.l2Q 1 state₀.z = ENNReal.ofReal (Real.sqrt Real.pi / 2) := by
  change eLpNorm (fun _ : ℝ × E 2 => (1 / 2 : ℝ)) 2
    (volume.restrict (cylinder 1 disk.carrier)) = _
  rw [eLpNorm_const' (p := 2) _ (by norm_num) (by simp), Measure.restrict_apply_univ,
    volume_cylinder_disk]
  exact enorm_half_mul_sqrt_pi

/-- The damage `z = 1/2` of `state₀` has `‖z‖_{L^∞(0,T;L²)} = π^{1/2} / 2` on the unit disk over
`(0, 1)`. -/
theorem linftyL2_state₀_z :
    disk.linftyL2 1 state₀.z = ENNReal.ofReal (Real.sqrt Real.pi / 2) := by
  have hμ : volume.restrict (Ioo (0 : ℝ) 1) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    norm_num
  change essSup (fun _ : ℝ => eLpNorm (fun _ : E 2 => (1 / 2 : ℝ)) 2
    (volume.restrict disk.carrier)) (volume.restrict (Ioo 0 1)) = _
  rw [essSup_const _ hμ, eLpNorm_const' (p := 2) _ (by norm_num) (by simp),
    Measure.restrict_apply_univ, volume_disk]
  exact enorm_half_mul_sqrt_pi

/-- `state₀` satisfies the energy bound with constant `1`: with zero witnesses for the further
weak derivatives, every norm vanishes except `‖z‖_{L²(Q)}` and `‖z‖_{L^∞(0,T;L²)}`, which equal
`π^{1/2} / 2 < 1`. -/
theorem energyBound_state₀ : model₀.EnergyBound 1 state₀ := by
  have h0 : disk.l2Q 1 (fun _ _ => 0) ≤ ENNReal.ofReal 1 := by
    rw [l2Q_zero]
    exact zero_le
  have h0' : disk.linftyL2 1 (fun _ _ => 0) ≤ ENNReal.ofReal 1 := by
    rw [linftyL2_zero]
    exact zero_le
  have hz : disk.l2Q 1 state₀.z ≤ ENNReal.ofReal 1 := by
    rw [l2Q_state₀_z]
    exact ENNReal.ofReal_le_ofReal sqrt_pi_div_two_lt_one.le
  have hz' : disk.linftyL2 1 state₀.z ≤ ENNReal.ofReal 1 := by
    rw [linftyL2_state₀_z]
    exact ENNReal.ofReal_le_ofReal sqrt_pi_div_two_lt_one.le
  unfold Model.EnergyBound
  refine ⟨fun _ _ _ => 0, fun _ _ _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ _ => 0,
    fun _ _ _ _ _ => 0, fun i => isSliceDeriv_zero _ _ i, fun _ _ k => isSliceDeriv_zero _ _ k,
    fun i => isSliceDeriv_zero _ _ i, fun _ _ k => isSliceDeriv_zero _ _ k,
    fun _ _ k => isSliceDeriv_zero _ _ k,
    ⟨h0, h0, h0', fun _ => ⟨h0, h0, h0', fun _ => ⟨h0', fun _ => h0⟩⟩⟩,
    ⟨h0', h0, fun _ => h0, fun ψ _ _ _ => ?_⟩,
    fun _ => ⟨h0', h0', fun _ => ⟨h0', h0', fun _ => ⟨h0', h0'⟩⟩⟩,
    ⟨hz, h0, hz', fun _ => ⟨h0, h0, h0', fun _ => h0'⟩⟩⟩
  simp only [state₀, zero_mul, integral_zero, abs_zero]
  positivity

/-- The zero control is at distance `0` from itself. -/
theorem controlDist_control₀ : model₀.controlDist control₀ control₀ = 0 := by
  simp only [Model.controlDist, sub_self, l2Q_zero', add_zero]

/-- `state₀` satisfies the continuous-dependence inequality with constant `0` against itself for
the zero control: every difference norm vanishes. -/
theorem differenceBound_state₀ :
    model₀.DifferenceBound 0 control₀ control₀ state₀ state₀ := by
  simp only [Model.DifferenceBound, controlDist_control₀, mul_zero, sub_self, l2Q_zero,
    l2Q_zero', linftyL2_zero', le_refl, and_self, implies_true]

/-! ### A witness outside `L²(Q)` is rejected -/

/-- `g(t, x) = 1 / t` is not a spatial weak derivative on the cylinder of `disk` over `(0, 1)`:
it does not lie in `L²(Q)`. -/
theorem not_isSliceDeriv_inv (f : ℝ → E 2 → ℝ) (i : Fin 2) :
    ¬ disk.IsSliceDeriv 1 i f (fun t _ => t⁻¹) := by
  rintro ⟨-, hg, -⟩
  have hsq := hg.integrable_sq
  rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict] at hsq
  have hint := hsq.integral_prod_left
  simp only [Function.uncurry_apply_pair, integral_const, smul_eq_mul] at hint
  have hpos : 0 < (volume.restrict disk.carrier).real univ := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (Metric.isOpen_ball.measure_ne_zero volume
      ⟨0, Metric.mem_ball_self one_pos⟩) disk.isBounded.measure_lt_top.ne
  have h2 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioo 0 1) := by
    have h3 := hint.const_mul ((volume.restrict disk.carrier).real univ)⁻¹
    refine h3.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, Real.rpow_neg ht.1.le,
      Real.rpow_two, inv_pow]
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -2) one_pos).1 h2
  norm_num at this

end DomainsTest.Biology.CancerGenomics.LactateDamageControl
