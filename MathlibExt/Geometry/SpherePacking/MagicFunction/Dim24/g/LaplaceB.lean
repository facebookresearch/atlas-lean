/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/UpperBound.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking`; adapted to dimension 24 (the kernels
`ψ_I`, `ψ_S`, `ψ_T` of Cohn, Kumar, Miller, Radchenko and Viazovska and the range `u > 4`); split
the source file into several files; adapted the proofs to the current Mathlib API.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.LaplaceAMain
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.b.PsiBounds
import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Generators

/-!
# The Laplace representation of `b₂₄'`

We prove [CKMRV, (3.5)]: for `u > 4`,
`b₂₄'(u) = -4i sin²(πu/2) ∫₀^∞ ψ_I(it) e^{-πut} dt`.
The integral converges for `u > 4` since `ψ_I(it) = O(e^{4πt})` [CKMRV, (3.3)] and
`ψ_I(it) = O(t¹⁰ e^{-π/t})` near `0` [CKMRV, (3.4)]. The horizontal pieces `J₂'`, `J₄'` are pushed
to `i∞` by Cauchy's theorem, using `ψ_T(z) = ψ_I(z + 1)`, `ψ_T(z + 1) = ψ_I(z)` and
`ψ_I = ψ_S + ψ_T` [CKMRV, (3.2)].

## Main statements

* `ψI₂₄'_holo`, `ψS₂₄'_holo`, `ψT₂₄'_holo`: the extended kernels are holomorphic on `ℍ`.
* `bLaplaceIntegrand₂₄_integrableOn`: convergence of the Laplace integral for `u > 4`.
* `b₂₄Radial_eq_laplace`: [CKMRV, (3.5)].

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 3.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped UpperHalfPlane Topology Interval
open Complex Real MeasureTheory Filter Set
  MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MathlibExt.SlashGenerators b.RealIntegrals
open Complex
  (integral_boundary_open_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on)

noncomputable section

/-! ### Holomorphy of the extended kernels -/

/-- The extension `ψI₂₄'` of $\psi_I$ by $0$ outside $\mathbb{H}$ is complex differentiable at
every point of the upper half-plane $\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public theorem ψI₂₄'_holo : DifferentiableOn ℂ ψI₂₄' UpperHalfPlane.upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp ψI₂₄_mdifferentiable).congr fun z hz => by
    have hz' : 0 < z.im := hz
    simp [ψI₂₄', hz', UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- The extension `ψS₂₄'` of $\psi_S$ by $0$ outside $\mathbb{H}$ is complex differentiable at
every point of the upper half-plane $\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public theorem ψS₂₄'_holo : DifferentiableOn ℂ ψS₂₄' UpperHalfPlane.upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp ψS₂₄_mdifferentiable).congr fun z hz => by
    have hz' : 0 < z.im := hz
    simp [ψS₂₄', hz', UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- The extension `ψT₂₄'` of $\psi_T$ by $0$ outside $\mathbb{H}$ is complex differentiable at
every point of the upper half-plane $\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public theorem ψT₂₄'_holo : DifferentiableOn ℂ ψT₂₄' UpperHalfPlane.upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp ψT₂₄_mdifferentiable).congr fun z hz => by
    have hz' : 0 < z.im := hz
    simp [ψT₂₄', hz', UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- The function $t \mapsto \psi_I(it)$ is continuous on $(0, \infty)$, where $\psi_I$
(`ψI₂₄'`) is extended by $0$ outside $\mathbb{H}$. -/
public lemma continuousOn_ψI₂₄'_I_mul : ContinuousOn (fun t : ℝ => ψI₂₄' (I * t)) (Ioi 0) :=
  ψI₂₄'_holo.continuousOn.comp (by fun_prop) fun t ht => by
    change 0 < (I * (t : ℂ)).im
    simpa using ht

/-! ### Relations between the kernels -/

/-- `ψ_T(z) = ψ_I(z + 1)` on the upper half-plane, from `ψ_I ∣ T = ψ_T`. -/
private lemma ψT₂₄'_eq_ψI₂₄'_add_one (z : ℂ) (hz : 0 < z.im) : ψT₂₄' z = ψI₂₄' (z + 1) := by
  have h1 : 0 < (z + 1).im := by simpa using hz
  have hv : ((1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) : ℍ) = ⟨z + 1, h1⟩ := by ext1; simp [add_comm]
  have h : ψT₂₄ (⟨z, hz⟩ : ℍ) = ψI₂₄ ((1 : ℝ) +ᵥ ⟨z, hz⟩) := by
    rw [← ψI₂₄_slash_T, modular_slash_T_apply]
  simpa [ψT₂₄', ψI₂₄', hz, h1, hv] using h

/-- `ψ_T(-1 + it) = ψ_I(it)` for `t > 0`. -/
private lemma ψT₂₄'_neg_one_add_I_mul (t : ℝ) (ht : 0 < t) :
    ψT₂₄' ((-1 : ℂ) + I * t) = ψI₂₄' (I * t) := by
  have h := ψT₂₄'_eq_ψI₂₄'_add_one ((-1 : ℂ) + I * t) (by simpa using ht)
  simpa using h

/-- `ψ_T(1 + it) = ψ_I(it)` for `t > 0`, from `ψ_T ∣ T = ψ_I`. -/
private lemma ψT₂₄'_one_add_I_mul (t : ℝ) (ht : 0 < t) :
    ψT₂₄' ((1 : ℂ) + I * t) = ψI₂₄' (I * t) := by
  have hz0 : 0 < (I * (t : ℂ)).im := by simpa using ht
  have hz1 : 0 < ((1 : ℂ) + I * t).im := by simpa using ht
  have htrans : ((1 : ℝ) +ᵥ (⟨I * t, hz0⟩ : ℍ) : ℍ) = ⟨(1 : ℂ) + I * t, hz1⟩ := by ext1; simp
  simpa [ψT₂₄', ψI₂₄', ht, hz0, hz1, modular_slash_T_apply, htrans] using
    congrArg (fun F : ℍ → ℂ => F ⟨I * t, hz0⟩) ψT₂₄_slash_T

/-- `ψ_I = ψ_S + ψ_T` on the upper half-plane [CKMRV, (3.2)]. -/
private lemma ψI₂₄'_eq_add (z : ℂ) (hz : 0 < z.im) : ψI₂₄' z = ψS₂₄' z + ψT₂₄' z := by
  simpa [ψI₂₄', ψS₂₄', ψT₂₄', hz] using congrArg (fun F : ℍ → ℂ => F ⟨z, hz⟩) ψI₂₄_eq_add

/-! ### The Laplace integrand -/

/-- The Laplace integral of [CKMRV, (3.5)] converges for $u > 4$: the function
$t \mapsto \psi_I(it)\, e^{-\pi u t}$ is integrable on $(0, \infty)$, where $\psi_I$ (`ψI₂₄'`)
is extended by $0$ outside $\mathbb{H}$. -/
public lemma bLaplaceIntegrand₂₄_integrableOn {u : ℝ} (hu : 4 < u) :
    IntegrableOn (fun t : ℝ => ψI₂₄' (I * t) * (Real.exp (-π * u * t) : ℂ)) (Ioi 0) := by
  obtain ⟨C₀, hC₀⟩ := exists_bound_psiI_I_mul_small
  obtain ⟨C, hC⟩ := exists_bound_psiI_I_mul
  refine integrableOn_Ioi_mul_exp_of_bounds (f := fun t : ℝ => ψI₂₄' (I * t))
    (M := max C₀ 0) (C := C) (c := 4 * π) continuousOn_ψI₂₄'_I_mul ?_
    (fun t ht => hC t (by linarith)) (by linarith) (by nlinarith [Real.pi_pos])
  intro t ht
  refine (hC₀ t ht.1 (by linarith [ht.2])).trans ?_
  have h1 : t ^ 10 * Real.exp (-π / t) ≤ 1 :=
    (mul_le_mul (pow_le_one₀ ht.1.le ht.2)
      (Real.exp_le_one_iff.2 (by have := div_pos Real.pi_pos ht.1; linarith [neg_div t π]))
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  calc C₀ * t ^ 10 * Real.exp (-π / t) ≤ max C₀ 0 * (t ^ 10 * Real.exp (-π / t)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C₀ 0 * 1 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max C₀ 0 := mul_one _

/-! ### Contour integrands -/

/-- The exponential weight `e^{πiuz}`. -/
private def bContourWeight₂₄ (u : ℝ) (z : ℂ) : ℂ := cexp (π * I * (u : ℂ) * z)

/-- `e^{πiu(z + w)} = e^{πiuz} e^{πiuw}`. -/
private lemma bContourWeight₂₄_add (u : ℝ) (z w : ℂ) :
    bContourWeight₂₄ u (z + w) = bContourWeight₂₄ u z * bContourWeight₂₄ u w := by
  simp [bContourWeight₂₄, mul_add, Complex.exp_add]

/-- On the imaginary axis, `e^{πiu(it)} = e^{-πut}`. -/
private lemma bContourWeight₂₄_I_mul (u t : ℝ) :
    bContourWeight₂₄ u (I * t) = (Real.exp (-π * u * t) : ℂ) := by
  rw [bContourWeight₂₄, mul_comm I (t : ℂ), cexp_pi_I_mul_I_mul]

/-- The contour integrand `-ψ_I(z) e^{πiuz}`. -/
private def bContourIntegrandI₂₄ (u : ℝ) (z : ℂ) : ℂ := -(ψI₂₄' z * bContourWeight₂₄ u z)

/-- The contour integrand `ψ_T(z) e^{πiuz}`. -/
private def bContourIntegrandT₂₄ (u : ℝ) (z : ℂ) : ℂ := ψT₂₄' z * bContourWeight₂₄ u z

/-- The contour integrand `ψ_S(z) e^{πiuz}`. -/
private def bContourIntegrandS₂₄ (u : ℝ) (z : ℂ) : ℂ := ψS₂₄' z * bContourWeight₂₄ u z

/-- `ψ_T(z) e^{πiuz}` is holomorphic on the upper half-plane. -/
private lemma differentiableOn_bContourIntegrandT₂₄ (u : ℝ) :
    DifferentiableOn ℂ (bContourIntegrandT₂₄ u) {z : ℂ | 0 < z.im} :=
  ψT₂₄'_holo.mul (by unfold bContourWeight₂₄; fun_prop)

/-- `ψ_T(z) e^{πiuz}` is continuous on the upper half-plane. -/
private lemma continuousOn_bContourIntegrandT₂₄ (u : ℝ) :
    ContinuousOn (bContourIntegrandT₂₄ u) {z : ℂ | 0 < z.im} :=
  (differentiableOn_bContourIntegrandT₂₄ u).continuousOn

/-- `‖ψ_T(z) e^{πiuz}‖ ≤ C e^{-π(u-4) im z}` for `im z > 1/2`. -/
private lemma exists_bound_bContourIntegrandT₂₄ (u : ℝ) :
    ∃ C, ∀ z : ℂ, 1 / 2 < z.im →
      ‖bContourIntegrandT₂₄ u z‖ ≤ C * Real.exp (-(π * (u - 4)) * z.im) := by
  obtain ⟨C, hC⟩ := norm_ψT₂₄'_le
  refine ⟨C, fun z hz => ?_⟩
  rw [bContourIntegrandT₂₄, norm_mul, bContourWeight₂₄, norm_cexp_pi_I_ofReal_mul]
  calc ‖ψT₂₄' z‖ * Real.exp (-π * u * z.im)
        ≤ C * Real.exp (4 * π * z.im) * Real.exp (-π * u * z.im) :=
          mul_le_mul_of_nonneg_right (hC z hz) (Real.exp_pos _).le
    _ = C * (Real.exp (4 * π * z.im) * Real.exp (-π * u * z.im)) := by ring
    _ = C * Real.exp (-(π * (u - 4)) * z.im) := by rw [exp_mul_exp_neg_pi_mul]

/-! ### Laplace representation -/

private lemma setIntegral_Ioi0_eq_add_Ioc_Ioi₂₄ {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    (∫ t in Ioi (0 : ℝ), f t) = (∫ t in Ioc (0 : ℝ) 1, f t) + (∫ t in Ioi (1 : ℝ), f t) := by
  simpa [Ioc_union_Ioi_eq_Ioi zero_le_one] using setIntegral_union (μ := (volume : Measure ℝ))
    (f := f) Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf.mono_set fun _ ht ↦ ht.1) (hf.mono_set (Ioi_subset_Ioi zero_le_one))

private lemma strip0_subset₂₄ : (uIcc (0 : ℝ) 1 ×ℂ Ici (1 : ℝ)) ⊆ {z : ℂ | 0 < z.im} :=
  fun _ hz => lt_of_lt_of_le zero_lt_one (by simpa using hz.2)

private lemma intI₂₄ {u : ℝ} (hu : 4 < u) :
    IntegrableOn (fun t : ℝ => bContourIntegrandI₂₄ u (I * (t : ℂ))) (Ioi (0 : ℝ)) := by
  simpa [bContourIntegrandI₂₄, bContourWeight₂₄_I_mul] using
    (bLaplaceIntegrand₂₄_integrableOn hu).neg

private lemma intT_center₂₄ {u : ℝ} (hu : 4 < u) :
    IntegrableOn (fun t : ℝ => bContourIntegrandT₂₄ u (I * (t : ℂ))) (Ioi (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := exists_bound_bContourIntegrandT₂₄ u
  refine Integrable.mono' (μ := volume.restrict (Ioi 1))
    ((exp_neg_integrableOn_Ioi 1
      (mul_pos Real.pi_pos (by linarith : (0 : ℝ) < u - 4))).const_mul C)
    (((continuousOn_bContourIntegrandT₂₄ u).comp (by fun_prop) (fun t ht => by
      simpa using lt_trans zero_lt_one ht :
        MapsTo (fun t : ℝ => I * (t : ℂ)) (Ioi 1) {z : ℂ | 0 < z.im})).aestronglyMeasurable
      measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) => ?_
  simpa using hC (I * (t : ℂ)) (by simp; linarith)

private lemma intT_shift₂₄ {u : ℝ} (hu : 4 < u) (a : ℂ)
    (hψ : ∀ t : ℝ, 0 < t → ψT₂₄' (a + I * (t : ℂ)) = ψI₂₄' (I * (t : ℂ))) :
    IntegrableOn (fun t : ℝ => bContourIntegrandT₂₄ u (a + I * (t : ℂ))) (Ioi (1 : ℝ)) := by
  refine (show IntegrableOn (fun t : ℝ =>
      (-bContourIntegrandI₂₄ u (I * (t : ℂ))) * bContourWeight₂₄ u a) (Ioi (1 : ℝ)) by
    simpa [mul_assoc, IntegrableOn] using
      (((intI₂₄ hu).mono_set (Ioi_subset_Ioi zero_le_one)).neg.mul_const
        (bContourWeight₂₄ u a))).congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [bContourIntegrandT₂₄, bContourIntegrandI₂₄, hψ t (lt_trans (by norm_num) ht),
    bContourWeight₂₄_add]
  ring

private lemma tendstoT₂₄ {u : ℝ} (hu : 4 < u) :
    ∀ ε > 0, ∃ M : ℝ, ∀ z : ℂ, M ≤ z.im → ‖bContourIntegrandT₂₄ u z‖ < ε := by
  obtain ⟨C, hC⟩ := exists_bound_bContourIntegrandT₂₄ u
  intro ε hε
  have htend : Tendsto (fun y : ℝ => C * Real.exp (-(π * (u - 4)) * y)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (by nlinarith [Real.pi_pos] : -(π * (u - 4)) < 0)))
  obtain ⟨Mε, hMε⟩ := Filter.eventually_atTop.1 (htend.eventually (Iio_mem_nhds hε))
  refine ⟨max 1 Mε, fun z hz => ?_⟩
  exact lt_of_le_of_lt (hC z (by linarith [le_max_left 1 Mε]))
    (hMε z.im ((le_max_right _ _).trans hz))

private lemma rectLeft₂₄ {u : ℝ} (hu : 4 < u) :
    (∫ (x : ℝ) in (0 : ℝ)..1, bContourIntegrandT₂₄ u ((x : ℂ) + (1 : ℂ) * I - 1)) +
        (I • ∫ (t : ℝ) in Ioi (1 : ℝ), bContourIntegrandT₂₄ u (I * (t : ℂ))) -
      (I • ∫ (t : ℝ) in Ioi (1 : ℝ), bContourIntegrandT₂₄ u ((-1 : ℂ) + I * (t : ℂ))) = 0 := by
  let f : ℂ → ℂ := fun z : ℂ => bContourIntegrandT₂₄ u (z - 1)
  simpa [min_eq_left zero_le_one, max_eq_right zero_le_one, f, sub_eq_add_neg, add_assoc,
    add_left_comm, add_comm, mul_assoc, mul_comm, mul_left_comm] using
    integral_boundary_open_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
      (y := (1 : ℝ)) (f := f) (x₁ := (0 : ℝ)) (x₂ := (1 : ℝ))
      ((continuousOn_bContourIntegrandT₂₄ u).comp
        (continuousOn_id.sub continuousOn_const) fun z hz => by
          simpa [sub_eq_add_neg] using strip0_subset₂₄
            (by simpa [uIcc_of_le zero_le_one] using hz))
      (s := (∅ : Set ℂ)) (by simp) (fun z hz => by
        have hzpos' : 0 < (z - 1).im := by
          simpa [sub_eq_add_neg] using lt_trans zero_lt_one ((mem_Ioi).1 hz.1.2)
        simpa [f, Function.comp_def] using ((differentiableOn_bContourIntegrandT₂₄ u (z - 1)
          hzpos').differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hzpos')).comp
          z (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z - 1) z))
      (by simpa [f, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_comm,
          mul_left_comm] using intT_shift₂₄ hu (-1 : ℂ) fun t ht0 ↦
            by simpa [add_assoc] using ψT₂₄'_neg_one_add_I_mul t ht0)
      (by simpa [f, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_comm,
          mul_left_comm] using intT_center₂₄ hu)
      (fun ε hε => let ⟨M, hM⟩ := tendstoT₂₄ hu ε hε
        ⟨M, fun z hz => by simpa [f] using hM (z - 1) (by simpa [sub_eq_add_neg] using hz)⟩)

private lemma rectRight₂₄ {u : ℝ} (hu : 4 < u) :
    (∫ (x : ℝ) in (1 : ℝ)..0, bContourIntegrandT₂₄ u ((x : ℂ) + (1 : ℂ) * I)) +
        (I • ∫ (t : ℝ) in Ioi (1 : ℝ), bContourIntegrandT₂₄ u (I * (t : ℂ))) -
          (I • ∫ (t : ℝ) in Ioi (1 : ℝ), bContourIntegrandT₂₄ u ((1 : ℂ) + I * (t : ℂ))) = 0 := by
  simpa [min_eq_right zero_le_one, max_eq_left zero_le_one, mul_assoc, mul_comm, mul_left_comm,
    add_assoc, add_left_comm, add_comm] using
    integral_boundary_open_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
      (y := (1 : ℝ)) (f := bContourIntegrandT₂₄ u) (x₁ := (1 : ℝ)) (x₂ := (0 : ℝ))
      (by simpa [uIcc_comm] using (continuousOn_bContourIntegrandT₂₄ u).mono strip0_subset₂₄)
      (s := (∅ : Set ℂ)) (by simp)
      (fun z hz ↦ have hzpos : 0 < z.im := lt_trans zero_lt_one (by
        simpa [min_eq_right zero_le_one, max_eq_left zero_le_one, mem_Ioi] using hz.1.2)
        (differentiableOn_bContourIntegrandT₂₄ u z hzpos).differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hzpos))
      (by simpa [mul_comm, mul_left_comm, mul_assoc, add_assoc, add_left_comm, add_comm] using
        intT_shift₂₄ hu (1 : ℂ) fun t ht0 ↦
          by simpa [add_assoc] using ψT₂₄'_one_add_I_mul t ht0)
      (by simpa [mul_comm, mul_left_comm, mul_assoc, add_assoc, add_left_comm, add_comm]
        using intT_center₂₄ hu) (tendstoT₂₄ hu)

private lemma center_split₂₄ {u : ℝ} (hu : 4 < u) :
    (∫ t in Ioi (1 : ℝ), bContourIntegrandS₂₄ u (I * (t : ℂ))) =
      -(∫ t in Ioi (1 : ℝ), bContourIntegrandI₂₄ u (I * (t : ℂ))) -
        (∫ t in Ioi (1 : ℝ), bContourIntegrandT₂₄ u (I * (t : ℂ))) := by
  rw [show (∫ t in Ioi (1 : ℝ), bContourIntegrandS₂₄ u (I * (t : ℂ))) =
      ∫ t in Ioi (1 : ℝ),
        ((-bContourIntegrandI₂₄ u (I * (t : ℂ))) - bContourIntegrandT₂₄ u (I * (t : ℂ))) from
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      have hz : 0 < (I * (t : ℂ)).im := by simpa using lt_trans zero_lt_one ht
      simp only [bContourIntegrandS₂₄, bContourIntegrandI₂₄, bContourIntegrandT₂₄,
        ψI₂₄'_eq_add _ hz]
      ring]
  simpa [integral_neg, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    integral_sub (μ := volume.restrict (Ioi (1 : ℝ)))
      ((intI₂₄ hu).mono_set (Ioi_subset_Ioi zero_le_one)).neg (intT_center₂₄ hu)

private lemma J2_top₂₄ {u : ℝ} : J₁' u = J₁' u ∧ J₂' u =
    ∫ (x : ℝ) in (0 : ℝ)..1, bContourIntegrandT₂₄ u ((x : ℂ) + (1 : ℂ) * I - 1) := by
  refine ⟨rfl, intervalIntegral.integral_congr fun x hx ↦ ?_⟩
  have hmem : x ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hx
  simp [bContourIntegrandT₂₄, bContourWeight₂₄, sub_eq_add_neg, mul_assoc,
    show z₂' x = (x : ℂ) + (1 : ℂ) * I - 1 by
      have h := z₂'_eq_of_mem (t := x) hmem; linear_combination h]

private lemma J4_top₂₄ {u : ℝ} : J₄' u =
    ∫ (x : ℝ) in (1 : ℝ)..0, bContourIntegrandT₂₄ u ((x : ℂ) + (1 : ℂ) * I) := by
  dsimp [J₄']
  let g : ℝ → ℂ := fun x : ℝ => bContourIntegrandT₂₄ u ((x : ℂ) + (1 : ℂ) * I)
  rw [intervalIntegral.integral_congr fun t ht => show _ = (-1 : ℂ) * g (1 - t) by
      have hmem : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
      simp [g, bContourIntegrandT₂₄, bContourWeight₂₄, sub_eq_add_neg, mul_assoc,
        show z₄' t = ((1 - t : ℝ) : ℂ) + (1 : ℂ) * I by
          have h := z₄'_eq_of_mem (t := t) hmem; push_cast at h ⊢; linear_combination h],
    show (∫ t in (0 : ℝ)..1, (-1 : ℂ) * g (1 - t)) = ∫ t in (1 : ℝ)..0, g t by
      simp [show (∫ t in (0 : ℝ)..1, g (1 - t)) = ∫ t in (0 : ℝ)..1, g t by norm_num,
        (intervalIntegral.integral_symm (a := (0 : ℝ)) (b := (1 : ℝ)) (f := g)).symm] ]

private lemma J_vert_aux₂₄ {u : ℝ} (a : ℂ) (zp : ℝ → ℂ)
    (hzp : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → zp t = a + I * (t : ℂ)) :
    (∫ t in (0 : ℝ)..1, I * ψT₂₄' (zp t) * cexp (π * I * (u : ℂ) * zp t)) =
      I * (∫ t in Ioc (0 : ℝ) 1, bContourIntegrandT₂₄ u (a + I * (t : ℂ))) := by
  rw [intervalIntegral.integral_congr fun t ht =>
      show _ = I * bContourIntegrandT₂₄ u (a + I * (t : ℂ)) by
        have hmem : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
        simp [bContourIntegrandT₂₄, bContourWeight₂₄, hzp hmem, mul_assoc] ]
  rw [show (∫ x in (0 : ℝ)..1, I * bContourIntegrandT₂₄ u (a + I * (x : ℂ))) =
      I * ∫ x in (0 : ℝ)..1, bContourIntegrandT₂₄ u (a + I * (x : ℂ)) from
    intervalIntegral.integral_const_mul _ _, intervalIntegral.integral_of_le zero_le_one]

private lemma shift_point₂₄ {u : ℝ} (a : ℂ)
    (hψa : ∀ t : ℝ, 0 < t → ψT₂₄' (a + I * (t : ℂ)) = ψI₂₄' (I * (t : ℂ)))
    (t : ℝ) (ht : 0 < t) : bContourIntegrandT₂₄ u (a + I * (t : ℂ)) =
      bContourIntegrandI₂₄ u (I * (t : ℂ)) * (-bContourWeight₂₄ u a) := by
  simp [bContourIntegrandT₂₄, bContourIntegrandI₂₄, hψa t ht, mul_assoc,
    show bContourWeight₂₄ u (a + I * (t : ℂ)) =
      bContourWeight₂₄ u (I * (t : ℂ)) * bContourWeight₂₄ u a by
      simpa [add_comm] using bContourWeight₂₄_add u (I * (t : ℂ)) a]

private lemma hsum₂₄ {u : ℝ} (hu : 4 < u) :
    J₁' u + J₂' u + J₃' u + J₄' u + J₅' u + J₆' u =
      I * ((2 - bContourWeight₂₄ u 1 - bContourWeight₂₄ u (-1)) *
        (∫ t in Ioi (0 : ℝ), bContourIntegrandI₂₄ u (I * (t : ℂ)))) := by
  set VI : ℂ := ∫ t in Ioi (0 : ℝ), bContourIntegrandI₂₄ u (I * (t : ℂ))
  have hintI := intI₂₄ hu
  have hmem_Icc : ∀ {x : ℝ}, x ∈ uIcc (0 : ℝ) 1 → x ∈ Icc (0 : ℝ) 1 :=
    fun hx => by simpa [uIcc_of_le zero_le_one] using hx
  have hJ2_ray : J₂' u =
      (I • ∫ (t : ℝ) in Ioi (1 : ℝ), bContourIntegrandT₂₄ u ((-1 : ℂ) + I * (t : ℂ))) -
        (I • ∫ (t : ℝ) in Ioi (1 : ℝ), bContourIntegrandT₂₄ u (I * (t : ℂ))) := by
    simpa [J2_top₂₄.2] using eq_sub_of_add_eq (sub_eq_zero.mp (rectLeft₂₄ hu))
  have hJ4_ray : J₄' u =
      (I • ∫ (t : ℝ) in Ioi (1 : ℝ), bContourIntegrandT₂₄ u ((1 : ℂ) + I * (t : ℂ))) -
        (I • ∫ (t : ℝ) in Ioi (1 : ℝ), bContourIntegrandT₂₄ u (I * (t : ℂ))) := by
    simpa [J4_top₂₄] using eq_sub_of_add_eq (sub_eq_zero.mp (rectRight₂₄ hu))
  have hJ1_set : J₁' u =
      I * (∫ t in Ioc (0 : ℝ) 1, bContourIntegrandT₂₄ u ((-1 : ℂ) + I * (t : ℂ))) :=
    J_vert_aux₂₄ (u := u) (-1 : ℂ) z₁' fun ht => by simpa using z₁'_eq_of_mem ht
  have hJ3_set : J₃' u =
      I * (∫ t in Ioc (0 : ℝ) 1, bContourIntegrandT₂₄ u ((1 : ℂ) + I * (t : ℂ))) :=
    J_vert_aux₂₄ (u := u) (1 : ℂ) z₃' fun ht => by simpa using z₃'_eq_of_mem ht
  have hJ5_set : J₅' u = 2 * I * (∫ t in Ioc (0 : ℝ) 1, bContourIntegrandI₂₄ u (I * (t : ℂ))) := by
    dsimp [J₅']
    rw [intervalIntegral.integral_congr fun t ht =>
        show _ = -I * bContourIntegrandI₂₄ u (I * (t : ℂ)) by
          simp [bContourIntegrandI₂₄, bContourWeight₂₄, mul_left_comm, mul_comm,
            show z₅' t = I * (t : ℂ) by simpa using z₅'_eq_of_mem (t := t) (hmem_Icc ht)] ]
    rw [show (∫ x in (0 : ℝ)..1, -I * bContourIntegrandI₂₄ u (I * (x : ℂ))) =
        -I * ∫ x in (0 : ℝ)..1, bContourIntegrandI₂₄ u (I * (x : ℂ)) from
      intervalIntegral.integral_const_mul _ _, intervalIntegral.integral_of_le zero_le_one]
    ring
  have hJ6_set : J₆' u = -2 * I * (∫ t in Ioi (1 : ℝ), bContourIntegrandS₂₄ u (I * (t : ℂ))) := by
    dsimp [J₆']
    rw [setIntegral_congr_fun (s := Ici (1 : ℝ)) measurableSet_Ici
        fun t ht => show _ = I * bContourIntegrandS₂₄ u (I * (t : ℂ)) by
          simp [bContourIntegrandS₂₄, bContourWeight₂₄, mul_left_comm, mul_comm,
            show z₆' t = I * (t : ℂ) by simpa using z₆'_eq_of_mem (t := t) ht],
      integral_Ici_eq_integral_Ioi,
      show (∫ t in Ioi (1 : ℝ), I * bContourIntegrandS₂₄ u (I * (t : ℂ))) =
        I * ∫ t in Ioi (1 : ℝ), bContourIntegrandS₂₄ u (I * (t : ℂ)) from
        integral_const_mul (μ := volume.restrict (Ioi 1)) I _, mul_assoc]
  rw [hJ2_ray, hJ4_ray, hJ1_set, hJ3_set, hJ5_set, hJ6_set, center_split₂₄ hu]
  have hfull (a : ℂ) (hpt : ∀ t : ℝ, 0 < t →
      bContourIntegrandT₂₄ u (a + I * (t : ℂ)) =
        bContourIntegrandI₂₄ u (I * (t : ℂ)) * (-bContourWeight₂₄ u a)) :
      (∫ t in Ioc (0 : ℝ) 1, bContourIntegrandT₂₄ u (a + I * (t : ℂ))) +
          (∫ t in Ioi (1 : ℝ), bContourIntegrandT₂₄ u (a + I * (t : ℂ))) =
        (-VI) * bContourWeight₂₄ u a := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht => hpt t ht.1,
      setIntegral_congr_fun measurableSet_Ioi fun t ht => hpt t (lt_trans (by norm_num) ht)]
    simpa [mul_assoc, mul_left_comm, mul_comm, VI] using
      (Eq.symm (setIntegral_Ioi0_eq_add_Ioc_Ioi₂₄
        (by simpa [mul_assoc, IntegrableOn] using hintI.mul_const (-bContourWeight₂₄ u a)))).trans
        (integral_mul_const (μ := volume.restrict (Ioi (0 : ℝ)))
          (r := -bContourWeight₂₄ u a) (f := fun t : ℝ => bContourIntegrandI₂₄ u (I * (t : ℂ))))
  have hL := hfull (-1 : ℂ) (shift_point₂₄ (u := u) (-1 : ℂ) ψT₂₄'_neg_one_add_I_mul)
  have hR := hfull (1 : ℂ) (shift_point₂₄ (u := u) (1 : ℂ) ψT₂₄'_one_add_I_mul)
  have hC := setIntegral_Ioi0_eq_add_Ioc_Ioi₂₄ (f := fun t : ℝ =>
    bContourIntegrandI₂₄ u (I * (t : ℂ))) hintI
  simp only [smul_eq_mul]
  linear_combination I * hL + I * hR - 2 * I * hC

/-- **Laplace representation of `b₂₄'`** [CKMRV, (3.5)]: for real $u > 4$, the radial profile
$b'_{24}$ (`b₂₄'`) satisfies

$$b'_{24}(u) = -4 i \sin^2\!\left(\frac{\pi u}{2}\right)
\int_0^\infty \psi_I(it)\, e^{-\pi u t}\, dt,$$

where $\psi_I$ (`ψI₂₄'`) is the form of [CKMRV, (3.1)] extended by $0$ outside $\mathbb{H}$. -/
public theorem b₂₄Radial_eq_laplace : ∀ u : ℝ, 4 < u →
    b₂₄' u = -4 * I * (Real.sin (π * u / 2)) ^ 2 *
      ∫ t in Set.Ioi (0 : ℝ), ψI₂₄' (I * t) * Real.exp (-π * u * t) := by
  intro u hu
  have hVI : (∫ t in Ioi (0 : ℝ), ψI₂₄' (I * t) * (Real.exp (-π * u * t) : ℂ)) =
      -∫ t in Ioi (0 : ℝ), bContourIntegrandI₂₄ u (I * (t : ℂ)) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by
      simp [bContourIntegrandI₂₄, bContourWeight₂₄_I_mul]
  have hw1 : bContourWeight₂₄ u 1 = cexp (((π * u : ℝ) : ℂ) * I) := by
    simp [bContourWeight₂₄]; ring_nf
  have hwm1 : bContourWeight₂₄ u (-1) = cexp (-(((π * u : ℝ) : ℂ) * I)) := by
    simp [bContourWeight₂₄]; ring_nf
  have htrig := exp_add_exp_sub_two_eq_neg_four_sin_sq₂₄ u
  rw [b₂₄', hsum₂₄ hu, hVI, hw1, hwm1]
  rw [show (2 : ℂ) - cexp (((π * u : ℝ) : ℂ) * I) - cexp (-(((π * u : ℝ) : ℂ) * I)) =
      ((4 * (Real.sin (π * u / 2)) ^ 2 : ℝ) : ℂ) by linear_combination -htrig]
  push_cast
  ring

end

end MathlibExt.Geometry.SpherePacking.Dim24
