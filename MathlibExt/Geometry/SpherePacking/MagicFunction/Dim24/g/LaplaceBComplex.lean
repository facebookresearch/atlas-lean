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
`ψ_I`, `ψ_S`, `ψ_T` of Cohn, Kumar, Miller, Radchenko and Viazovska); split the source file into
several files; adapted the proofs to the current Mathlib API.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.LaplaceAComplex
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.LaplaceB
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.b.Schwartz

/-!
# The complex-analytic extension of `b₂₄'`

The six contour pieces `J₁', …, J₆'` of the `-1` eigenfunction [CKMRV, proof of Lemma 3.1] make
sense for a complex parameter `u`. The first five are integrals over `[0, 1]` of bounded
functions times `e^{πiuz(t)}` (on `z₁'` and `z₃'` the kernel `ψ_T` equals `ψ_I` on `z₅'`, which is
`ψ_S(i/t)(it)¹⁰`, bounded), and the last one is `∫_{t ≥ 1} ψ_S(it) e^{-πut} dt` with `ψ_S(it)`
bounded. Their sum `bPrimeC₂₄` is analytic on the right half-plane and restricts to `b₂₄'` on
`ℝ`.

## Main definitions

* `bPrimeC₂₄`: the complex-parameter extension of `b₂₄'`.

## Main statements

* `bPrimeC₂₄_ofReal`, `bPrimeC₂₄_analyticOnNhd`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 3.
-/

open Complex (rightHalfPlane isOpen_rightHalfPlane)

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped Topology Interval
open Complex Real MeasureTheory Filter Set
  MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations b.RealIntegrals
open MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies.IntegralReps
  (differentiableAt_intervalIntegral_mul_exp)

noncomputable section

/-- The piece `J₁'` with a complex parameter: for $u \in \mathbb{C}$,
$\int_0^1 i\, \psi_T(z)\, e^{\pi i u z}\, dt$ with $z = -1 + it$, where $\psi_T$ (`ψT₂₄'`) is
extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def J₁'C (u : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, I * ψT₂₄' (z₁' t) * cexp (π * I * u * (z₁' t))

/-- The piece `J₂'` with a complex parameter: for $u \in \mathbb{C}$,
$\int_0^1 \psi_T(z)\, e^{\pi i u z}\, dt$ with $z = -1 + t + i$, where $\psi_T$ (`ψT₂₄'`) is
extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def J₂'C (u : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ψT₂₄' (z₂' t) * cexp (π * I * u * (z₂' t))

/-- The piece `J₃'` with a complex parameter: for $u \in \mathbb{C}$,
$\int_0^1 i\, \psi_T(z)\, e^{\pi i u z}\, dt$ with $z = 1 + it$, where $\psi_T$ (`ψT₂₄'`) is
extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def J₃'C (u : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, I * ψT₂₄' (z₃' t) * cexp (π * I * u * (z₃' t))

/-- The piece `J₄'` with a complex parameter: for $u \in \mathbb{C}$,
$\int_0^1 (-1)\, \psi_T(z)\, e^{\pi i u z}\, dt$ with $z = 1 - t + i$, where $\psi_T$ (`ψT₂₄'`)
is extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def J₄'C (u : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, -1 * ψT₂₄' (z₄' t) * cexp (π * I * u * (z₄' t))

/-- The piece `J₅'` with a complex parameter: for $u \in \mathbb{C}$,
$-2 \int_0^1 i\, \psi_I(z)\, e^{\pi i u z}\, dt$ with $z = it$, where $\psi_I$ (`ψI₂₄'`) is
extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def J₅'C (u : ℂ) : ℂ :=
  -2 * ∫ t in (0 : ℝ)..1, I * ψI₂₄' (z₅' t) * cexp (π * I * u * (z₅' t))

/-- The piece `J₆'` with a complex parameter: for $u \in \mathbb{C}$,
$-2 \int_{[1, \infty)} i\, \psi_S(z)\, e^{\pi i u z}\, dt$ with $z = it$, where $\psi_S$
(`ψS₂₄'`) is extended by $0$ outside $\mathbb{H}$ (a non-integrable integrand gives the
value $0$). -/
@[expose] public def J₆'C (u : ℂ) : ℂ :=
  -2 * ∫ t in Ici (1 : ℝ), I * ψS₂₄' (z₆' t) * cexp (π * I * u * (z₆' t))

/-- The complex-parameter extension of the radial profile `b₂₄'` of [CKMRV, proof of Lemma 3.1]:
for $u \in \mathbb{C}$, the sum `J₁'C u + ⋯ + J₆'C u` of the six complexified contour pieces. It
is analytic on the right half-plane (`bPrimeC₂₄_analyticOnNhd`) and restricts to `b₂₄'` on real
parameters (`bPrimeC₂₄_ofReal`). -/
@[expose] public def bPrimeC₂₄ (u : ℂ) : ℂ :=
  J₁'C u + J₂'C u + J₃'C u + J₄'C u + J₅'C u + J₆'C u

/-- For every real $u$, `bPrimeC₂₄` at $u$ equals the radial profile $b'_{24}(u)$ (`b₂₄'`). -/
public lemma bPrimeC₂₄_ofReal (u : ℝ) : bPrimeC₂₄ (u : ℂ) = b₂₄' u := by
  simp [bPrimeC₂₄, b₂₄', J₁'C, J₂'C, J₃'C, J₄'C, J₅'C, J₆'C, J₁', J₂', J₃', J₄', J₅', J₆']

private lemma mem_Ioc_of_mem_uIoc₂₄ {t : ℝ} (ht : t ∈ Ι (0 : ℝ) 1) : t ∈ Ioc (0 : ℝ) 1 := by
  simpa using ht

/-- Shared differentiability argument for `J₁'C`, …, `J₅'C`. -/
private lemma integral_ψ_exp_differentiable₂₄ {ψ : ℂ → ℂ} {z : ℝ → ℂ} {M : ℝ} (c : ℂ)
    (hz : Continuous z) (hψz : ContinuousOn (fun t : ℝ => ψ (z t)) (Ι (0 : ℝ) 1))
    (hψb : ∀ t ∈ Ι (0 : ℝ) 1, ‖ψ (z t)‖ ≤ M) (hzb : ∀ t ∈ Ι (0 : ℝ) 1, ‖z t‖ ≤ 2) :
    Differentiable ℂ (fun u : ℂ => ∫ t in (0 : ℝ)..1, c * ψ (z t) * cexp (π * I * u * (z t))) :=
  fun u0 => by
  have h : (fun u : ℂ => ∫ t in (0 : ℝ)..1, c * ψ (z t) * cexp (π * I * u * (z t))) =
      fun u : ℂ => ∫ t in (0 : ℝ)..1, (c * ψ (z t)) * cexp (u * (π * I * z t)) :=
    funext fun u => intervalIntegral.integral_congr fun t _ => by
      rw [show (π : ℂ) * I * u * z t = u * (π * I * z t) by ring]
  rw [h]
  refine differentiableAt_intervalIntegral_mul_exp u0 (‖c‖ * M) (2 * π)
    (continuousOn_const.mul hψz) (by fun_prop) (fun t ht => ?_) (fun t ht => ?_)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hψb t ht) (norm_nonneg _)
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hzb t ht) Real.pi_pos.le

private lemma continuousOn_ψT₂₄'_comp {z : ℝ → ℂ} (hz : Continuous z)
    (hIm : ∀ t ∈ Ι (0 : ℝ) 1, 0 < (z t).im) :
    ContinuousOn (fun t : ℝ => ψT₂₄' (z t)) (Ι (0 : ℝ) 1) :=
  ψT₂₄'_holo.continuousOn.comp hz.continuousOn fun t ht => hIm t ht

private lemma exists_bound_ψI₂₄'_z₅' : ∃ M, ∀ t ∈ Ι (0 : ℝ) 1, ‖ψI₂₄' (z₅' t)‖ ≤ M := by
  obtain ⟨M, hM⟩ := b.exists_bound_norm_ψS₂₄_resToImagAxis_Ici_one
  refine ⟨M, fun t ht => ?_⟩
  have ht' := mem_Ioc_of_mem_uIoc₂₄ ht
  have hψ : ‖ψS₂₄.resToImagAxis (1 / t)‖ ≤ M := hM (1 / t) (by
    rw [le_div_iff₀ ht'.1]; linarith [ht'.2])
  rw [b.Schwartz.J5Smooth.ψI₂₄'_z₅'_eq t ht', norm_mul, norm_pow, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_of_nonneg ht'.1.le]
  calc ‖ψS₂₄.resToImagAxis (1 / t)‖ * t ^ 10 ≤ M * 1 :=
        mul_le_mul hψ (pow_le_one₀ ht'.1.le ht'.2) (by positivity) ((norm_nonneg _).trans hψ)
    _ = M := mul_one M

private lemma norm_z₃'_le_two {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖z₃' t‖ ≤ 2 := by
  rw [z₃'_eq_of_mem ht]
  have h := norm_add_le (1 : ℂ) (I * t)
  rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg ht.1] at h
  linarith [ht.2]

private lemma J₁'C_differentiable : Differentiable ℂ J₁'C := by
  obtain ⟨M, hM⟩ := exists_bound_ψI₂₄'_z₅'
  exact integral_ψ_exp_differentiable₂₄ I continuous_z₁'
    (continuousOn_ψT₂₄'_comp continuous_z₁' fun t ht => im_z₁'_pos (mem_Ioc_of_mem_uIoc₂₄ ht))
    (fun t ht => by
      rw [b.PsiParamRelations.ψT₂₄'_z₁'_eq_ψI₂₄'_z₅' t
        (mem_Icc_of_Ioc (mem_Ioc_of_mem_uIoc₂₄ ht))]
      exact hM t ht) fun t _ => norm_z₁'_le_two t

private lemma J₃'C_differentiable : Differentiable ℂ J₃'C := by
  obtain ⟨M, hM⟩ := exists_bound_ψI₂₄'_z₅'
  exact integral_ψ_exp_differentiable₂₄ I continuous_z₃'
    (continuousOn_ψT₂₄'_comp continuous_z₃' fun t ht => im_z₃'_pos (mem_Ioc_of_mem_uIoc₂₄ ht))
    (fun t ht => by
      rw [b.PsiParamRelations.ψT₂₄'_z₃'_eq_ψI₂₄'_z₅' t
        (mem_Icc_of_Ioc (mem_Ioc_of_mem_uIoc₂₄ ht))]
      exact hM t ht) fun t ht => norm_z₃'_le_two (mem_Icc_of_Ioc (mem_Ioc_of_mem_uIoc₂₄ ht))

private lemma exists_bound_ψT₂₄'_comp {z : ℝ → ℂ} (hz : Continuous z)
    (hIm : ∀ t, 0 < (z t).im) : ∃ M, ∀ t ∈ Ι (0 : ℝ) 1, ‖ψT₂₄' (z t)‖ ≤ M := by
  have hc : Continuous fun t => ψT₂₄' (z t) := by
    rw [← continuousOn_univ]
    exact ψT₂₄'_holo.continuousOn.comp hz.continuousOn fun t _ => hIm t
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨M, fun t ht => hM t (mem_Icc_of_Ioc (mem_Ioc_of_mem_uIoc₂₄ ht))⟩

private lemma J₂'C_differentiable : Differentiable ℂ J₂'C := by
  obtain ⟨M, hM⟩ := exists_bound_ψT₂₄'_comp continuous_z₂' im_z₂'_pos_all
  rw [show J₂'C = fun u : ℂ => ∫ t in (0 : ℝ)..1, 1 * ψT₂₄' (z₂' t) * cexp (π * I * u * (z₂' t))
    from funext fun u => by simp only [J₂'C, one_mul] ]
  exact integral_ψ_exp_differentiable₂₄ 1 continuous_z₂'
    (continuousOn_ψT₂₄'_comp continuous_z₂' fun t _ => im_z₂'_pos_all t) hM
    fun t _ => norm_z₂'_le_two t

private lemma J₄'C_differentiable : Differentiable ℂ J₄'C := by
  obtain ⟨M, hM⟩ := exists_bound_ψT₂₄'_comp continuous_z₄' im_z₄'_pos_all
  exact integral_ψ_exp_differentiable₂₄ (-1) continuous_z₄'
    (continuousOn_ψT₂₄'_comp continuous_z₄' fun t _ => im_z₄'_pos_all t) hM
    fun t _ => norm_z₄'_le_two t

private lemma J₅'C_differentiable : Differentiable ℂ J₅'C := by
  obtain ⟨M, hM⟩ := exists_bound_ψI₂₄'_z₅'
  exact (integral_ψ_exp_differentiable₂₄ I continuous_z₅'
    (ψI₂₄'_holo.continuousOn.comp continuous_z₅'.continuousOn fun t ht =>
      im_z₅'_pos (mem_Ioc_of_mem_uIoc₂₄ ht)) hM
    fun t _ => (norm_z₅'_le_one t).trans (by norm_num)).const_mul (-2)

private lemma J₆'C_differentiableOn : DifferentiableOn ℂ J₆'C rightHalfPlane := by
  obtain ⟨C, hC⟩ := exists_bound_psiS_I_mul
  have hcont : ContinuousOn (fun t : ℝ => I * ψS₂₄' (I * t)) (Ici (1 : ℝ)) :=
    continuousOn_const.mul (ψS₂₄'_holo.continuousOn.comp (by fun_prop) fun t ht => by
      change 0 < (I * (t : ℂ)).im
      simpa using lt_of_lt_of_le zero_lt_one ht)
  have hbound : ∀ t : ℝ, 1 ≤ t → ‖I * ψS₂₄' (I * t)‖ ≤ max C 0 := fun t ht => by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (hC t (by linarith)).trans ?_
    calc C * Real.exp (-π * t) ≤ max C 0 * Real.exp (-π * t) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])) (le_max_right _ _)
      _ = max C 0 := mul_one _
  have h : J₆'C = fun u : ℂ =>
      -2 * ∫ t in Ici (1 : ℝ), (I * ψS₂₄' (I * t)) * cexp (u * (-(π : ℂ) * (t : ℂ))) :=
    funext fun u => by
      simp only [J₆'C]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      rw [z₆'_eq_of_mem ht]
      congr 2
      linear_combination (π : ℂ) * u * t * I_sq
  rw [h]
  exact (differentiableOn_integral_Ici_one_mul_exp hcont hbound).const_mul (-2)

/-- `bPrimeC₂₄` is analytic at every point of the right half-plane
$\{u \in \mathbb{C} : \operatorname{Re} u > 0\}$. -/
public lemma bPrimeC₂₄_analyticOnNhd : AnalyticOnNhd ℂ bPrimeC₂₄ rightHalfPlane :=
  ((((((J₁'C_differentiable.fun_add J₂'C_differentiable).fun_add
    J₃'C_differentiable).fun_add J₄'C_differentiable).fun_add
    J₅'C_differentiable).differentiableOn.fun_add J₆'C_differentiableOn).congr
    fun _ _ => rfl).analyticOnNhd isOpen_rightHalfPlane

end

end MathlibExt.Geometry.SpherePacking.Dim24
