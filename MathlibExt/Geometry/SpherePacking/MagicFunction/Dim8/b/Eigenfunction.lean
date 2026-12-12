/-
Copyright (c) 2025 Sphere Packing in Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sphere Packing in Lean contributors
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/b/Eigenfunction.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking`; adapted the proofs to
the current Mathlib API and replaced helpers by Mathlib or ATLAS declarations;
then renamed, privatized and deduplicated declarations and cited the published sources by
statement number; moved the generic segment and wedge-limit lemmas to
`MathlibExt/Geometry/SpherePacking/MagicFunction/WedgeSetContour.lean`.
-/
module
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.b.Schwartz
public import MathlibExt.Geometry.SpherePacking.MagicFunction.WedgeSetContour
public import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Generators
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.b.PsiBounds
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Measure
import MathlibExt.Analysis.Distribution.RadialSchwartzCutoff
import MathlibExt.Analysis.Distribution.SchwartzFourierEven
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.SpecialFunctions.Gaussian.EvenDimFourier

/-!
# Fourier permutations for `b`

This file combines contour permutation identities for the integrals defining `b` to show that `b`
is a `(-1)`-eigenfunction of the Fourier transform on `EuclideanSpace ℝ (Fin 8)`. The dimension-
agnostic abstract Fourier-permutation step `perm_J₁_J₂_of` is bundled here.

## Main statement
* `eig_b`

## References

* [Via] M. S. Viazovska, *The sphere packing problem in dimension 8*, Ann. of Math. (2) 185 (2017),
  no. 3, 991–1015, arXiv:1603.04246; equations and propositions are numbered as in the
  Annals version.
-/

open MathlibExt.ThetaConstants MathlibExt.Discriminant MathlibExt.SlashGenerators
  MathlibExt.ImaginaryAxis MathlibExt.QSeries
open MathlibExt.Geometry.SpherePacking.MagicFunction.b MathlibExt.RadialSchwartz

open MathlibExt.Gaussian

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology Real Interval
open Set Complex Real MeasureTheory Filter MathlibExt.Geometry.SpherePacking

/-- For real $r$, the function $\Psi_1'(r, z) = \psi_T'(z)\,e^{\pi i r z}$ of $z \in \mathbb{C}$,
where $\psi_T'$ is `ψT'`, Viazovska's $\psi_T$ on $\mathbb{H}$ extended by $0$ to $\mathbb{C}$. It
is the integrand, against $dz$, of the contour integrals `J₁'`, `J₂'`, `J₃'` and `J₄'` defining $b$.
-/
@[expose] public def Ψ₁' (r : ℝ) (z : ℂ) : ℂ := ψT' z * cexp ((π : ℂ) * I * (r : ℂ) * z)

/-- For real $r$, the function $\Psi_1^{F}(r, z) = \psi_T'(z)\,(i/z)^4\,e^{\pi i r (-1/z)}$ of
$z \in \mathbb{C}$, where $\psi_T'$ is `ψT'`, Viazovska's $\psi_T$ on $\mathbb{H}$ extended by $0$
to $\mathbb{C}$. It is the integrand of the curve integrals giving the Fourier transforms of `J₁`
and `J₂` (`fourier_J₁_eq_curveIntegral`, `fourier_J₂_eq_curveIntegral`). -/
@[expose] public def Ψ₁_fourier (r : ℝ) (z : ℂ) : ℂ :=
  ψT' z * (((I : ℂ) / z) ^ (4 : ℕ)) * cexp ((π : ℂ) * I * (r : ℂ) * (-1 / z))

/-- Modular relation for `ψT'` under Mobius inversion `z ↦ -1 / z`. -/
private lemma ψT'_mobiusInv_eq_div (z : ℂ) (hz : 0 < z.im) :
    ψT' (mobiusInv z) = -(ψT' z) / z ^ (2 : ℕ) := by
  let zH : UpperHalfPlane := ⟨z, hz⟩
  have hz0 : (zH : ℂ) ≠ 0 :=
    fun hz0 => hz.ne' (by simpa [zH] using congrArg Complex.im hz0)
  have hdiv : ψT (UpperHalfPlane.mk (-zH)⁻¹ zH.im_inv_neg_coe_pos) =
      (-ψT zH) / (zH : ℂ) ^ (2 : ℕ) :=
    (eq_div_iff (pow_ne_zero 2 hz0)).2 <| by
      simpa using (SlashInvariantForm.slash_S_apply (f := ψT) (k := (-2 : ℤ)) (z := zH)).symm.trans
        (congrArg (fun F : UpperHalfPlane → ℂ => F zH) ψT_slash_S)
  have hz' : 0 < (mobiusInv z).im := by
    simpa [mobiusInv, Complex.inv_im, div_eq_mul_inv] using
      div_pos hz (Complex.normSq_pos.2 fun hz0 => hz.ne' (by simp [hz0]))
  calc
    ψT' (mobiusInv z) = ψT ⟨mobiusInv z, hz'⟩ := by simp [ψT', hz']
    _ = ψT (UpperHalfPlane.mk (-zH)⁻¹ zH.im_inv_neg_coe_pos) := by
      congr 1; ext1; simp [zH, mobiusInv, inv_neg]
    _ = (-ψT zH) / (zH : ℂ) ^ (2 : ℕ) := hdiv
    _ = -(ψT' z) / z ^ (2 : ℕ) := by simp [ψT', hz, zH, div_eq_mul_inv]

/-- For real $r$ and $z \in \mathbb{C}$ with $\operatorname{Im} z > 0$,
$\Psi_1^{F}(r, z) = -\mu'(z)\,\Psi_1'(r, \mu(z))$, where $\mu(z) = -1/z$ is `mobiusInv`,
$\Psi_1^{F}$ is `Ψ₁_fourier` and $\Psi_1'$ is `Ψ₁'`. -/
public lemma Ψ₁_fourier_eq_neg_deriv_mul (r : ℝ) (z : ℂ) (hz : 0 < z.im) :
    Ψ₁_fourier r z = -(deriv mobiusInv z) * Ψ₁' r (mobiusInv z) := by
  have hz0 : z ≠ 0 := fun hz0 => (ne_of_gt hz) (by simp [hz0])
  have hψz_eq : ψT' (mobiusInv z) = -(ψT' z) / z ^ (2 : ℕ) := ψT'_mobiusInv_eq_div (z := z) hz
  have hmob : mobiusInv z = (-1 : ℂ) / z := by simp [mobiusInv, div_eq_mul_inv]
  have hI4 : (Complex.I : ℂ) ^ (4 : ℕ) = 1 := by simp
  by_cases hψz : ψT' z = 0
  · simp [Ψ₁', Ψ₁_fourier, hψz,
      show ψT' (mobiusInv z) = 0 by simpa [hψz] using hψz_eq, mul_assoc, mul_left_comm, mul_comm]
  simp only [Ψ₁', Ψ₁_fourier, hmob, deriv_mobiusInv,
    show ψT' ((-1 : ℂ) / z) = -(ψT' z) / z ^ (2 : ℕ) by simpa [hmob] using hψz_eq,
    div_pow, hI4]
  field_simp [hz0, hψz]

section Integral_Permutations

open scoped Real
open Set Complex Real MeasureTheory MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  intervalIntegral
open MathlibExt.RadialSchwartz
open MathlibExt.Geometry.SpherePacking.Contour

section PermJ12

open MeasureTheory Set Complex Real
open Filter
open scoped Interval

/-- For every $f : \mathbb{C} \to \mathbb{C}$, the curve integral of $f(z)\,dz$ along the segment
from $1$ to $1 + i$ equals $\int_0^1 i\,f(z_3'(t))\,dt$, where $z_3'(t) = 1 + it$ for $t \in [0, 1]$
(`z₃'`). Both sides follow Lean's convention that a non-integrable integral is $0$. -/
public lemma curveIntegral_segment_z₃ (f : ℂ → ℂ) :
    (∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I), scalarOneForm f z) =
      ∫ t in (0 : ℝ)..1, (Complex.I : ℂ) * f (z₃' t) := by
  simpa using curveIntegral_segment_eq_intervalIntegral (1 : ℂ) ((1 : ℂ) + Complex.I) f z₃'
    lineMap_z₃_eq_z₃'

/-- For every $f : \mathbb{C} \to \mathbb{C}$, the curve integral of $f(z)\,dz$ along the segment
from $1 + i$ to $i$ equals $\int_0^1 -f(z_4'(t))\,dt$, where $z_4'(t) = 1 - t + i$ for
$t \in [0, 1]$ (`z₄'`). Both sides follow Lean's convention that a non-integrable integral is $0$.
-/
public lemma curveIntegral_segment_z₄ (f : ℂ → ℂ) :
    (∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I, scalarOneForm f z) =
      ∫ t in (0 : ℝ)..1, (-1 : ℂ) * f (z₄' t) := by
  simpa using curveIntegral_segment_eq_intervalIntegral ((1 : ℂ) + Complex.I) Complex.I f z₄'
    lineMap_z₄_eq_z₄'

/-- For real $r$,
$J_3'(r) + J_4'(r) = \int_{[1, 1+i]} \Psi_1'(r, z)\,dz + \int_{[1+i, i]} \Psi_1'(r, z)\,dz$, where
$J_3'$ and $J_4'$ are the contour integrals `RealIntegrals.J₃'` and `RealIntegrals.J₄'`, $\Psi_1'$
is `Ψ₁'`, and $\int_{[a,b]} F(z)\,dz$ denotes the curve integral of $F$ along the segment from $a$
to $b$. -/
public lemma J₃'_add_J₄'_eq_curveIntegral_segments (r : ℝ) :
    MagicFunction.b.RealIntegrals.J₃' r + MagicFunction.b.RealIntegrals.J₄' r =
      (∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I),
          scalarOneForm (Ψ₁' r) z) +
        ∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I,
          scalarOneForm (Ψ₁' r) z := by
  simpa [MagicFunction.b.RealIntegrals.J₃', MagicFunction.b.RealIntegrals.J₄', Ψ₁',
    mul_assoc, mul_left_comm, mul_comm] using congrArg₂ (· + ·)
      (curveIntegral_segment_z₃ (f := Ψ₁' r)).symm
      (curveIntegral_segment_z₄ (f := Ψ₁' r)).symm

/-- For real $r$, $J_1'(r) = \int_{(0, 1]} i\,\psi_T'(z_1'(t))\,e^{\pi i r z_1'(t)}\,dt$, where
$J_1'$ is `RealIntegrals.J₁'`, $z_1'(t) = -1 + it$ for $t \in [0, 1]$ (`z₁'`), and where $\psi_T'$
is `ψT'`, Viazovska's $\psi_T$ on $\mathbb{H}$ extended by $0$ to $\mathbb{C}$. -/
public lemma J₁'_eq_Ioc (r : ℝ) :
    MagicFunction.b.RealIntegrals.J₁' r =
      ∫ t in Ioc (0 : ℝ) 1,
        (Complex.I : ℂ) * ψT' (z₁' t) * cexp ((π : ℂ) * I * (r : ℂ) * (z₁' t)) := by
  simp [MagicFunction.b.RealIntegrals.J₁', intervalIntegral_eq_integral_uIoc, zero_le_one,
    uIoc_of_le, mul_assoc, mul_left_comm, mul_comm]

open scoped ModularForm

/-- Modular rewrite for `ψT'` on the line `z₁line`, in terms of `ψS` on the imaginary axis. -/
private lemma ψT'_z₁line_eq (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ψT' (z₁line t) = ψS.resToImagAxis (1 / t) * ((Complex.I : ℂ) * (t : ℂ)) ^ (2 : ℕ) := by
  simpa [MathlibExt.Geometry.SpherePacking.Contour.z₁'_eq_z₁line (t := t) (mem_Icc_of_Ioc ht)] using
    MagicFunction.b.Schwartz.J1Smooth.ψT'_z₁'_eq (t := t) ht

/-- Continuity of `t ↦ ψT' (z₁line t)` on `Ioc (0, 1)`. -/
private lemma continuousOn_ψT'_z₁line :
    ContinuousOn (fun t : ℝ => ψT' (z₁line t)) (Ioc (0 : ℝ) 1) :=
  MagicFunction.continuousOn_ψT'_Ioc_of
      (k := 2) (ψS := ψS) (ψT' := ψT') (z := z₁line)
      (Function.continuousOn_resToImagAxis_Ici_one_of (F := ψS)
        MagicFunction.b.PsiBounds.continuous_ψS)
      (fun t ht => by simpa using ψT'_z₁line_eq (t := t) ht)

/-- For real $r$, $J_2'(r) = \int_{(0, 1]} \psi_T'(z_2'(t))\,e^{\pi i r z_2'(t)}\,dt$, where $J_2'$
is `RealIntegrals.J₂'`, $z_2'(t) = -1 + t + i$ for $t \in [0, 1]$ (`z₂'`), and where $\psi_T'$ is
`ψT'`, Viazovska's $\psi_T$ on $\mathbb{H}$ extended by $0$ to $\mathbb{C}$. -/
public lemma J₂'_eq_Ioc (r : ℝ) :
    MagicFunction.b.RealIntegrals.J₂' r =
      ∫ t in Ioc (0 : ℝ) 1,
        ψT' (z₂' t) * cexp ((π : ℂ) * I * (r : ℂ) * (z₂' t)) := by
  simp [MagicFunction.b.RealIntegrals.J₂', intervalIntegral_eq_integral_uIoc, zero_le_one,
    uIoc_of_le, mul_assoc, mul_left_comm, mul_comm]

/-- Continuity of `t ↦ ψT' (z₂line t)` on `ℝ`. -/
private lemma continuous_ψT'_z₂line : Continuous fun t : ℝ => ψT' (z₂line t) := by
  simpa using
    MathlibExt.Geometry.SpherePacking.Integration.continuous_comp_upperHalfPlane_mk
      (ψT := ψT) (ψT' := ψT') (MagicFunction.b.PsiBounds.continuous_ψT)
      (z := z₂line) continuous_z₂line (fun t => by simp [z₂line]) (fun t => by simp [ψT', z₂line])

/-- Uniform boundedness of `‖ψT' (z₂' t)‖` on `Ioc (0, 1)`. -/
private lemma exists_bound_norm_ψT'_z₂' :
    ∃ M, ∀ t ∈ Ioc (0 : ℝ) 1, ‖ψT' (z₂' t)‖ ≤ M := by
  obtain ⟨M, hM⟩ := Integration.exists_bound_norm_uIoc_zero_one_of_continuous
      (f := fun t : ℝ => ψT' (z₂line t)) continuous_ψT'_z₂line
  refine ⟨M, fun t ht => ?_⟩
  simpa [MathlibExt.Geometry.SpherePacking.Contour.z₂'_eq_z₂line (t := t) (mem_Icc_of_Ioc ht)] using
    hM t (by simpa [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht)

end Integral_Permutations.PermJ12
end

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.Fourier

namespace MathlibExt.Geometry.SpherePacking.MagicFunction

open scoped Interval Topology
open MeasureTheory Set Complex Real Filter
open MathlibExt.Geometry.SpherePacking.Integration (μIoc01)

noncomputable section

/-- Algebraic identity: `t^k * (1/t)^(k+2) = 1/t²` for `t > 0`. -/
private lemma pow_mul_one_div_pow_add_two {t : ℝ} (ht0 : 0 < t) (k : ℕ) :
    (t ^ k) * (1 / t) ^ (k + 2) = 1 / t ^ (2 : ℕ) := by
  calc (t ^ k) * (1 / t) ^ (k + 2)
      = (t ^ k * (1 / t) ^ k) * (1 / t) ^ (2 : ℕ) := by simp [pow_add]; ac_rfl
    _ = ((t * (1 / t)) ^ k) * (1 / t) ^ (2 : ℕ) := by simp [mul_pow, mul_assoc]
    _ = 1 / t ^ (2 : ℕ) := by simp [one_div, ht0.ne']

/-- Integrability on `μIoc01` of the dominating function `Cψ * (1/t² * exp(-π/t))`. -/
private lemma integrable_const_mul_one_div_sq_mul_exp_neg_pi_div (Cψ : ℝ) :
    Integrable (fun t : ℝ ↦ (Cψ : ℝ) * ((1 / t ^ 2) * rexp (-Real.pi / t))) μIoc01 := by
  have h0 : IntegrableOn (fun t : ℝ ↦ (1 / t ^ 2) * rexp (-Real.pi / t))
      (Ioc (0 : ℝ) 1) volume := by
    simpa using Integration.integrableOn_one_div_sq_mul_exp_neg_div
      (c := Real.pi) (by simpa using Real.pi_pos)
  simpa [μIoc01, mul_assoc, mul_left_comm, mul_comm] using
    (show Integrable (fun t : ℝ ↦ (1 / t ^ 2) * rexp (-Real.pi / t))
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) by
      simpa [MeasureTheory.IntegrableOn] using h0).const_mul Cψ

/-- Pointwise bound: from `nh ≤ Cψ * exp(-π/t) * t^k` and `0 ≤ nh`, `0 < t`, deduce
`‖nh * (1/t)^(k+2)‖ ≤ Cψ * (1/t² * exp(-π/t))`. -/
private lemma norm_mul_one_div_pow_le_const_one_div_sq_mul_exp
    {nh t Cψ : ℝ} (k : ℕ) (ht0 : 0 < t) (hnh : 0 ≤ nh)
    (hb : nh ≤ (Cψ : ℝ) * rexp (-Real.pi / t) * t ^ k) :
    ‖nh * (1 / t) ^ (k + 2)‖ ≤ (Cψ : ℝ) * ((1 / t ^ 2) * rexp (-Real.pi / t)) := by
  have hpow_nonneg : 0 ≤ (1 / t : ℝ) ^ (k + 2) := pow_nonneg (one_div_nonneg.2 ht0.le) (k + 2)
  have hnorm : ‖nh * (1 / t) ^ (k + 2)‖ = nh * (1 / t) ^ (k + 2) :=
    Real.norm_of_nonneg (mul_nonneg hnh hpow_nonneg)
  rw [hnorm]
  refine (mul_le_mul_of_nonneg_right hb hpow_nonneg).trans_eq ?_
  calc ((Cψ : ℝ) * rexp (-Real.pi / t) * t ^ k) * (1 / t) ^ (k + 2)
      = (Cψ : ℝ) * (rexp (-Real.pi / t) * (t ^ k * (1 / t) ^ (k + 2))) := by ac_rfl
    _ = (Cψ : ℝ) * (rexp (-Real.pi / t) * (1 / t ^ (2 : ℕ))) := by
          rw [pow_mul_one_div_pow_add_two ht0 k]
    _ = (Cψ : ℝ) * ((1 / t ^ (2 : ℕ)) * rexp (-Real.pi / t)) := by ac_rfl

/-- Let $\psi : \mathbb{C} \to \mathbb{C}$, $k \in \mathbb{N}$ and $C \in \mathbb{R}$, and let
$\ell_1(t) = -1 + it$ (`Contour.z₁line`). If $t \mapsto \psi(\ell_1(t))$ is continuous on $(0, 1]$
and $\lVert \psi(\ell_1(t))\rVert \le C\,e^{-\pi/t}\,t^k$ for all $t \in (0, 1]$, then
$t \mapsto \lVert \psi(\ell_1(t))\rVert\,(1/t)^{k+2}$ is integrable for Lebesgue measure restricted
to $(0, 1]$ (`μIoc01`). -/
public lemma integrable_norm_ψT'_z₁line_mul_one_div_pow_add_two
    (ψT' : ℂ → ℂ) (k : ℕ) (Cψ : ℝ)
    (hcont : ContinuousOn (fun t : ℝ => ψT' (Contour.z₁line t)) (Ioc (0 : ℝ) 1))
    (hbound :
      ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
        ‖ψT' (Contour.z₁line t)‖ ≤ (Cψ : ℝ) * rexp (-Real.pi / t) * t ^ k) :
    Integrable
      (fun t : ℝ => ‖ψT' (Contour.z₁line t)‖ * (1 / t) ^ (k + 2)) μIoc01 := by
  let g : ℝ → ℝ := fun t => ‖ψT' (Contour.z₁line t)‖ * (1 / t) ^ (k + 2)
  have hmeas_g : AEStronglyMeasurable g μIoc01 := by
    have hcont_g : ContinuousOn g (Ioc (0 : ℝ) 1) := by
      exact hcont.norm.mul
        ((continuousOn_const.div continuousOn_id fun t ht => ne_of_gt (mem_Ioc.1 ht).1).pow (k + 2))
    simpa [μIoc01] using hcont_g.aestronglyMeasurable
      (μ := (volume : Measure ℝ)) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc
  refine Integrable.mono' (integrable_const_mul_one_div_sq_mul_exp_neg_pi_div Cψ) hmeas_g <|
    (ae_restrict_iff' measurableSet_Ioc).2 <| .of_forall fun t ht =>
      norm_mul_one_div_pow_le_const_one_div_sq_mul_exp k ht.1 (norm_nonneg _) (hbound t ht)

end

end MathlibExt.Geometry.SpherePacking.MagicFunction

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.Fourier

noncomputable section

open Set Complex Real MeasureTheory MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  intervalIntegral Filter
open MathlibExt.RadialSchwartz
    MathlibExt.Geometry.SpherePacking.Integration
  MathlibExt.Geometry.SpherePacking.Contour
open scoped FourierTransform RealInnerProductSpace Topology Real Interval

/-- For real $r$, $J_1'(r) = \int_{(0, 1]} i\,\psi_T'(\ell_1(t))\,e^{\pi i r \ell_1(t)}\,dt$, where
$J_1'$ is `RealIntegrals.J₁'`, $\ell_1(t) = -1 + it$ for real $t$ (`z₁line`), and where $\psi_T'$ is
`ψT'`, Viazovska's $\psi_T$ on $\mathbb{H}$ extended by $0$ to $\mathbb{C}$. -/
public lemma J₁'_eq_integral_z₁line (r : ℝ) :
    MagicFunction.b.RealIntegrals.J₁' r =
      ∫ t in Ioc (0 : ℝ) 1,
        (Complex.I : ℂ) * ψT' (z₁line t) *
          cexp ((π : ℂ) * I * (r : ℂ) * (z₁line t)) := by
  rw [J₁'_eq_Ioc (r := r)]
  refine MeasureTheory.integral_congr_ae <|
    (ae_restrict_iff' measurableSet_Ioc).2 <| .of_forall fun t ht => by
      simpa [z₁line, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using
        congrArg (fun z : ℂ => (Complex.I : ℂ) * ψT' z * cexp ((π : ℂ) * I * (r : ℂ) * z))
          (z₁'_eq_of_mem (t := t) (mem_Icc_of_Ioc ht))

/-- For $w \in \mathbb{R}^8$, the function on $\mathbb{R}^8 \times \mathbb{R}$

$$K_w(x, t) = e^{-2\pi i \langle x, w\rangle}\,i\,\psi_T'(\ell_1(t))\,
  e^{\pi i \lVert x\rVert^2 \ell_1(t)},$$

where $\ell_1(t) = -1 + it$ (`z₁line`) and where $\psi_T'$ is `ψT'`, Viazovska's $\psi_T$ on
$\mathbb{H}$ extended by $0$ to $\mathbb{C}$. Its integral over $t \in (0, 1]$ is the Fourier
integrand of `J₁` (`phase_mul_J₁'_eq_integral_permJ1Kernel`). -/
@[expose] public def permJ1Kernel (w : EuclideanSpace ℝ (Fin 8)) :
    EuclideanSpace ℝ (Fin 8) × ℝ → ℂ :=
  fun p =>
    cexp ((-2 * (π * ⟪p.1, w⟫)) * I) *
      ((Complex.I : ℂ) * ψT' (z₁line p.2) *
        cexp ((π : ℂ) * I * ((‖p.1‖ ^ 2 : ℝ) : ℂ) * (z₁line p.2)))

/-- For $w, x \in \mathbb{R}^8$,
$e^{-2\pi i \langle x, w\rangle}\,J_1'(\lVert x\rVert^2) = \int_{(0, 1]} K_w(x, t)\,dt$, where
$J_1'$ is `RealIntegrals.J₁'` and $K_w$ is `permJ1Kernel w`. -/
public lemma phase_mul_J₁'_eq_integral_permJ1Kernel (w x : EuclideanSpace ℝ (Fin 8)) :
    cexp (↑(-2 * Real.pi * ⟪x, w⟫) * Complex.I) *
        MagicFunction.b.RealIntegrals.J₁' (‖x‖ ^ (2 : ℕ)) =
      ∫ t : ℝ, permJ1Kernel w (x, t) ∂μIoc01 := by
  rw [show MagicFunction.b.RealIntegrals.J₁' (‖x‖ ^ (2 : ℕ)) =
        ∫ t : ℝ,
          (Complex.I : ℂ) * ψT' (z₁line t) *
            cexp ((π : ℂ) * Complex.I * ((‖x‖ ^ (2 : ℕ) : ℝ) : ℂ) * (z₁line t)) ∂μIoc01 by
      simpa [μIoc01] using (J₁'_eq_integral_z₁line (r := (‖x‖ ^ (2 : ℕ))))]
  trans (∫ t : ℝ, cexp (↑(-2 * Real.pi * ⟪x, w⟫) * Complex.I) *
      ((Complex.I : ℂ) * ψT' (z₁line t) *
        cexp ((π : ℂ) * Complex.I * ((‖x‖ ^ (2 : ℕ) : ℝ) : ℂ) * (z₁line t))) ∂μIoc01)
  · exact (MeasureTheory.integral_const_mul _ _).symm
  exact MeasureTheory.integral_congr_ae <| Filter.Eventually.of_forall fun t => by
    simp [permJ1Kernel, mul_assoc, mul_left_comm, mul_comm]

lemma integral_norm_permJ1Kernel (w : EuclideanSpace ℝ (Fin 8))
    (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x : EuclideanSpace ℝ (Fin 8), ‖permJ1Kernel w (x, t)‖) =
      ‖ψT' (z₁line t)‖ * (1 / t) ^ (4 : ℕ) := by
  rw [show (∫ x : EuclideanSpace ℝ (Fin 8), ‖permJ1Kernel w (x, t)‖) =
        ∫ x : EuclideanSpace ℝ (Fin 8), ‖ψT' (z₁line t)‖ * rexp (-(π * (t * (‖x‖ ^ 2)))) from
      MeasureTheory.integral_congr_ae <| Filter.Eventually.of_forall fun x => by
        simpa [mul_assoc] using
          show ‖permJ1Kernel w (x, t)‖ = ‖ψT' (z₁line t)‖ * rexp (-(π * t * (‖x‖ ^ 2))) by
            rw [show ‖permJ1Kernel w (x, t)‖ =
                ‖cexp ((-2 * (π * ⟪x, w⟫)) * I)‖ *
                  (‖ψT' (z₁line t)‖ *
                    ‖cexp ((π : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * (z₁line t))‖) by
              simp [permJ1Kernel, mul_assoc],
              show ‖cexp ((-2 * (π * ⟪x, w⟫)) * I)‖ = (1 : ℝ) by
                simpa using Complex.norm_exp_ofReal_mul_I (-2 * (π * ⟪x, w⟫)),
              show ‖cexp ((π : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * (z₁line t))‖ =
                  rexp (-(π * t * (‖x‖ ^ 2))) by
                simpa [z₁line, mul_assoc, mul_left_comm, mul_comm] using
                  norm_cexp_pi_mul_I_mul_sq (z := z₁line t) (x := x)]
            simp [mul_assoc],
    MeasureTheory.integral_const_mul ‖ψT' (z₁line t)‖ fun a ↦ rexp (-(π * (t * ‖a‖ ^ 2)))]
  simp [show (∫ x : EuclideanSpace ℝ (Fin 8), rexp (-(π * (t * (‖x‖ ^ 2))))) = (1 / t) ^ (4 : ℕ) by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          MathlibExt.Gaussian.integral_gaussian_rexp_even (k := 4) (s := 1 / t)
            (one_div_pos.2 ht.1) :
        (∫ x : EuclideanSpace ℝ (Fin 8), rexp (-Real.pi * t * (‖x‖ ^ 2))) = (1 / t) ^ (4 : ℕ))]

lemma integrable_permJ1Kernel_slice (w : EuclideanSpace ℝ (Fin 8))
    (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 8) ↦ permJ1Kernel w (x, t))
      (volume : Measure (EuclideanSpace ℝ (Fin 8))) := by
  have hgauss' :
      Integrable
          (fun x : EuclideanSpace ℝ (Fin 8) ↦
            ((Complex.I : ℂ) * ψT' (z₁line t)) *
              cexp ((π : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * (z₁line t)))
        (volume : Measure (EuclideanSpace ℝ (Fin 8))) := by
    simpa [mul_assoc] using
      (MathlibExt.Gaussian.integrable_gaussian_cexp_pi_mul_I_mul (z := z₁line t)
          (by simpa [z₁line] using ht.1)).const_mul ((Complex.I : ℂ) * ψT' (z₁line t))
  simpa [permJ1Kernel, mul_assoc] using
    Integrable.bdd_mul (hg := hgauss')
      (f := fun x : EuclideanSpace ℝ (Fin 8) ↦ cexp (↑(-2 * (π * ⟪x, w⟫)) * I))
      (g := fun x : EuclideanSpace ℝ (Fin 8) ↦
        ((Complex.I : ℂ) * ψT' (z₁line t)) *
          cexp ((π : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * (z₁line t)))
      (c := (1 : ℝ)) (by fun_prop)
      (.of_forall fun x ↦ (Complex.norm_exp_ofReal_mul_I (-2 * (π * ⟪x, w⟫))).le)

/-- For $w \in \mathbb{R}^8$ and almost every $t \in (0, 1]$, the function $x \mapsto K_w(x, t)$ is
integrable on $\mathbb{R}^8$, where $K_w$ is `permJ1Kernel w`. -/
public lemma ae_integrable_permJ1Kernel_slice (w : EuclideanSpace ℝ (Fin 8)) :
    (∀ᵐ t : ℝ ∂μIoc01,
      Integrable (fun x : EuclideanSpace ℝ (Fin 8) ↦ permJ1Kernel w (x, t))
        (volume : Measure (EuclideanSpace ℝ (Fin 8)))) :=
  (ae_restrict_iff' measurableSet_Ioc).2 <| .of_forall fun t ht => by
    simpa using integrable_permJ1Kernel_slice (w := w) (t := t) ht

/-- For $w \in \mathbb{R}^8$, the function
$t \mapsto \int_{\mathbb{R}^8} \lVert K_w(x, t)\rVert\,dx$ is integrable for Lebesgue measure
restricted to $(0, 1]$ (`μIoc01`), where $K_w$ is `permJ1Kernel w`. -/
public lemma integrable_integral_norm_permJ1Kernel (w : EuclideanSpace ℝ (Fin 8)) :
    Integrable (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 8), ‖permJ1Kernel w (x, t)‖) μIoc01 := by
  rcases MagicFunction.b.PsiBounds.PsiExpBounds.exists_bound_norm_ψS_resToImagAxis_exp_Ici_one with
    ⟨Cψ, hCψ⟩
  let g : ℝ → ℝ := fun t => ‖ψT' (z₁line t)‖ * (1 / t) ^ (4 : ℕ)
  have hAE :
      (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 8), ‖permJ1Kernel w (x, t)‖) =ᵐ[μIoc01] g :=
    (ae_restrict_iff' measurableSet_Ioc).2 <| .of_forall fun t ht => by
      simpa [g] using (integral_norm_permJ1Kernel (w := w) (t := t) ht)
  refine (show Integrable g μIoc01 from ?_).congr hAE.symm
  simpa [g] using
    MagicFunction.integrable_norm_ψT'_z₁line_mul_one_div_pow_add_two
      (ψT' := ψT') (k := 2) (Cψ := Cψ) continuousOn_ψT'_z₁line fun t ht => by
        simpa [div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm] using
          MagicFunction.norm_modular_rewrite_Ioc_exp_bound (k := 2) (Cψ := Cψ) (ψS := ψS)
            (ψZ := ψT') (z := z₁line) (hCψ := hCψ)
            (hEq := fun s hs => ψT'_z₁line_eq (t := s) hs) (t := t) ht

end

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.Fourier

namespace MathlibExt.Geometry.SpherePacking.Contour

noncomputable section

open Set Filter MeasureTheory
open MathlibExt.Geometry.SpherePacking.MagicFunction
open scoped Topology Complex FourierTransform RealInnerProductSpace

/-- Let $V$ be a finite-dimensional real inner product space with its Borel $\sigma$-algebra, $\mu$
an s-finite measure on $\mathbb{R}$, $a, b \in \mathbb{C}$,
$\Psi : \mathbb{R} \to \mathbb{C} \to \mathbb{C}$, and $J$ a Schwartz function on $V$ with
$J(x) = J'(\lVert x\rVert^2)$ for all $x$, for a function $J' : \mathbb{R} \to \mathbb{C}$. Suppose
that for every $w \in V$ there are $K_w : V \times \mathbb{R} \to \mathbb{C}$ and
$g_w : \mathbb{R} \to \mathbb{C}$ such that
$e^{-2\pi i \langle x, w\rangle}\,J'(\lVert x\rVert^2) = \int K_w(x, t)\,d\mu(t)$ for every
$x \in V$, $K_w$ is integrable for the product of Lebesgue measure and $\mu$,
$\int_V K_w(x, t)\,dx = g_w(t)$ for $\mu$-almost every $t$, and
$\int g_w\,d\mu = \int_{[a,b]} \Psi(\lVert w\rVert^2, z)\,dz$. Then
$\mathcal{F} J(w) = \int_{[a,b]} \Psi(\lVert w\rVert^2, z)\,dz$ for $w \in V$. Here
$\mathcal{F} J(w) = \int_V e^{-2\pi i \langle x, w\rangle}\,J(x)\,dx$ and $\int_{[a,b]} F(z)\,dz$
denotes the curve integral of $F$ along the segment from $a$ to $b$. -/
public theorem fourier_J_eq_curveIntegral_of
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {μ : Measure ℝ} [MeasureTheory.SFinite μ]
    {J : SchwartzMap V ℂ} {J' : ℝ → ℂ}
    {permJKernel : V → V × ℝ → ℂ}
    {g : V → ℝ → ℂ}
    {Ψ_fourier : ℝ → ℂ → ℂ}
    (a b : ℂ)
    (J_apply : ∀ x : V, (J : V → ℂ) x = J' (‖x‖ ^ (2 : ℕ)))
    (phase_mul_J'_eq_integral_permJKernel :
      ∀ w x : V,
        Complex.exp (↑(-2 * Real.pi * ⟪x, w⟫) * Complex.I) * J' (‖x‖ ^ (2 : ℕ)) =
          ∫ t : ℝ, permJKernel w (x, t) ∂μ)
    (integrable_permJKernel :
      ∀ w : V, MeasureTheory.Integrable (permJKernel w)
        ((MeasureTheory.volume : MeasureTheory.Measure V).prod μ))
    (integral_permJKernel_x_ae :
      ∀ w : V,
        (fun t : ℝ => (∫ x : V, permJKernel w (x, t)
          ∂(MeasureTheory.volume : MeasureTheory.Measure V))) =ᵐ[μ] fun t => g w t)
    (integral_g_eq_curveIntegral :
      ∀ w : V,
        (∫ t : ℝ, g w t ∂μ) =
          (∫ᶜ z in Path.segment a b,
            MagicFunction.scalarOneForm (Ψ_fourier (‖w‖ ^ (2 : ℕ))) z))
  (w : V) :
    (𝓕 (J : V → ℂ)) w =
      (∫ᶜ z in Path.segment a b,
        MagicFunction.scalarOneForm (Ψ_fourier (‖w‖ ^ (2 : ℕ))) z) := by
  rw [Real.fourier_eq' (J : V → ℂ) w]
  simp only [neg_mul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul]
  have htoIter :
      (fun x : V =>
          Complex.exp (-(2 * (↑Real.pi : ℂ) * (↑⟪x, w⟫ : ℂ) * Complex.I)) * (J : V → ℂ) x) =
        fun x : V => ∫ t : ℝ, permJKernel w (x, t) ∂μ := by
    funext x
    simpa [J_apply (x := x), mul_assoc] using
      phase_mul_J'_eq_integral_permJKernel (w := w) (x := x)
  rw [htoIter, MeasureTheory.integral_integral_swap
    (μ := (MeasureTheory.volume : MeasureTheory.Measure V)) (ν := μ)
    (f := fun x t => permJKernel w (x, t))
    (integrable_permJKernel w),
    MeasureTheory.integral_congr_ae (integral_permJKernel_x_ae w)]
  exact integral_g_eq_curveIntegral w

end

end MathlibExt.Geometry.SpherePacking.Contour

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology
open MathlibExt.Geometry.SpherePacking.MagicFunction.b.SchwartzIntegrals
  MathlibExt.Geometry.SpherePacking.MagicFunction.FourierEigenfunctions SchwartzMap
open MathlibExt.Geometry.SpherePacking

section Integral_Permutations

open scoped Real
open Set Complex Real MeasureTheory MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  intervalIntegral

section PermJ12

open MeasureTheory Set Complex Real Filter
open scoped Interval ModularForm

/-- Holomorphicity of `ψT` when viewed as a complex function on the upper half-plane. -/
private lemma differentiableOn_ψT_ofComplex :
    DifferentiableOn ℂ (fun z : ℂ => ψT (UpperHalfPlane.ofComplex z))
      UpperHalfPlane.upperHalfPlaneSet := by
  have hH2 := (UpperHalfPlane.mdifferentiable_iff (f := H₂)).1 mdifferentiable_H₂
  have hH3 := (UpperHalfPlane.mdifferentiable_iff (f := H₃)).1 mdifferentiable_H₃
  have hH4 := (UpperHalfPlane.mdifferentiable_iff (f := H₄)).1 mdifferentiable_H₄
  have hterm1 := (hH3.add hH4).div (hH2.pow 2)
    fun z _ => pow_ne_zero 2 (H₂_ne_zero (UpperHalfPlane.ofComplex z))
  have hterm2 := (hH2.add hH3).div (hH4.pow 2)
    fun z _ => pow_ne_zero 2 (H₄_ne_zero (UpperHalfPlane.ofComplex z))
  have hExpr :
      DifferentiableOn ℂ
        (fun z : ℂ =>
          (128 : ℂ) *
            (((H₃ (UpperHalfPlane.ofComplex z) + H₄ (UpperHalfPlane.ofComplex z)) /
                    (H₂ (UpperHalfPlane.ofComplex z)) ^ (2 : ℕ)) +
              ((H₂ (UpperHalfPlane.ofComplex z) + H₃ (UpperHalfPlane.ofComplex z)) /
                    (H₄ (UpperHalfPlane.ofComplex z)) ^ (2 : ℕ))))
        UpperHalfPlane.upperHalfPlaneSet := by
    simpa [mul_assoc] using (DifferentiableOn.const_mul (hterm1.add hterm2) (128 : ℂ))
  exact hExpr.congr fun z _ =>
    congrArg (fun f : UpperHalfPlane → ℂ => f (UpperHalfPlane.ofComplex z)) ψT_eq

/-- For real $r$, the function $z \mapsto \Psi_1'(r, z)$ (`Ψ₁'`) is holomorphic on the upper
half-plane $\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. -/
public lemma differentiableOn_Ψ₁'_upper (r : ℝ) :
    DifferentiableOn ℂ (Ψ₁' r) UpperHalfPlane.upperHalfPlaneSet :=
  (differentiableOn_ψT_ofComplex.congr fun z hz => by
    have hz' : 0 < z.im := by simpa [UpperHalfPlane.upperHalfPlaneSet] using hz
    simp [ψT', hz', UpperHalfPlane.ofComplex_apply_of_im_pos hz']).mul
    ((differentiable_id.const_mul
      ((Real.pi : ℂ) * Complex.I * (r : ℂ))).cexp.differentiableOn)

open UpperHalfPlane Complex ModularGroup MatrixGroups ModularForm SlashAction Matrix
open scoped Real ModularForm MatrixGroups

/-- For real $r$, $\Psi_1'(r, z) \to 0$ as $z \to 1$ within the closure of the wedge $W$
(`wedgeSet`) of the points $z \in \mathbb{C}$ with $\operatorname{Im} z > 0$,
$\operatorname{Re} z - 1 < \operatorname{Im} z$ and $1 - \operatorname{Re} z < \operatorname{Im} z$,
where $\Psi_1'$ is `Ψ₁'`. -/
public lemma tendsto_Ψ₁'_one_within_closure_wedgeSet (r : ℝ) :
    Tendsto (Ψ₁' r) (𝓝[closure wedgeSet] (1 : ℂ)) (𝓝 0) := by
  let g : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ModularGroup.S * ModularGroup.T * ModularGroup.S
  let gAct : UpperHalfPlane → UpperHalfPlane := fun zH =>
    HSMul.hSMul (α := Matrix.SpecialLinearGroup (Fin 2) ℤ) (β := UpperHalfPlane)
      (γ := UpperHalfPlane) g zH
  have hg : g = ⟨!![-1, 0; 1, -1], by norm_num [Matrix.det_fin_two_of]⟩ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g, ModularGroup.S, ModularGroup.T]
  have hdenom : ∀ {z : ℂ} (hz : 0 < z.im),
      UpperHalfPlane.denom g (⟨z, hz⟩ : UpperHalfPlane) = (z : ℂ) - 1 := fun {z} hz => by
    rw [ModularGroup.denom_apply, hg]
    simp [sub_eq_add_neg]
  have hgAct_im :
      ∀ {z : ℂ} (hz : 0 < z.im),
        (gAct (⟨z, hz⟩ : UpperHalfPlane)).im = z.im / Complex.normSq (z - 1) := fun {z} hz => by
    simpa [hdenom hz, gAct] using
      (ModularGroup.im_smul_eq_div_normSq (g := g) (z := (⟨z, hz⟩ : UpperHalfPlane)))
  have hψT' :
      ∀ {z : ℂ} (hz : 0 < z.im),
        ψT' z = -ψS (gAct (⟨z, hz⟩ : UpperHalfPlane)) * (z - 1) ^ (2 : ℕ) := fun {z} hz => by
    let zH : UpperHalfPlane := ⟨z, hz⟩
    have h1 : ψS (gAct zH) * UpperHalfPlane.denom g zH ^ (2 : ℤ) = -ψT zH := by
      simpa [ModularForm.SL_slash_apply, gAct, g] using
        congrArg (fun F : UpperHalfPlane → ℂ => F zH) ψS_slash_STS
    calc ψT' z = ψT zH := by simp [ψT', hz, zH]
      _ = -ψS (gAct zH) * UpperHalfPlane.denom g zH ^ (2 : ℤ) := by
            simpa [neg_mul, mul_assoc] using (congrArg Neg.neg h1).symm
      _ = -ψS (gAct zH) * ((z : ℂ) - 1) ^ (2 : ℤ) := by rw [hdenom hz]
      _ = -ψS (gAct zH) * (z - 1) ^ (2 : ℕ) := by
            simp
  simpa using
    (MathlibExt.Geometry.SpherePacking.Contour.tendsto_Ψ₁'_one_within_closure_wedgeSet_of
      (Ψ₁' := Ψ₁') (k := 2) (by decide) (fun _ _ => rfl) (by simp [ψT'])
      MagicFunction.b.PsiBounds.tendsto_ψS_atImInfty hgAct_im hψT'
      mem_upperHalfPlane_of_mem_closure_wedgeSet_ne_one
      (fun {z} hz => by simpa using closure_wedgeSet_subset_abs_re_sub_one_le_im (a := z) hz)
      (r := r))

end Integral_Permutations.PermJ12
end

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology Real Interval
open MathlibExt.Geometry.SpherePacking.MagicFunction.b.SchwartzIntegrals
  MathlibExt.Geometry.SpherePacking.MagicFunction.FourierEigenfunctions SchwartzMap
open Set Complex Real MeasureTheory MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  intervalIntegral Filter
open MathlibExt.RadialSchwartz MathlibExt.Geometry.SpherePacking.Contour
  MathlibExt.Geometry.SpherePacking.Integration

def permJ2Kernel (w : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) × ℝ → ℂ :=
  fun p =>
    cexp (↑(-2 * (π * ⟪p.1, w⟫)) * I) *
      (ψT' (z₂line p.2) *
        cexp ((π : ℂ) * I * ((‖p.1‖ ^ 2 : ℝ) : ℂ) * (z₂line p.2)))

lemma phase_mul_J₂'_eq_integral_permJ2Kernel (w x : EuclideanSpace ℝ (Fin 8)) :
    cexp (↑(-2 * (Real.pi * ⟪x, w⟫)) * Complex.I) *
        MagicFunction.b.RealIntegrals.J₂' (‖x‖ ^ (2 : ℕ)) =
      ∫ t : ℝ, permJ2Kernel w (x, t) ∂μIoc01 := by
  rw [show MagicFunction.b.RealIntegrals.J₂' (‖x‖ ^ (2 : ℕ)) =
      ∫ t : ℝ, ψT' (z₂line t) *
        cexp ((π : ℂ) * Complex.I * ((‖x‖ ^ (2 : ℕ) : ℝ) : ℂ) * (z₂line t)) ∂μIoc01 by
    simpa [μIoc01] using (J₂'_eq_Ioc (r := ‖x‖ ^ (2 : ℕ))).trans
      (MeasureTheory.integral_congr_ae <| (ae_restrict_iff' measurableSet_Ioc).2 <|
        .of_forall fun t ht => by
          simp [Contour.z₂'_eq_z₂line (t := t) (mem_Icc_of_Ioc ht)])]
  simpa [permJ2Kernel] using
    (MeasureTheory.integral_const_mul (μ := μIoc01)
      (r := cexp (↑(-2 * (Real.pi * ⟪x, w⟫)) * Complex.I))
      (f := fun t => ψT' (z₂line t) *
        cexp ((π : ℂ) * Complex.I * ((‖x‖ ^ (2 : ℕ) : ℝ) : ℂ) * (z₂line t)))).symm

lemma integrable_permJ2Kernel_slice (w : EuclideanSpace ℝ (Fin 8)) (t : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 8) ↦ permJ2Kernel w (x, t))
      (volume : Measure (EuclideanSpace ℝ (Fin 8))) := by
  simpa [permJ2Kernel, mul_assoc] using Integrable.bdd_mul (c := (1 : ℝ))
    (hg := by simpa [mul_assoc] using
      (MathlibExt.Gaussian.integrable_gaussian_cexp_pi_mul_I_mul
        (z := z₂line t) (by simp [z₂line] : 0 < (z₂line t).im)).const_mul (ψT' (z₂line t)))
    (f := fun x : EuclideanSpace ℝ (Fin 8) ↦ cexp (↑(-2 * (π * ⟪x, w⟫)) * I)) (by fun_prop)
    (.of_forall fun x ↦ (Complex.norm_exp_ofReal_mul_I (-2 * (π * ⟪x, w⟫))).le)

lemma integral_permJ2Kernel_x (w : EuclideanSpace ℝ (Fin 8)) (t : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin 8), permJ2Kernel w (x, t)) =
      Ψ₁_fourier (‖w‖ ^ 2) (z₂line t) := by
  simpa [permJ2Kernel, Ψ₁_fourier, mul_assoc, mul_left_comm, mul_comm] using
    (MeasureTheory.integral_const_mul (ψT' (z₂line t)) _).trans (congrArg (ψT' (z₂line t) * ·)
      (integral_phase_gaussian_pi_mul_I_mul_even (k := 4)
        (w := w) (z := z₂line t) (by simp [z₂line])))

lemma integrable_permJ2Kernel (w : EuclideanSpace ℝ (Fin 8)) :
    Integrable (permJ2Kernel w)
      ((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod μIoc01) := by
  have hψ : Continuous fun p : EuclideanSpace ℝ (Fin 8) × ℝ => ψT' (z₂line p.2) :=
    continuous_ψT'_z₂line.comp continuous_snd
  have hzline : Continuous fun p : EuclideanSpace ℝ (Fin 8) × ℝ => z₂line p.2 :=
    continuous_z₂line.comp continuous_snd
  rcases exists_bound_norm_ψT'_z₂' with ⟨Mψ, hMψ'⟩
  set Cgauss : ℝ := ∫ x : EuclideanSpace ℝ (Fin 8), rexp (-(π * ‖x‖ ^ 2))
  have hCgauss : 0 ≤ Cgauss := MeasureTheory.integral_nonneg fun x => by positivity
  have hbound :
      ∀ᵐ t : ℝ ∂μIoc01,
        (∫ x : EuclideanSpace ℝ (Fin 8), ‖permJ2Kernel w (x, t)‖) ≤ (Mψ : ℝ) * Cgauss := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 <| .of_forall fun t ht => ?_
    rw [show (∫ x : EuclideanSpace ℝ (Fin 8), ‖permJ2Kernel w (x, t)‖) =
        ‖ψT' (z₂line t)‖ * Cgauss by
      simpa [funext fun x : EuclideanSpace ℝ (Fin 8) =>
        show ‖permJ2Kernel w (x, t)‖ = ‖ψT' (z₂line t)‖ * rexp (-(π * ‖x‖ ^ 2)) by
          have hgauss :
              ‖cexp ((π : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * (z₂line t))‖ = rexp (-(π * ‖x‖ ^ 2)) := by
            simpa [z₂line, show (-π * (‖x‖ ^ 2) : ℝ) = -(π * ‖x‖ ^ 2) by ring] using
              norm_cexp_pi_mul_I_mul_sq (z := z₂line t) (x := x)
          dsimp [permJ2Kernel]
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I (-2 * (π * ⟪x, w⟫))]
          simp_all, Cgauss, mul_assoc]
        using MeasureTheory.integral_const_mul (μ := (volume : Measure (EuclideanSpace ℝ (Fin 8))))
          (r := ‖ψT' (z₂line t)‖) (f := fun x => rexp (-(π * ‖x‖ ^ 2)))]
    refine mul_le_mul_of_nonneg_right ?_ hCgauss
    simpa [show z₂' t = z₂line t by
      simpa [z₂line, add_assoc, add_left_comm, add_comm] using
        z₂'_eq_of_mem (t := t) (mem_Icc_of_Ioc ht)] using hMψ' t ht
  have hcont : Continuous (permJ2Kernel w) := by unfold permJ2Kernel; fun_prop
  exact (MeasureTheory.integrable_prod_iff'
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 8)))) (ν := μIoc01)
    (hcont.aestronglyMeasurable
      (μ := ((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod μIoc01)))).2
    ⟨.of_forall fun t => integrable_permJ2Kernel_slice (w := w) (t := t),
      Integrable.mono' (integrable_const ((Mψ : ℝ) * Cgauss))
        (MeasureTheory.AEStronglyMeasurable.integral_prod_right'
          (μ := μIoc01) (ν := (volume : Measure (EuclideanSpace ℝ (Fin 8))))
          (f := fun p : ℝ × EuclideanSpace ℝ (Fin 8) => ‖permJ2Kernel w (p.2, p.1)‖) (by fun_prop))
        (hbound.mono fun t ht => by
          simpa [Real.norm_eq_abs, abs_of_nonneg
            (MeasureTheory.integral_nonneg fun x => norm_nonneg _ : (0 : ℝ) ≤ _)] using ht)⟩

/-- For $w \in \mathbb{R}^8$,
$\mathcal{F} J_2(w) = \int_{[-1+i, i]} \Psi_1^{F}(\lVert w\rVert^2, z)\,dz$, where $J_2$ is the
Schwartz function `J₂`, $x \mapsto J_2'(\lVert x\rVert^2)$, $\Psi_1^{F}$ is `Ψ₁_fourier`,
$\mathcal{F} J(w) = \int e^{-2\pi i \langle x, w\rangle}\,J(x)\,dx$, and $\int_{[a,b]} F(z)\,dz$
denotes the curve integral of $F$ along the segment from $a$ to $b$. -/
public lemma fourier_J₂_eq_curveIntegral (w : EuclideanSpace ℝ (Fin 8)) :
    (𝓕 (J₂ : EuclideanSpace ℝ (Fin 8) → ℂ)) w =
      (∫ᶜ z in Path.segment ((-1 : ℂ) + I) I,
        scalarOneForm (Ψ₁_fourier (‖w‖ ^ 2)) z) := by
  simpa using
    MathlibExt.Geometry.SpherePacking.Contour.fourier_J_eq_curveIntegral_of
      (a := (-1 : ℂ) + I) (b := I)
      (fun x => show (J₂ : EuclideanSpace ℝ (Fin 8) → ℂ) x =
        MagicFunction.b.RealIntegrals.J₂' (‖x‖ ^ 2) by simp [J₂])
      (fun w x => by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          phase_mul_J₂'_eq_integral_permJ2Kernel (w := w) (x := x))
      integrable_permJ2Kernel
      (fun w' => .of_forall fun t => integral_permJ2Kernel_x (w := w') (t := t))
      (fun w' => by
        simpa [MathlibExt.Geometry.SpherePacking.Contour.dir_z₂line, one_mul] using
          Integration.integral_dir_mul_muIoc01_eq_curveIntegral_segment
            (F := Ψ₁_fourier (‖w'‖ ^ 2)) (a := (-1 : ℂ) + Complex.I) (b := Complex.I)
            (zline := z₂line) MathlibExt.Geometry.SpherePacking.Contour.lineMap_z₂line)
      w

end

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology Real Interval
open Set Complex Real MeasureTheory MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  intervalIntegral Filter
open MathlibExt.Geometry.SpherePacking.MagicFunction.b.SchwartzIntegrals
    MathlibExt.RadialSchwartz
  MathlibExt.Geometry.SpherePacking.Integration MathlibExt.Geometry.SpherePacking.Contour

lemma integrable_permJ1Kernel (w : EuclideanSpace ℝ (Fin 8)) :
    Integrable (permJ1Kernel w)
      ((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod μIoc01) := by
  let sProd : Set (EuclideanSpace ℝ (Fin 8) × ℝ) :=
    (Set.univ : Set (EuclideanSpace ℝ (Fin 8))) ×ˢ (Ioc (0 : ℝ) 1)
  have hsProd : MeasurableSet sProd := by
    simpa [sProd] using (MeasurableSet.univ.prod measurableSet_Ioc)
  have hmeas :
      AEStronglyMeasurable (permJ1Kernel w)
        ((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod μIoc01) := by
    let μProd : Measure (EuclideanSpace ℝ (Fin 8) × ℝ) :=
      (volume : Measure (EuclideanSpace ℝ (Fin 8))).prod (volume : Measure ℝ)
    have hμ : ((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod μIoc01) =
        μProd.restrict sProd := by
      simpa [sProd, μProd] using
        (MathlibExt.Geometry.SpherePacking.Integration.prod_muIoc01_eq_restrict
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin 8)))))
    have hcont : ContinuousOn (permJ1Kernel w) sProd := by
      have hinner : Continuous fun p : EuclideanSpace ℝ (Fin 8) × ℝ => (⟪p.1, w⟫ : ℝ) :=
        continuous_fst.inner continuous_const
      have hphase : Continuous fun p : EuclideanSpace ℝ (Fin 8) × ℝ =>
          cexp ((-2 * (π * ⟪p.1, w⟫)) * I) := by fun_prop
      have hψ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 8) × ℝ => ψT' (z₁line p.2)) sProd :=
        continuousOn_ψT'_z₁line.comp continuousOn_snd fun _ hp => (Set.mem_prod.mp hp).2
      have hz₁ : Continuous fun p : EuclideanSpace ℝ (Fin 8) × ℝ => z₁line p.2 :=
        continuous_z₁line.comp continuous_snd
      have hgauss : Continuous fun p : EuclideanSpace ℝ (Fin 8) × ℝ =>
          cexp ((π : ℂ) * I * ((‖p.1‖ ^ 2 : ℝ) : ℂ) * (z₁line p.2)) := by fun_prop
      have hconst : ContinuousOn (fun _p : EuclideanSpace ℝ (Fin 8) × ℝ => (Complex.I : ℂ)) sProd :=
        continuousOn_const
      refine (hphase.continuousOn.mul ((hconst.mul hψ).mul hgauss.continuousOn)).congr fun p _ => ?_
      simp [permJ1Kernel, mul_assoc]
    simpa [hμ, μProd] using (hcont.aestronglyMeasurable (μ := μProd) (s := sProd) hsProd)
  exact (MeasureTheory.integrable_prod_iff' (μ := (volume : Measure (EuclideanSpace ℝ (Fin 8))))
      (ν := μIoc01) hmeas).2
    ⟨ae_integrable_permJ1Kernel_slice (w := w), integrable_integral_norm_permJ1Kernel (w := w)⟩

lemma integral_permJ1Kernel_x (w : EuclideanSpace ℝ (Fin 8))
    (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x : EuclideanSpace ℝ (Fin 8), permJ1Kernel w (x, t)) =
      (Complex.I : ℂ) * Ψ₁_fourier (‖w‖ ^ 2) (z₁line t) := by
  let c : ℂ := (Complex.I : ℂ) * ψT' (z₁line t)
  have hfactor :
      (fun x : EuclideanSpace ℝ (Fin 8) ↦ permJ1Kernel w (x, t)) =
        fun x : EuclideanSpace ℝ (Fin 8) ↦
          c * (cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
              cexp ((π : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * (z₁line t))) := by
    funext x; dsimp [permJ1Kernel, c]; simp [mul_assoc, mul_left_comm, mul_comm]
  calc
    (∫ x : EuclideanSpace ℝ (Fin 8), permJ1Kernel w (x, t)) =
        c * ((((I : ℂ) / (z₁line t)) ^ (4 : ℕ)) *
          cexp ((π : ℂ) * I * (‖w‖ ^ 2 : ℝ) * (-1 / (z₁line t)))) := by
          simpa [hfactor] using
            (MeasureTheory.integral_const_mul c _).trans (congrArg (c * ·)
              (integral_phase_gaussian_pi_mul_I_mul_even (k := 4)
                (w := w) (z := z₁line t) (by simpa [z₁line] using ht.1)))
    _ = (Complex.I : ℂ) * Ψ₁_fourier (‖w‖ ^ 2) (z₁line t) := by
          simp [c, Ψ₁_fourier, mul_assoc, mul_left_comm, mul_comm]

/-- For $w \in \mathbb{R}^8$,
$\mathcal{F} J_1(w) = \int_{[-1, -1+i]} \Psi_1^{F}(\lVert w\rVert^2, z)\,dz$, where $J_1$ is the
Schwartz function `J₁`, $x \mapsto J_1'(\lVert x\rVert^2)$, $\Psi_1^{F}$ is `Ψ₁_fourier`,
$\mathcal{F} J(w) = \int e^{-2\pi i \langle x, w\rangle}\,J(x)\,dx$, and $\int_{[a,b]} F(z)\,dz$
denotes the curve integral of $F$ along the segment from $a$ to $b$. -/
public lemma fourier_J₁_eq_curveIntegral (w : EuclideanSpace ℝ (Fin 8)) :
    𝓕 (J₁ : EuclideanSpace ℝ (Fin 8) → ℂ) w =
      (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + I),
        scalarOneForm (Ψ₁_fourier (‖w‖ ^ 2)) z) := by
  simpa using
    MathlibExt.Geometry.SpherePacking.Contour.fourier_J_eq_curveIntegral_of
      (a := (-1 : ℂ)) (b := (-1 : ℂ) + I)
      (fun x => by simp [J₁])
      phase_mul_J₁'_eq_integral_permJ1Kernel
      integrable_permJ1Kernel
      (fun w' => by
        simpa [MathlibExt.Geometry.SpherePacking.Integration.μIoc01, Filter.EventuallyEq] using
          (ae_restrict_iff' (μ := (volume : Measure ℝ)) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc).2 <|
            .of_forall fun t ht => by simpa using (integral_permJ1Kernel_x (w := w') (t := t) ht))
      (fun w' => by
        simpa [MathlibExt.Geometry.SpherePacking.Contour.dir_z₁line] using
          Integration.integral_dir_mul_muIoc01_eq_curveIntegral_segment
            (F := Ψ₁_fourier (‖w'‖ ^ 2)) (a := (-1 : ℂ)) (b := (-1 : ℂ) + Complex.I)
            (zline := z₁line) MathlibExt.Geometry.SpherePacking.Contour.lineMap_z₁line)
      w

end

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.Fourier

namespace MathlibExt.Geometry.SpherePacking.Contour

open scoped FourierTransform
open MeasureTheory MathlibExt.Geometry.SpherePacking.MagicFunction

/-- Let $V$ be a finite-dimensional real inner product space with its Borel $\sigma$-algebra,
$J_1, J_2, J_3, J_4$ Schwartz functions on $V$, and
$\Psi^{F}, \Psi : \mathbb{R} \to \mathbb{C} \to \mathbb{C}$. Suppose that for every real $r$

$$\int_{[-1, -1+i]} \Psi^{F}(r, z)\,dz + \int_{[-1+i, i]} \Psi^{F}(r, z)\,dz
  = -\Big(\int_{[1, 1+i]} \Psi(r, z)\,dz + \int_{[1+i, i]} \Psi(r, z)\,dz\Big),$$

and that for every $w \in V$, $\mathcal{F} J_1(w)$ and $\mathcal{F} J_2(w)$ are the first and second
integrals on the left at $r = \lVert w\rVert^2$, and $J_3(w) + J_4(w)$ is the sum of the two
integrals on the right at $r = \lVert w\rVert^2$. Then $\mathcal{F}(J_1 + J_2) = -(J_3 + J_4)$, for
the Fourier transform $\mathcal{F}$ on Schwartz functions on $V$. Here $\int_{[a,b]} F(z)\,dz$
denotes the curve integral of $F$ along the segment from $a$ to $b$. -/
public theorem perm_J₁_J₂_of
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {J₁ J₂ J₃ J₄ : SchwartzMap V ℂ} {Ψ₁_fourier Ψ₁' : ℝ → ℂ → ℂ}
    (perm_J12_contour : ∀ r : ℝ,
      (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I), scalarOneForm (Ψ₁_fourier r) z) +
          ∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I, scalarOneForm (Ψ₁_fourier r) z =
        -((∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I), scalarOneForm (Ψ₁' r) z) +
            ∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I, scalarOneForm (Ψ₁' r) z))
    (fourier_J₁_eq_curveIntegral : ∀ w : V, (𝓕 J₁) w =
      ∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I),
        scalarOneForm (Ψ₁_fourier (‖w‖ ^ (2 : ℕ))) z)
    (fourier_J₂_eq_curveIntegral : ∀ w : V, (𝓕 J₂) w =
      ∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I,
        scalarOneForm (Ψ₁_fourier (‖w‖ ^ (2 : ℕ))) z)
    (J₃_J₄_eq_curveIntegral : ∀ w : V,
      (∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I),
          scalarOneForm (Ψ₁' (‖w‖ ^ (2 : ℕ))) z) +
        (∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I,
          scalarOneForm (Ψ₁' (‖w‖ ^ (2 : ℕ))) z) = (J₃ : V → ℂ) w + (J₄ : V → ℂ) w) :
    FourierTransform.fourierCLE ℂ (SchwartzMap V ℂ) (J₁ + J₂) = -(J₃ + J₄) := by
  ext w
  simp [FourierTransform.fourierCLE_apply, FourierAdd.fourier_add, fourier_J₁_eq_curveIntegral,
    fourier_J₂_eq_curveIntegral, perm_J12_contour (r := ‖w‖ ^ (2 : ℕ)),
    J₃_J₄_eq_curveIntegral, add_comm]

end MathlibExt.Geometry.SpherePacking.Contour

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.b.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology

open MathlibExt.Geometry.SpherePacking.MagicFunction.b.SchwartzIntegrals
  MathlibExt.Geometry.SpherePacking.MagicFunction.FourierEigenfunctions SchwartzMap

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

section Integral_Permutations

open scoped Real

open Set Complex Real MeasureTheory MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  intervalIntegral

open MathlibExt.Geometry.SpherePacking MathlibExt.RadialSchwartz

/-- For $x \in \mathbb{R}^8$, the Schwartz function `J₃` takes the value $J_3'(\lVert x\rVert^2)$ at
$x$, where $J_3'$ is the contour integral `RealIntegrals.J₃'`. -/
public lemma J₃_apply (x : EuclideanSpace ℝ (Fin 8)) :
    (J₃ : EuclideanSpace ℝ (Fin 8) → ℂ) x = MagicFunction.b.RealIntegrals.J₃' (‖x‖ ^ 2) := by
  simp [J₃]
/-- For $x \in \mathbb{R}^8$, the Schwartz function `J₄` takes the value $J_4'(\lVert x\rVert^2)$ at
$x$, where $J_4'$ is the contour integral `RealIntegrals.J₄'`. -/
public lemma J₄_apply (x : EuclideanSpace ℝ (Fin 8)) :
    (J₄ : EuclideanSpace ℝ (Fin 8) → ℂ) x = MagicFunction.b.RealIntegrals.J₄' (‖x‖ ^ 2) := by
  simp [J₄]
/-- For $x \in \mathbb{R}^8$, the Schwartz function `J₅` takes the value $J_5'(\lVert x\rVert^2)$ at
$x$, where $J_5'$ is the contour integral `RealIntegrals.J₅'`. -/
public lemma J₅_apply (x : EuclideanSpace ℝ (Fin 8)) :
    (J₅ : EuclideanSpace ℝ (Fin 8) → ℂ) x = MagicFunction.b.RealIntegrals.J₅' (‖x‖ ^ 2) := by
  simp [J₅]
/-- For $x \in \mathbb{R}^8$, the Schwartz function `J₆` takes the value $J_6'(\lVert x\rVert^2)$ at
$x$, where $J_6'$ is the contour integral `RealIntegrals.J₆'`. -/
public lemma J₆_apply (x : EuclideanSpace ℝ (Fin 8)) :
    (J₆ : EuclideanSpace ℝ (Fin 8) → ℂ) x = MagicFunction.b.RealIntegrals.J₆' (‖x‖ ^ 2) := by
  simp [J₆]

namespace J5Change

open MathlibExt.Geometry.SpherePacking.Integration.InvChangeOfVariables

def f : ℝ → ℝ := fun t ↦ 1 / t
def f' : ℝ → ℝ := fun t ↦ -1 / t ^ 2

/-- For real $r$ and $s$, $g(r, s) = -i\,\psi_S'(is)\,s^{-4}\,e^{-\pi r/s}$, where $\psi_S'$ is
`ψS'`, Viazovska's $\psi_S$ on $\mathbb{H}$ extended by $0$ to $\mathbb{C}$. It is the integrand of
`J₅'` after the substitution $t \mapsto 1/t$. -/
@[expose] public def g : ℝ → ℝ → ℂ := fun r s ↦ -I
  * ψS' ((Complex.I : ℂ) * (s : ℂ))
  * (s ^ (-4 : ℤ))
  * cexp (-π * r / s)

lemma J₅'_eq_integral_Ioc_inv (r : ℝ) :
    MagicFunction.b.RealIntegrals.J₅' r =
      (-2 : ℂ) * ∫ (t : ℝ) in Ioc 0 1, |f' t| • (g r (f t)) := by
  rw [show MagicFunction.b.RealIntegrals.J₅' r =
      (-2 : ℂ) * ∫ (t : ℝ) in Ioc 0 1,
        (Complex.I : ℂ) * ψI' (z₅' t) * cexp (π * (Complex.I : ℂ) * r * (z₅' t)) by
    simp [MagicFunction.b.RealIntegrals.J₅', intervalIntegral_eq_integral_uIoc, zero_le_one,
      uIoc_of_le, mul_assoc]]
  congr 1
  apply setIntegral_congr_ae₀ nullMeasurableSet_Ioc
  refine ae_of_all _ fun t ht => ?_
  have hz5 : z₅' t = (Complex.I : ℂ) * (t : ℂ) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using z₅'_eq_of_mem (t := t) (mem_Icc_of_Ioc ht)
  have hψS_inv : ψS' ((Complex.I : ℂ) * (t : ℂ)⁻¹) = ψS.resToImagAxis (t⁻¹) := by
    simpa [one_div] using
      (show ψS' ((Complex.I : ℂ) * ((1 / t : ℝ) : ℂ)) = ψS.resToImagAxis (1 / t) by
        simp [ψS', Function.resToImagAxis, one_div, mul_comm])
  have hscalC : (1 / t ^ 2 : ℂ) * ((1 / t : ℝ) ^ (-4 : ℤ) : ℂ) = (t : ℂ) ^ (2 : ℕ) := by
    have : ((1 / t ^ 2) * ((1 / t : ℝ) ^ (-4 : ℤ)) : ℂ) = (t ^ 2 : ℂ) := by
      exact_mod_cast one_div_pow_two_mul_one_div_zpow
        (k := 4) (t := t) (hk := by decide) (ht := ne_of_gt ht.1)
    simpa [Complex.ofReal_mul] using this
  have hexp : cexp (π * (Complex.I : ℂ) * r * (z₅' t)) = cexp (-π * r * t) :=
    congrArg cexp (by rw [hz5]; ring_nf; simp [Complex.I_sq])
  rw [show (Complex.I : ℂ) * ψI' (z₅' t) * cexp (π * (Complex.I : ℂ) * r * (z₅' t)) =
        (-I : ℂ) * ψS.resToImagAxis (1 / t) * (t : ℂ) ^ (2 : ℕ) * cexp (-π * r * t) by
      rw [MagicFunction.b.Schwartz.J5Smooth.ψI'_z₅'_eq t ht, hexp,
        show ((Complex.I : ℂ) * (t : ℂ)) ^ (2 : ℕ) = (-1 : ℂ) * (t : ℂ) ^ (2 : ℕ) by
          rw [mul_pow]; simp [Complex.I_sq]]
      ring,
    show |f' t| • g r (f t) =
        (-I : ℂ) * ψS.resToImagAxis (1 / t) * (t : ℂ) ^ (2 : ℕ) * cexp (-π * r * t) by
      rw [show |f' t| = 1 / t ^ 2 by simp [f', neg_div, abs_neg]]
      calc (1 / t ^ 2) • g r (f t) = (1 / t ^ 2 : ℂ) * g r (f t) := by simp [real_smul]
        _ = (-I : ℂ) * ψS.resToImagAxis (1 / t) *
              ((1 / t ^ 2 : ℂ) * ((1 / t : ℝ) ^ (-4 : ℤ) : ℂ)) * cexp (-π * r * t) := by
            simp [g, f, hψS_inv, mul_assoc, mul_left_comm, mul_comm]
        _ = (-I : ℂ) * ψS.resToImagAxis (1 / t) * (t : ℂ) ^ (2 : ℕ) * cexp (-π * r * t) := by
            rw [hscalC]]

/-- Change-of-variables formula expressing `J₅'` as an integral over `Ici (1 : ℝ)`. -/
private theorem J₅'_eq_integral_Ici_one (r : ℝ) :
    MagicFunction.b.RealIntegrals.J₅' r = (-2 : ℂ) * ∫ s in Ici (1 : ℝ), (g r s) := by
  rw [J₅'_eq_integral_Ioc_inv (r := r)]
  simpa [f, f'] using
    congrArg (fun z : ℂ => (-2 : ℂ) * z)
      (integral_Ici_one_eq_integral_abs_deriv_smul (g := g r)).symm

end J5Change

section PermJ12

open MeasureTheory Set Complex Real
open Filter
open scoped Interval ModularForm

/-- For real $r$,

$$\int_{[-1, -1+i]} \Psi_1^{F}(r, z)\,dz + \int_{[-1+i, i]} \Psi_1^{F}(r, z)\,dz
  = -\Big(\int_{[1, 1+i]} \Psi_1'(r, z)\,dz + \int_{[1+i, i]} \Psi_1'(r, z)\,dz\Big),$$

where $\Psi_1^{F}$ is `Ψ₁_fourier`, $\Psi_1'$ is `Ψ₁'`, and $\int_{[a,b]} F(z)\,dz$ denotes the
curve integral of $F$ along the segment from $a$ to $b$. -/
public lemma perm_J12_contour (r : ℝ) :
    (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + I),
          scalarOneForm (Ψ₁_fourier r) z) +
        ∫ᶜ z in Path.segment ((-1 : ℂ) + I) I,
          scalarOneForm (Ψ₁_fourier r) z =
      -((∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I),
            scalarOneForm (Ψ₁' r) z) +
          ∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I,
            scalarOneForm (Ψ₁' r) z) := by
  simpa using
    (MathlibExt.Geometry.SpherePacking.perm_J12_contour_mobiusInv_wedgeSet
      (Ψ₁_fourier := Ψ₁_fourier)
      (Ψ₁' := Ψ₁')
      (Ψ₁_fourier_eq_neg_deriv_mul := Ψ₁_fourier_eq_neg_deriv_mul)
      (closed_ω_wedgeSet := fun r => Contour.closedOneFormOn_scalarOneForm_wedgeSet
        (differentiableOn_Ψ₁'_upper r) (by
          simpa [ContinuousWithinAt, (show Ψ₁' r 1 = 0 by simp [Ψ₁', ψT'])] using
            tendsto_Ψ₁'_one_within_closure_wedgeSet (r := r)))
      (r := r))

end PermJ12

theorem perm_J₁_J₂ :
    FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) ((J₁ : SchwartzMap ℝ⁸ ℂ) + J₂) =
      -((J₃ : SchwartzMap ℝ⁸ ℂ) + J₄) :=
  MathlibExt.Geometry.SpherePacking.Contour.perm_J₁_J₂_of
    (J₁ := (J₁ : SchwartzMap ℝ⁸ ℂ)) (J₂ := J₂)
    (J₃ := (J₃ : SchwartzMap ℝ⁸ ℂ)) (J₄ := J₄)
    (Ψ₁_fourier := Ψ₁_fourier) (Ψ₁' := Ψ₁')
    perm_J12_contour
    (fun w => by simpa [SchwartzMap.fourier_coe] using fourier_J₁_eq_curveIntegral (w := w))
    (fun w => by simpa [SchwartzMap.fourier_coe] using fourier_J₂_eq_curveIntegral (w := w))
    (fun w => by
      simpa [J₃_apply, J₄_apply, add_assoc, add_left_comm, add_comm] using
        (J₃'_add_J₄'_eq_curveIntegral_segments (r := ‖w‖ ^ (2 : ℕ))).symm)

/-- For real $r$, $J_6'(r) = -2 \int_{[1, \infty)} i\,\psi_S'(is)\,e^{-\pi r s}\,ds$, where $J_6'$
is `RealIntegrals.J₆'` and $\psi_S'$ is `ψS'`, Viazovska's $\psi_S$ on $\mathbb{H}$ extended by $0$
to $\mathbb{C}$. -/
public lemma J₆'_eq (r : ℝ) :
    MagicFunction.b.RealIntegrals.J₆' r =
      (-2 : ℂ) * ∫ s in Ici (1 : ℝ),
        (Complex.I : ℂ) * ψS' ((Complex.I : ℂ) * (s : ℂ)) * cexp (-π * r * s) := by
  simp only [MagicFunction.b.RealIntegrals.J₆', mul_assoc]
  congr 1
  refine MeasureTheory.integral_congr_ae ?_
  refine (ae_restrict_iff' (measurableSet_Ici : MeasurableSet (Ici (1 : ℝ)))).2 <|
    .of_forall fun s hs => ?_
  have hz6 : z₆' s = (Complex.I : ℂ) * (s : ℂ) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (z₆'_eq_of_mem (t := s) hs)
  dsimp
  rw [hz6, show cexp (↑π * ((Complex.I : ℂ) * ((r : ℂ) * ((Complex.I : ℂ) * (s : ℂ))))) =
      cexp (-↑π * ((r : ℂ) * (s : ℂ))) from
    congrArg cexp (by ring_nf; simp [Complex.I_sq])]

namespace PermJ5

open MathlibExt.Geometry.SpherePacking.Integration (μIciOne)

lemma continuousOn_J₅_g :
    ContinuousOn (fun p : ℝ⁸ × ℝ ↦ J5Change.g (‖p.1‖ ^ 2) p.2) (univ ×ˢ Ici (1 : ℝ)) := by
  have hpos : ∀ s ∈ Ici (1 : ℝ), 0 < s := fun _ hs => lt_of_lt_of_le (by norm_num) hs
  have hψ : ContinuousOn (fun s : ℝ ↦ ψS' ((Complex.I : ℂ) * (s : ℂ))) (Ici (1 : ℝ)) :=
    (Function.continuousOn_resToImagAxis_Ici_one_of (F := ψS)
      MagicFunction.b.PsiBounds.continuous_ψS).congr fun s hs => by
      simp [ψS', Function.resToImagAxis, hpos s hs, mul_comm]
  have hzpow : ContinuousOn (fun s : ℝ ↦ (s : ℂ) ^ (-4 : ℤ)) (Ici (1 : ℝ)) := fun s hs =>
    ((continuousAt_zpow₀ (s : ℂ) (-4 : ℤ) (Or.inl (by exact_mod_cast (hpos s hs).ne'))).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  refine (show ContinuousOn
      (fun p : ℝ⁸ × ℝ ↦ (-I : ℂ) * ψS' ((Complex.I : ℂ) * (p.2 : ℂ)) * ((p.2 : ℂ) ^ (-4 : ℤ)) *
        cexp ((-π : ℂ) * ((‖p.1‖ : ℂ) ^ 2) / (p.2 : ℂ))) (univ ×ˢ Ici (1 : ℝ)) from
    ((continuousOn_const.mul (hψ.comp continuousOn_snd
      fun _ hp => (Set.mem_prod.mp hp).2)).mul (hzpow.comp continuousOn_snd
      fun _ hp => (Set.mem_prod.mp hp).2)).mul
      (fun p hp ↦ by
        have hp2 : (p.2 : ℂ) ≠ 0 := mod_cast (zero_lt_one.trans_le (by simpa using hp)).ne'
        fun_prop (disch := exact hp2))).congr fun p _ => ?_
  simp [J5Change.g, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- For $w \in \mathbb{R}^8$, the function
$(x, s) \mapsto e^{-2\pi i \langle x, w\rangle}\,g(\lVert x\rVert^2, s)$ on
$\mathbb{R}^8 \times \mathbb{R}$, where $g$ is `J5Change.g`. -/
@[expose] public def kernel (w : ℝ⁸) : ℝ⁸ × ℝ → ℂ := fun p =>
  cexp (↑(-2 * (π * ⟪p.1, w⟫)) * I) * J5Change.g (‖p.1‖ ^ 2) p.2

lemma aestronglyMeasurable_kernel (w : ℝ⁸) :
    AEStronglyMeasurable (kernel w) ((volume : Measure ℝ⁸).prod μIciOne) := by
  have hker : ContinuousOn (kernel w) (univ ×ˢ Ici (1 : ℝ)) :=
    ((by fun_prop : Continuous fun p : ℝ⁸ × ℝ =>
      cexp (↑(-2 * (π * ⟪p.1, w⟫)) * I)).continuousOn.mul continuousOn_J₅_g).congr fun p _ => by
      simp [kernel]
  simpa [show ((volume : Measure ℝ⁸).prod μIciOne) =
      (((volume : Measure ℝ⁸).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ici (1 : ℝ))) by
        simpa [μIciOne, Measure.restrict_univ] using
          Measure.prod_restrict (μ := (volume : Measure ℝ⁸)) (ν := (volume : Measure ℝ))
            (s := (univ : Set ℝ⁸)) (t := Ici (1 : ℝ))] using
    hker.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ici)

lemma kernel_norm_eq (w x : ℝ⁸) (s : ℝ) :
    ‖kernel w (x, s)‖ =
      (‖ψS' ((Complex.I : ℂ) * (s : ℂ))‖ * ‖(s ^ (-4 : ℤ) : ℂ)‖) *
        rexp (-π * (‖x‖ ^ 2) / s) := by
  have hphase : ‖Complex.exp (↑(-2 * (Real.pi * ⟪x, w⟫)) * Complex.I)‖ = (1 : ℝ) := by
    simpa using Complex.norm_exp_ofReal_mul_I (-2 * (Real.pi * ⟪x, w⟫))
  rw [show ‖kernel w (x, s)‖ =
      ‖Complex.exp (↑(-2 * (Real.pi * ⟪x, w⟫)) * Complex.I) *
          ((-Complex.I : ℂ) *
                ψS' ((Complex.I : ℂ) * (s : ℂ)) *
                (s ^ (-(4 : ℤ)) : ℂ) *
                Complex.exp ((-Real.pi * (‖x‖ ^ 2) / s : ℝ) : ℂ))‖ by
    simp [kernel, J5Change.g]]
  simp only [norm_mul, hphase, Complex.norm_exp_ofReal, norm_neg, Complex.norm_I, one_mul]

/-- For each `s ∈ Ici 1`, the `x`-slice `kernel w (·, s)` is integrable on `ℝ⁸`. -/
private lemma integrable_kernel_slice (w : ℝ⁸) {s : ℝ} (hs : s ∈ Ici (1 : ℝ)) :
    Integrable (fun x : ℝ⁸ => kernel w (x, s)) (volume : Measure ℝ⁸) := by
  have hg : Continuous fun x : ℝ⁸ => J5Change.g (‖x‖ ^ 2) s := by
    simpa [continuousOn_univ, Function.comp_def] using continuousOn_J₅_g.comp
      (by fun_prop : Continuous fun x : ℝ⁸ => (x, s)).continuousOn
      (show MapsTo (fun x : ℝ⁸ => (x, s)) (Set.univ : Set ℝ⁸) (univ ×ˢ Ici (1 : ℝ)) from
        fun _ _ => ⟨Set.mem_univ _, hs⟩)
  exact Integrable.mono' (by
      simpa [mul_assoc] using
        (MathlibExt.Gaussian.integrable_gaussian_rexp_even (k := 4) s
          (lt_of_lt_of_le (by norm_num) hs)).const_mul
          (‖ψS' ((Complex.I : ℂ) * (s : ℂ))‖ * ‖(s ^ (-4 : ℤ) : ℂ)‖))
    ((by fun_prop : Continuous fun x : ℝ⁸ => cexp (↑(-2 * (π * ⟪x, w⟫)) * I)).mul
      hg).aestronglyMeasurable <| .of_forall fun x =>
    le_of_eq (kernel_norm_eq (w := w) (x := x) (s := s))

/-- For each `s ∈ Ici 1`, `∫ x, ‖kernel w (x,s)‖ ≤ ‖ψS.resToImagAxis s‖`. -/
private lemma integral_kernel_norm_le (w : ℝ⁸) {s : ℝ} (hs : s ∈ Ici (1 : ℝ)) :
    ∫ x : ℝ⁸, ‖kernel w (x, s)‖ ≤ ‖ψS.resToImagAxis s‖ := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hs_zpow_pos : 0 < s ^ (-4 : ℤ) := zpow_pos hs0 _
  have habs : ‖(s ^ (-4 : ℤ) : ℂ)‖ = s ^ (-4 : ℤ) := by
    rw [show (s : ℂ) ^ (-4 : ℤ) = ((s ^ (-4 : ℤ) : ℝ) : ℂ) from
      (Complex.ofReal_zpow s (-4 : ℤ)).symm]
    exact (RCLike.norm_ofReal _).trans (abs_of_pos hs_zpow_pos)
  have hscal : (‖(s ^ (-4 : ℤ) : ℂ)‖) * (s ^ 4) = (1 : ℝ) := by
    rw [habs, show (s ^ (-4 : ℤ)) = (s ^ 4)⁻¹ by simp]
    exact inv_mul_cancel₀ (pow_ne_zero 4 hs0.ne')
  refine le_of_eq ?_
  calc (∫ x : ℝ⁸, ‖kernel w (x, s)‖)
      = (‖ψS' ((Complex.I : ℂ) * (s : ℂ))‖ * ‖(s ^ (-4 : ℤ) : ℂ)‖) *
          (∫ x : ℝ⁸, rexp (-π * (‖x‖ ^ 2) / s)) := by
        rw [funext fun x => kernel_norm_eq (w := w) (x := x) (s := s)]
        exact MeasureTheory.integral_const_mul _ _
    _ = ‖ψS' ((Complex.I : ℂ) * (s : ℂ))‖ := by
        rw [MathlibExt.Gaussian.integral_gaussian_rexp_even (k := 4) s hs0, mul_assoc,
          hscal, mul_one]
    _ = ‖ψS.resToImagAxis s‖ :=
        congrArg norm (by simp [ψS', Function.resToImagAxis, hs0, mul_comm])

/-- For real $C$, the function $s \mapsto C\,e^{-\pi s}$ is integrable on $[1, \infty)$ (for
`μIciOne`, Lebesgue measure restricted to $[1, \infty)$). -/
public lemma integrable_const_exp_neg_pi_mul (C : ℝ) :
    Integrable (fun s : ℝ ↦ C * rexp (-π * s)) μIciOne := by
  simpa [μIciOne, IntegrableOn, mul_assoc, mul_left_comm, mul_comm] using
    ((show IntegrableOn (fun s : ℝ ↦ rexp (-(π : ℝ) * s)) (Ici (1 : ℝ)) volume by
      simpa [pow_zero, one_mul] using
        MathlibExt.RadialSchwartz.integrableOn_pow_mul_exp_neg_mul_Ici (n := 0) (b := (π : ℝ))
          Real.pi_pos).const_mul C)

/-- For $w \in \mathbb{R}^8$, `kernel w` is integrable on $\mathbb{R}^8 \times \mathbb{R}$ for the
product of Lebesgue measure and Lebesgue measure restricted to $[1, \infty)$. -/
public lemma integrable_kernel (w : ℝ⁸) :
    Integrable (kernel w) ((volume : Measure ℝ⁸).prod μIciOne) := by
  refine (MeasureTheory.integrable_prod_iff' (μ := (volume : Measure ℝ⁸)) (ν := μIciOne)
    (aestronglyMeasurable_kernel (w := w))).2
    ⟨(ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun _ hs =>
      integrable_kernel_slice (w := w) hs, ?_⟩
  obtain ⟨C, hC⟩ :=
    MagicFunction.b.PsiBounds.PsiExpBounds.exists_bound_norm_ψS_resToImagAxis_exp_Ici_one
  have hmeas' : AEStronglyMeasurable (fun s : ℝ ↦ ∫ x : ℝ⁸, ‖kernel w (x, s)‖) μIciOne := by
    simpa using (aestronglyMeasurable_kernel (w := w)).norm.prod_swap.integral_prod_right'
      (μ := μIciOne) (ν := (volume : Measure ℝ⁸))
  refine Integrable.mono' (integrable_const_exp_neg_pi_mul C) hmeas' <|
    (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s hs => ?_
  simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ∫ x : ℝ⁸, ‖kernel w (x, s)‖ from
    MeasureTheory.integral_nonneg fun _ => norm_nonneg _)] using
    (integral_kernel_norm_le (w := w) hs).trans (hC s hs)

end PermJ5

/-- Inner integral over `ℝ⁸` of `PermJ5.kernel w (·, s)` evaluates to a closed form. -/
private lemma integral_permJ5Kernel_x_eq (w : EuclideanSpace ℝ (Fin 8)) (s : ℝ) (hs0 : 0 < s) :
    (∫ x : EuclideanSpace ℝ (Fin 8), PermJ5.kernel w (x, s)) =
      (-I) * ψS' ((Complex.I : ℂ) * (s : ℂ)) * cexp (-π * (‖w‖ ^ 2) * s) := by
  have hcancel : (s : ℂ) ^ (-4 : ℤ) * (s : ℂ) ^ (4 : ℕ) = 1 := by
    simpa using zpow_neg_mul_zpow_self (a := (s : ℂ)) (n := (4 : ℤ)) (mod_cast (ne_of_gt hs0))
  have hfactor :
      (fun x : EuclideanSpace ℝ (Fin 8) ↦ PermJ5.kernel w (x, s)) =
        fun x : EuclideanSpace ℝ (Fin 8) ↦
          ((-I) * ψS' ((Complex.I : ℂ) * (s : ℂ)) * (s ^ (-4 : ℤ) : ℂ)) *
            (cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * cexp (-π * (‖x‖ ^ 2) / s)) := by
    funext x; dsimp [PermJ5.kernel, J5Change.g]; simp; ac_rfl
  rw [congrArg (fun F : EuclideanSpace ℝ (Fin 8) → ℂ => ∫ x, F x) hfactor,
    MeasureTheory.integral_const_mul,
    MathlibExt.Gaussian.integral_phase_gaussian_even (k := 4) (w := w) (s := s) hs0]
  linear_combination
    ((-I) * ψS' ((Complex.I : ℂ) * (s : ℂ)) * cexp (-π * (‖w‖ ^ 2) * s)) * hcancel

/-- Fubini swap + inner-integral evaluation for the `J₅`/`J₆` permutation argument. -/
private lemma fourier_J₅_inner_eq (w : EuclideanSpace ℝ (Fin 8)) :
    (∫ x : EuclideanSpace ℝ (Fin 8),
          cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
            ((-2 : ℂ) * ∫ s in Ici (1 : ℝ), J5Change.g (‖x‖ ^ 2) s))
      =
      (-2 : ℂ) *
        ∫ s in Ici (1 : ℝ),
          (-I) * ψS' ((Complex.I : ℂ) * (s : ℂ)) * cexp (-π * (‖w‖ ^ 2) * s) := by
  let μs : Measure ℝ := (volume : Measure ℝ).restrict (Ici (1 : ℝ))
  let f : (EuclideanSpace ℝ (Fin 8)) → ℝ → ℂ := fun x s ↦ PermJ5.kernel w (x, s)
  have hint : Integrable (Function.uncurry f)
      ((volume : Measure (EuclideanSpace ℝ (Fin 8))).prod μs) := by
    exact PermJ5.integrable_kernel (w := w)
  have hrew : (fun x : EuclideanSpace ℝ (Fin 8) ↦
        cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
          ((-2 : ℂ) * ∫ s in Ici (1 : ℝ), J5Change.g (‖x‖ ^ 2) s)) =
      fun x : EuclideanSpace ℝ (Fin 8) ↦
        (-2 : ℂ) * ∫ s in Ici (1 : ℝ), f x s := by
    funext x
    rw [show (∫ s in Ici (1 : ℝ), f x s) =
        ∫ s in Ici (1 : ℝ), cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * J5Change.g (‖x‖ ^ 2) s
      from integral_congr_ae <| .of_forall fun _ ↦ by simp [f, PermJ5.kernel],
      MeasureTheory.integral_const_mul]
    ring
  rw [congrArg (fun F : EuclideanSpace ℝ (Fin 8) → ℂ => ∫ x, F x) hrew,
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_integral_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin 8))))
      (ν := μs) (f := f) hint]
  refine congrArg ((-2 : ℂ) * ·) (integral_congr_ae <|
    (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun s hs => ?_)
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  simpa [f] using integral_permJ5Kernel_x_eq w s hs0

/-- The Fourier transform on Schwartz functions on $\mathbb{R}^8$ sends $J_5$ to $-J_6$, where $J_5$
and $J_6$ are the Schwartz functions `J₅` and `J₆`, $x \mapsto J_5'(\lVert x\rVert^2)$ and
$x \mapsto J_6'(\lVert x\rVert^2)$. -/
public theorem perm_J₅ : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) J₅ = -J₆ := by
  ext w
  simp only [FourierTransform.fourierCLE_apply, neg_apply]
  change 𝓕 (J₅ : EuclideanSpace ℝ (Fin 8) → ℂ) w = -((J₆ : EuclideanSpace ℝ (Fin 8) → ℂ) w)
  rw [J₆_apply (x := w), fourier_eq' (J₅ : EuclideanSpace ℝ (Fin 8) → ℂ) w]
  simp only [smul_eq_mul, J₅_apply]
  have hJ5' (x : EuclideanSpace ℝ (Fin 8)) :
      MagicFunction.b.RealIntegrals.J₅' (‖x‖ ^ 2) =
        (-2 : ℂ) * ∫ s in Ici (1 : ℝ), J5Change.g (‖x‖ ^ 2) s := by
    simpa using (J5Change.J₅'_eq_integral_Ici_one (r := (‖x‖ ^ 2)))
  simp only [hJ5', mul_assoc]
  rw [fourier_J₅_inner_eq w, J₆'_eq (r := ‖w‖ ^ 2),
    show (∫ s in Ici (1 : ℝ),
              (-I : ℂ) * ψS' ((Complex.I : ℂ) * (s : ℂ)) * cexp (-π * (‖w‖ ^ 2) * s)) =
            -(∫ s in Ici (1 : ℝ),
              (Complex.I : ℂ) * ψS' ((Complex.I : ℂ) * (s : ℂ)) * cexp (-π * (‖w‖ ^ 2) * s)) by
      rw [← MeasureTheory.integral_neg]
      exact integral_congr_ae <| .of_forall fun _ ↦ by ring]
  simp [mul_assoc]

/-- The Fourier transform on Schwartz functions on $\mathbb{R}^8$ sends $J_6$ to $-J_5$, where $J_5$
and $J_6$ are the Schwartz functions `J₅` and `J₆`, $x \mapsto J_5'(\lVert x\rVert^2)$ and
$x \mapsto J_6'(\lVert x\rVert^2)$. -/
public theorem perm_J₆ : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) J₆ = -J₅ := by
  have h := congrArg (FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ)) perm_J₅
  rw [SchwartzMap.fourierCLE_fourierCLE_of_even J₅ (fun x => by
    simp [J₅, schwartzMap_multidimensional_of_schwartzMap_real, compCLM_apply]), map_neg] at h
  rw [h, neg_neg]

theorem perm_J₃_J₄ :
    FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) ((J₃ : SchwartzMap ℝ⁸ ℂ) + J₄) =
      -((J₁ : SchwartzMap ℝ⁸ ℂ) + J₂) := by
  have h := congrArg (FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ)) perm_J₁_J₂
  rw [SchwartzMap.fourierCLE_fourierCLE_of_even _ (fun x => by
    simp [J₁, J₂, schwartzMap_multidimensional_of_schwartzMap_real, compCLM_apply]), map_neg] at h
  rw [h, neg_neg]

end Integral_Permutations

section Eigenfunction

/-- The Schwartz function $b$ on $\mathbb{R}^8$ (`b`) is an eigenfunction of the Fourier transform
with eigenvalue $-1$: $\mathcal{F} b = -b$ [Via, Proposition 5]. -/
public theorem eig_b : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) b = -b := by
  rw [show b = J₁ + J₂ + J₃ + J₄ + J₅ + J₆ from rfl,
    show J₁ + J₂ + J₃ + J₄ + J₅ + J₆ = (J₁ + J₂) + (J₃ + J₄) + J₅ + J₆ by ac_rfl,
    map_add, map_add, map_add, perm_J₁_J₂, perm_J₅, perm_J₃_J₄, perm_J₆]
  abel

end Eigenfunction

end

end MathlibExt.Geometry.SpherePacking.MagicFunction.b.Fourier
