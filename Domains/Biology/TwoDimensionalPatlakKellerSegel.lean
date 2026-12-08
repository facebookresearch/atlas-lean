/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.NhdsWithin
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace


/-!
# Scale invariance of the two-dimensional parabolic–elliptic Patlak–Keller–Segel system

This module defines the whole-plane parabolic–elliptic Patlak–Keller–Segel system in two
dimensions and proves its invariance under the mass-preserving parabolic dilation
`u_λ(x, t) = λ² u(λx, λ²t)`.

`Plane` is the Euclidean plane; `mass` is the total mass; `pderiv`, `secondPartial`,
`laplacian`, `grad`, `divergence` and `chemotaxisDiv` are the coordinate differential
operators; `newtonPotential` is the logarithmic Newtonian potential; `timeDeriv` is the
time derivative; `rescaledCell` and `rescaledInitial` are the parabolic dilations; and
`IsPKSSolution` bundles the classical-solution predicate. The main result,
`parabolic_scaling_invariance`, shows the dilation preserves the total mass and maps
solutions to solutions on the rescaled time interval, via the linear change of variables
for dilations, the constant-shift identity for the rescaled Newtonian potential, and the
chain-rule scaling of each differential operator.

Sources: E. F. Keller and L. A. Segel, "Initiation of slime mold aggregation viewed as
an instability", Journal of Theoretical Biology 26(3) (1970), 399–415,
https://doi.org/10.1016/0022-5193(70)90092-5; J. Dolbeault and B. Perthame, "Optimal
critical mass in the two dimensional Keller–Segel model in ℝ²", Comptes Rendus
Mathématique 339(9) (2004), 611–616, Eqs. (1)–(2),
https://doi.org/10.1016/j.crma.2004.08.011.
-/

@[expose] public section

namespace WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted

open MeasureTheory
open scoped BigOperators ENNReal

/-- The plane `ℝ²`, as a Euclidean space, so that `‖·‖` is the Euclidean norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Total mass `M = ∫ u₀`. -/
noncomputable def mass (u₀ : Plane → ℝ) : ℝ :=
  ∫ x, u₀ x ∂volume

/-- First partial derivative along coordinate `i`, via `deriv`. -/
noncomputable def pderiv (f : Plane → ℝ) (x : Plane) (i : Fin 2) : ℝ :=
  deriv (fun s : ℝ => f (x + s • EuclideanSpace.single i (1 : ℝ))) 0

/-- Second partial derivative `∂²f / ∂xᵢ²` at `x`, via iterated `deriv`. -/
noncomputable def secondPartial (f : Plane → ℝ) (x : Plane) (i : Fin 2) : ℝ :=
  deriv (fun t : ℝ => pderiv f (x + t • EuclideanSpace.single i (1 : ℝ)) i) 0

/-- Coordinate Laplacian on the plane: `Δf(x) = ∑ᵢ ∂²f/∂xᵢ²(x)`, the sum over the two coordinates of
`secondPartial f x i`. -/
noncomputable def laplacian (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i : Fin 2, secondPartial f x i

/-- Coordinate gradient on the plane: `∇f(x) = (∂f/∂x₁(x), ∂f/∂x₂(x))`, the vector of the partial
derivatives `pderiv f x i`. -/
noncomputable def grad (f : Plane → ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 (fun i => pderiv f x i)

/-- Coordinate divergence of a planar vector field: `∇ · F(x) = ∑ᵢ ∂Fᵢ/∂xᵢ(x)`, the sum over the two
coordinates of `pderiv (fun y => F y i) x i`. -/
noncomputable def divergence (F : Plane → Plane) (x : Plane) : ℝ :=
  ∑ i : Fin 2, pderiv (fun y => F y i) x i

/-- Chemotactic divergence `∇ · (u ∇ v)` at `x`. -/
noncomputable def chemotaxisDiv (u v : Plane → ℝ) (x : Plane) : ℝ :=
  divergence (fun y => WithLp.toLp 2 (fun i => u y * grad v y i)) x

/-- Two-dimensional Newtonian logarithmic potential of a density `w`:
`(N ∗ w)(x) = -(2π)⁻¹ ∫ ln‖x - y‖ w(y) dy`. -/
noncomputable def newtonPotential (w : Plane → ℝ) (x : Plane) : ℝ :=
  -(1 / (2 * Real.pi)) * ∫ y, Real.log ‖x - y‖ * w y ∂volume

/-- Time derivative `∂ₜu` at `(x, t)`. -/
noncomputable def timeDeriv (u : Plane → ℝ → ℝ) (x : Plane) (t : ℝ) : ℝ :=
  deriv (fun s : ℝ => u x s) t

/-- Mass-preserving parabolic dilation of the cell density:
`u_λ(x, t) = λ² u(λx, λ²t)`. -/
noncomputable def rescaledCell (u : Plane → ℝ → ℝ) (lam : ℝ) : Plane → ℝ → ℝ :=
  fun x t => lam ^ 2 * u (lam • x) (lam ^ 2 * t)

/-- Parabolic dilation of the initial density: `u₀,λ(x) = λ² u₀(λx)`. -/
noncomputable def rescaledInitial (u₀ : Plane → ℝ) (lam : ℝ) : Plane → ℝ :=
  fun x => lam ^ 2 * u₀ (lam • x)

/-- Classical solution of the whole-plane parabolic–elliptic Patlak–Keller–Segel
system on `ℝ² × (0, T)` with sensitivity `χ` and initial data `u₀`: nonnegative
cell density with the given initial value at `t = 0`, attained in `L¹` as
`t → 0⁺`; integrable time slices; `C²` spatial regularity of the time slices and
differentiability in time, so every `deriv` below is a genuine derivative;
integrable logarithmic kernel so the Newtonian convolution is meaningful; exact
Newtonian representation of `v`; the Poisson equation `-Δv = u`; and the
parabolic equation `∂ₜu = Δu - χ ∇ · (u ∇v)`. -/
def IsPKSSolution (χ : ℝ) (u₀ : Plane → ℝ) (T : ℝ)
    (u v : Plane → ℝ → ℝ) : Prop :=
  (∀ x t, t ∈ Set.Ioo 0 T → 0 ≤ u x t) ∧
  (∀ x, u x 0 = u₀ x) ∧
  (Filter.Tendsto (fun t => eLpNorm (fun x => u x t - u₀ x) 1 volume)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
  (∀ t, t ∈ Set.Ioo 0 T → Integrable (fun y => u y t) volume) ∧
  (∀ x t, t ∈ Set.Ioo 0 T → ContDiffAt ℝ 2 (fun y => u y t) x) ∧
  (∀ x t, t ∈ Set.Ioo 0 T → ContDiffAt ℝ 2 (fun y => v y t) x) ∧
  (∀ x t, t ∈ Set.Ioo 0 T → DifferentiableAt ℝ (fun s => u x s) t) ∧
  (∀ x t, t ∈ Set.Ioo 0 T →
    Integrable (fun y => Real.log ‖x - y‖ * u y t) volume) ∧
  (∀ x t, t ∈ Set.Ioo 0 T → v x t = newtonPotential (fun y => u y t) x) ∧
  (∀ x t, t ∈ Set.Ioo 0 T → -laplacian (fun y => v y t) x = u x t) ∧
  (∀ x t, t ∈ Set.Ioo 0 T →
    timeDeriv u x t = laplacian (fun y => u y t) x -
      χ * chemotaxisDiv (fun y => u y t) (fun y => v y t) x)

private theorem finrank_plane : Module.finrank ℝ Plane = 2 :=
  finrank_euclideanSpace_fin

private theorem map_volume_dilation (lam : ℝ) (hlam : 0 < lam) :
    Measure.map (lam • ·) (volume : Measure Plane)
      = ENNReal.ofReal ((lam ^ 2)⁻¹) • (volume : Measure Plane) := by
  have h := MeasureTheory.Measure.map_addHaar_smul (volume : Measure Plane) (ne_of_gt hlam)
  rw [finrank_plane, abs_of_pos (inv_pos.mpr (pow_pos hlam 2))] at h
  exact h

private theorem eLpNorm_comp_dilation (H : Plane → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hH : AEStronglyMeasurable H volume) :
    eLpNorm (fun x => lam ^ 2 * H (lam • x)) 1 volume = eLpNorm H 1 volume := by
  have hmap := map_volume_dilation lam hlam
  have hmeas : AEMeasurable (lam • ·) (volume : Measure Plane) :=
    (measurable_const_smul lam).aemeasurable
  have hpos2 : 0 < lam ^ 2 := pow_pos hlam 2
  have hfun : (fun x => lam ^ 2 * H (lam • x)) = (lam ^ 2) • (H ∘ (lam • ·)) := by
    funext x
    rfl
  rw [hfun, eLpNorm_const_smul]
  have hae : AEStronglyMeasurable H (Measure.map (lam • ·) volume) := by
    rw [hmap]
    exact hH.smul_measure _
  rw [← eLpNorm_map_measure hae hmeas, hmap]
  have hsmul := eLpNorm_smul_measure_of_ne_top (p := (1 : ℝ≥0∞)) (f := H)
    (c := ENNReal.ofReal ((lam ^ 2)⁻¹)) (μ := volume) (by simp) hH
  rw [hsmul, Real.eNorm_of_nonneg (le_of_lt hpos2)]
  have hexp : ((1 : ℝ≥0∞) / 1).toReal = (1 : ℝ) := by simp
  rw [hexp, ENNReal.rpow_one, smul_eq_mul, ENNReal.ofReal_inv_of_pos hpos2]
  have hc0 : ENNReal.ofReal (lam ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos2).ne'
  have hcTop : ENNReal.ofReal (lam ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hcTop, one_mul]

private theorem smul_add_smul (lam : ℝ) (x e : Plane) (s : ℝ) :
    lam • (x + s • e) = lam • x + (lam * s) • e := by
  rw [smul_add, ← smul_smul]

private theorem differentiableAt_const_mul_self (c : ℝ) (t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => c * s) t :=
  (differentiableAt_const c).mul differentiableAt_id

private theorem differentiableAt_line (c e : Plane) (r : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => c + s • e) r :=
  (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).differentiableAt one_ne_zero

private theorem pderiv_differentiableAt (f : Plane → ℝ) (hf : ∀ z, ContDiffAt ℝ 2 f z)
    (i : Fin 2) (x : Plane) : DifferentiableAt ℝ (fun y => pderiv f y i) x := by
  have h2 := (hf x).fderiv_right (m := 1) (by decide)
  have hcomp := ContDiffAt.comp x
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt h2
  have hdiff : DifferentiableAt ℝ
      (⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ (fderiv ℝ f)) x :=
    hcomp.differentiableAt one_ne_zero
  have hfun : (fun y => pderiv f y i)
      = ⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ (fderiv ℝ f) := by
    funext y
    rw [Function.comp_apply, ContinuousLinearMap.apply_apply]
    exact ((hf y).differentiableAt (by decide)).lineDeriv_eq_fderiv
  rw [hfun]
  exact hdiff

private theorem pderiv_scaled (f : Plane → ℝ) (c lam : ℝ) (x : Plane) (i : Fin 2)
    (hf : DifferentiableAt ℝ f (lam • x)) :
    pderiv (fun y => c * f (lam • y)) x i = c * lam * pderiv f (lam • x) i := by
  have hpt : lam • x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = lam • x := by simp
  rw [← hpt] at hf
  have hline : DifferentiableAt ℝ (fun r : ℝ => lam • x + r • EuclideanSpace.single i 1) 0 :=
    differentiableAt_line _ _ _
  have hmul : DifferentiableAt ℝ (fun s : ℝ => lam * s) 0 :=
    differentiableAt_const_mul_self _ _
  have hg0 : DifferentiableAt ℝ (fun r : ℝ => f (lam • x + r • EuclideanSpace.single i 1)) 0 :=
    hf.comp 0 hline
  have hg0' : DifferentiableAt ℝ (fun r : ℝ => f (lam • x + r • EuclideanSpace.single i 1))
      (lam * 0) := by
    simpa using hg0
  have hd : DifferentiableAt ℝ
      (fun s : ℝ => f (lam • x + (lam * s) • EuclideanSpace.single i 1)) 0 :=
    hg0'.comp 0 hmul
  have hfun : (fun s : ℝ => c * f (lam • (x + s • EuclideanSpace.single i 1)))
      = fun s : ℝ => c * f (lam • x + (lam * s) • EuclideanSpace.single i 1) := by
    funext s
    congr 1
    congr 1
    rw [smul_add_smul]
  have hcomp : deriv (fun s : ℝ => f (lam • x + (lam * s) • EuclideanSpace.single i 1)) 0
      = deriv (fun r : ℝ => f (lam • x + r • EuclideanSpace.single i 1)) 0 * lam := by
    have h := deriv_comp_of_eq (x := (0 : ℝ)) (y := (0 : ℝ)) hg0 hmul (mul_zero lam)
    rw [deriv_const_mul_id] at h
    simp only [mul_zero] at h
    exact h
  have hLHS : pderiv (fun y => c * f (lam • y)) x i
      = deriv (fun s : ℝ => c * f (lam • (x + s • EuclideanSpace.single i 1))) 0 := rfl
  rw [hLHS, hfun, deriv_const_mul c hd, hcomp]
  have hRHS : deriv (fun r : ℝ => f (lam • x + r • EuclideanSpace.single i 1)) 0
      = pderiv f (lam • x) i := rfl
  rw [hRHS]
  ring

private theorem secondPartial_scaled (f : Plane → ℝ) (c lam : ℝ) (x : Plane) (i : Fin 2)
    (hf : ∀ z, ContDiffAt ℝ 2 f z) :
    secondPartial (fun y => c * f (lam • y)) x i
      = c * lam ^ 2 * secondPartial f (lam • x) i := by
  have hdiff : ∀ z, DifferentiableAt ℝ f z := fun z => (hf z).differentiableAt (by decide)
  have hP : ∀ z, DifferentiableAt ℝ (fun y => pderiv f y i) z :=
    fun z => pderiv_differentiableAt f hf i z
  have hstep : (fun t : ℝ =>
        pderiv (fun y => c * f (lam • y)) (x + t • EuclideanSpace.single i 1) i)
      = fun t => c * lam * pderiv f (lam • (x + t • EuclideanSpace.single i 1)) i := by
    funext t
    exact pderiv_scaled f c lam _ i (hdiff _)
  have hstep2 : (fun t : ℝ => c * lam * pderiv f (lam • (x + t • EuclideanSpace.single i 1)) i)
      = fun t => (c * lam) * pderiv f (lam • x + (lam * t) • EuclideanSpace.single i 1) i := by
    funext t
    congr 1
    congr 1
    rw [smul_add_smul]
  have hH : DifferentiableAt ℝ
      (fun r : ℝ => pderiv f (lam • x + r • EuclideanSpace.single i 1) i) 0 :=
    (hP _).comp 0 (differentiableAt_line _ _ _)
  have hH' : DifferentiableAt ℝ (fun r : ℝ => pderiv f (lam • x + r • EuclideanSpace.single i 1) i)
      (lam * 0) := by
    simpa using hH
  have hd2 : DifferentiableAt ℝ
      (fun t : ℝ => pderiv f (lam • x + (lam * t) • EuclideanSpace.single i 1) i) 0 :=
    hH'.comp 0 (differentiableAt_const_mul_self _ _)
  have hcomp2 : deriv (fun t : ℝ => pderiv f (lam • x + (lam * t) • EuclideanSpace.single i 1) i) 0
      = deriv (fun r : ℝ => pderiv f (lam • x + r • EuclideanSpace.single i 1) i) 0 * lam := by
    have h := deriv_comp_of_eq (x := (0 : ℝ)) (y := (0 : ℝ)) hH
      (differentiableAt_const_mul_self lam 0) (mul_zero lam)
    rw [deriv_const_mul_id] at h
    simp only [mul_zero] at h
    exact h
  have hLHS : secondPartial (fun y => c * f (lam • y)) x i
      = deriv (fun t : ℝ =>
        pderiv (fun y => c * f (lam • y)) (x + t • EuclideanSpace.single i 1) i) 0 :=
    rfl
  rw [hLHS, hstep, hstep2, deriv_const_mul (c * lam) hd2, hcomp2]
  have hRHS : deriv (fun r : ℝ => pderiv f (lam • x + r • EuclideanSpace.single i 1) i) 0
      = secondPartial f (lam • x) i := rfl
  rw [hRHS]
  ring

private theorem laplacian_scaled (f : Plane → ℝ) (c lam : ℝ) (x : Plane)
    (hf : ∀ z, ContDiffAt ℝ 2 f z) :
    laplacian (fun y => c * f (lam • y)) x = c * lam ^ 2 * laplacian f (lam • x) := by
  have hLHS : laplacian (fun y => c * f (lam • y)) x
      = ∑ i : Fin 2, secondPartial (fun y => c * f (lam • y)) x i := rfl
  have hRHS : laplacian f (lam • x) = ∑ i : Fin 2, secondPartial f (lam • x) i := rfl
  rw [hLHS, hRHS, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => secondPartial_scaled f c lam x i hf)

private theorem timeDeriv_scaled (u : Plane → ℝ → ℝ) (c lam μ : ℝ) (x : Plane) (t : ℝ)
    (hu : DifferentiableAt ℝ (fun s => u (lam • x) s) (μ * t)) :
    timeDeriv (fun x t => c * u (lam • x) (μ * t)) x t
      = c * μ * timeDeriv u (lam • x) (μ * t) := by
  have hLHS : timeDeriv (fun x t => c * u (lam • x) (μ * t)) x t
      = deriv (fun s : ℝ => c * u (lam • x) (μ * s)) t := rfl
  rw [hLHS]
  have hd : DifferentiableAt ℝ (fun s : ℝ => u (lam • x) (μ * s)) t :=
    hu.comp t (differentiableAt_const_mul_self μ t)
  rw [deriv_const_mul c hd]
  have hcomp : deriv (fun s : ℝ => u (lam • x) (μ * s)) t
      = deriv (fun s => u (lam • x) s) (μ * t) * μ := by
    have h := deriv_comp_of_eq (x := t) (y := μ * t) hu (differentiableAt_const_mul_self μ t) rfl
    rw [deriv_const_mul_id] at h
    exact h
  rw [hcomp]
  have hRHS : deriv (fun s => u (lam • x) s) (μ * t) = timeDeriv u (lam • x) (μ * t) := rfl
  rw [hRHS]
  ring

private theorem log_kernel_rescaled_ae (u : Plane → ℝ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (x : Plane) (s : ℝ) :
    (fun z => Real.log ‖x - lam⁻¹ • z‖ * (lam ^ 2 * u (lam • (lam⁻¹ • z)) s)) =ᵐ[volume]
    (fun z => (Real.log ‖lam • x - z‖ - Real.log lam) * (lam ^ 2 * u z s)) := by
  have hpoint : ∀ z : Plane, z ≠ lam • x →
      Real.log ‖x - lam⁻¹ • z‖ * (lam ^ 2 * u (lam • (lam⁻¹ • z)) s)
      = (Real.log ‖lam • x - z‖ - Real.log lam) * (lam ^ 2 * u z s) := by
    intro z hne
    have hsmul : lam • (lam⁻¹ • z) = z := smul_inv_smul₀ (ne_of_gt hlam) z
    have hsub : x - lam⁻¹ • z = lam⁻¹ • (lam • x - z) := by
      rw [smul_sub, inv_smul_smul₀ (ne_of_gt hlam)]
    have hnorm : ‖x - lam⁻¹ • z‖ = lam⁻¹ * ‖lam • x - z‖ := by
      rw [hsub, norm_smul]
      congr 1
      rw [norm_inv, Real.norm_eq_abs, abs_of_pos hlam]
    have hne0 : lam • x - z ≠ 0 := by
      intro hcon
      apply hne
      have hzz : z = lam • x - (lam • x - z) := by abel
      rw [hcon, sub_zero] at hzz
      exact hzz
    have hne' : ‖lam • x - z‖ ≠ 0 := norm_ne_zero_iff.mpr hne0
    have hlog : Real.log ‖x - lam⁻¹ • z‖ = Real.log ‖lam • x - z‖ - Real.log lam := by
      rw [hnorm, Real.log_mul (inv_ne_zero (ne_of_gt hlam)) hne', Real.log_inv]
      ring
    rw [hsmul, hlog]
  change ∀ᶠ z in ae volume,
    (fun z => Real.log ‖x - lam⁻¹ • z‖ * (lam ^ 2 * u (lam • (lam⁻¹ • z)) s)) z
    = (fun z => (Real.log ‖lam • x - z‖ - Real.log lam) * (lam ^ 2 * u z s)) z
  rw [ae_iff]
  apply measure_mono_null _ (measure_singleton (lam • x))
  intro z hz
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hz ⊢
  by_contra hne
  exact hz (hpoint z hne)

private theorem newton_rescaled (u : Plane → ℝ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (x : Plane) (s : ℝ) (vval : ℝ)
    (hK1 : Integrable (fun z => Real.log ‖lam • x - z‖ * u z s) volume)
    (hK2 : Integrable (fun z => u z s) volume)
    (hv : vval = -(1 / (2 * Real.pi)) * ∫ z, Real.log ‖lam • x - z‖ * u z s ∂volume) :
    Integrable (fun y => Real.log ‖x - y‖ * (lam ^ 2 * u (lam • y) s)) volume ∧
    newtonPotential (fun y => lam ^ 2 * u (lam • y) s) x
      = vval + (1 / (2 * Real.pi)) * Real.log lam * ∫ z, u z s ∂volume := by
  have h1 : Integrable (fun z => Real.log ‖lam • x - z‖ * (lam ^ 2 * u z s)) volume := by
    have hcongr : (fun z => Real.log ‖lam • x - z‖ * (lam ^ 2 * u z s))
        = fun z => lam ^ 2 * (Real.log ‖lam • x - z‖ * u z s) := by
      funext z
      ring
    rw [hcongr]
    exact hK1.const_mul (lam ^ 2)
  have h2 : Integrable (fun z => Real.log lam * (lam ^ 2 * u z s)) volume := by
    have hcongr2 : (fun z => Real.log lam * (lam ^ 2 * u z s))
        = fun z => (Real.log lam * lam ^ 2) * u z s := by
      funext z
      ring
    rw [hcongr2]
    exact hK2.const_mul (Real.log lam * lam ^ 2)
  have hG : Integrable
      (fun z => (Real.log ‖lam • x - z‖ - Real.log lam) * (lam ^ 2 * u z s)) volume := by
    have hcongrG : (fun z => (Real.log ‖lam • x - z‖ - Real.log lam) * (lam ^ 2 * u z s))
        = fun z => (Real.log ‖lam • x - z‖ * (lam ^ 2 * u z s))
          - (Real.log lam * (lam ^ 2 * u z s)) := by
      funext z
      ring
    rw [hcongrG]
    exact h1.sub h2
  have hae : (fun z => Real.log ‖x - lam⁻¹ • z‖ * (lam ^ 2 * u (lam • (lam⁻¹ • z)) s)) =ᵐ[volume]
      (fun z => (Real.log ‖lam • x - z‖ - Real.log lam) * (lam ^ 2 * u z s)) :=
    log_kernel_rescaled_ae u lam hlam x s
  have hF'int : Integrable
      (fun z => Real.log ‖x - lam⁻¹ • z‖ * (lam ^ 2 * u (lam • (lam⁻¹ • z)) s)) volume :=
    hG.congr hae.symm
  have hFun : (fun y => Real.log ‖x - y‖ * (lam ^ 2 * u (lam • y) s))
      = (fun z => Real.log ‖x - lam⁻¹ • z‖ * (lam ^ 2 * u (lam • (lam⁻¹ • z)) s)) ∘ (lam • ·) := by
    funext y
    simp only [Function.comp_apply]
    rw [inv_smul_smul₀ (ne_of_gt hlam)]
  have hFint : Integrable (fun y => Real.log ‖x - y‖ * (lam ^ 2 * u (lam • y) s)) volume := by
    rw [hFun]
    exact hF'int.comp_smul (ne_of_gt hlam)
  refine ⟨hFint, ?_⟩
  have hval : (∫ y, Real.log ‖x - y‖ * (lam ^ 2 * u (lam • y) s) ∂volume)
      = (lam ^ 2)⁻¹ * ∫ z, (Real.log ‖lam • x - z‖ - Real.log lam) * (lam ^ 2 * u z s) ∂volume := by
    have hComp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Plane))
      (f := (fun z => Real.log ‖x - lam⁻¹ • z‖ * (lam ^ 2 * u (lam • (lam⁻¹ • z)) s)))
      (R := lam) (hR := le_of_lt hlam)
    rw [finrank_plane, smul_eq_mul] at hComp
    rw [hFun, Function.comp_def]
    rw [hComp, integral_congr_ae hae]
  have eK1 : (∫ z, Real.log ‖lam • x - z‖ * (lam ^ 2 * u z s) ∂volume)
      = lam ^ 2 * ∫ z, Real.log ‖lam • x - z‖ * u z s ∂volume := by
    have hcongr : (fun z => Real.log ‖lam • x - z‖ * (lam ^ 2 * u z s))
        = fun z => lam ^ 2 * (Real.log ‖lam • x - z‖ * u z s) := by
      funext z
      ring
    rw [hcongr, integral_const_mul]
  have eK2 : (∫ z, Real.log lam * (lam ^ 2 * u z s) ∂volume)
      = (Real.log lam * lam ^ 2) * ∫ z, u z s ∂volume := by
    have hcongr2 : (fun z => Real.log lam * (lam ^ 2 * u z s))
        = fun z => (Real.log lam * lam ^ 2) * u z s := by
      funext z
      ring
    rw [hcongr2, integral_const_mul]
  have hsub : (∫ z, (Real.log ‖lam • x - z‖ * (lam ^ 2 * u z s))
      - (Real.log lam * (lam ^ 2 * u z s)) ∂volume)
      = (∫ z, Real.log ‖lam • x - z‖ * (lam ^ 2 * u z s) ∂volume)
        - (∫ z, Real.log lam * (lam ^ 2 * u z s) ∂volume) :=
    integral_sub h1 h2
  have hGval : (∫ z, (Real.log ‖lam • x - z‖ - Real.log lam) * (lam ^ 2 * u z s) ∂volume)
      = lam ^ 2 * (∫ z, Real.log ‖lam • x - z‖ * u z s ∂volume)
        - (Real.log lam * lam ^ 2) * ∫ z, u z s ∂volume := by
    have hFunG : (fun z => (Real.log ‖lam • x - z‖ - Real.log lam) * (lam ^ 2 * u z s))
        = fun z => (Real.log ‖lam • x - z‖ * (lam ^ 2 * u z s))
          - (Real.log lam * (lam ^ 2 * u z s)) := by
      funext z
      ring
    rw [hFunG, hsub, eK1, eK2]
  have hNP : newtonPotential (fun y => lam ^ 2 * u (lam • y) s) x
      = -(1 / (2 * Real.pi)) * ∫ y, Real.log ‖x - y‖ * (lam ^ 2 * u (lam • y) s) ∂volume := rfl
  rw [hNP, hval, hGval, hv]
  have hC : (lam ^ 2)⁻¹ * lam ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hlam))
  set w : ℝ := 1 / (2 * Real.pi) with hw
  have ealg : ∀ (B C K1 K2 L : ℝ), -(w) * (B * (C * K1 - (L * C) * K2))
      = (-(w) * (B * C)) * K1 + ((w) * (L * (B * C))) * K2 := by
    intro B C K1 K2 L
    ring
  rw [ealg]
  rw [hC]
  ring

private theorem pderiv_add_const (f : Plane → ℝ) (C : ℝ) (x : Plane) (i : Fin 2) :
    pderiv (fun y => f y + C) x i = pderiv f x i := by
  have hLHS : pderiv (fun y => f y + C) x i
      = deriv (fun s : ℝ => f (x + s • EuclideanSpace.single i 1) + C) 0 := rfl
  rw [hLHS]
  have hRHS : pderiv f x i
      = deriv (fun s : ℝ => f (x + s • EuclideanSpace.single i 1)) 0 := rfl
  rw [hRHS]
  exact deriv_add_const C

private theorem secondPartial_add_const (f : Plane → ℝ) (C : ℝ) (x : Plane) (i : Fin 2) :
    secondPartial (fun y => f y + C) x i = secondPartial f x i := by
  have hstep : (fun t : ℝ => pderiv (fun y => f y + C) (x + t • EuclideanSpace.single i 1) i)
      = fun t => pderiv f (x + t • EuclideanSpace.single i 1) i := by
    funext t
    exact pderiv_add_const f C _ i
  have hLHS : secondPartial (fun y => f y + C) x i
      = deriv (fun t : ℝ => pderiv (fun y => f y + C) (x + t • EuclideanSpace.single i 1) i) 0 :=
    rfl
  rw [hLHS, hstep]
  have hRHS : deriv (fun t : ℝ => pderiv f (x + t • EuclideanSpace.single i 1) i) 0
      = secondPartial f x i := rfl
  exact hRHS

private theorem laplacian_add_const (f : Plane → ℝ) (C : ℝ) (x : Plane) :
    laplacian (fun y => f y + C) x = laplacian f x := by
  have hLHS : laplacian (fun y => f y + C) x
      = ∑ i : Fin 2, secondPartial (fun y => f y + C) x i := rfl
  have hRHS : laplacian f x = ∑ i : Fin 2, secondPartial f x i := rfl
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl (fun i _ => secondPartial_add_const f C x i)

private theorem chemotaxisDiv_scaled (uf vf : Plane → ℝ) (c lam : ℝ) (x : Plane) (C : ℝ)
    (huf : ∀ z, ContDiffAt ℝ 2 uf z)
    (hvf : ∀ z, ContDiffAt ℝ 2 vf z) :
    chemotaxisDiv (fun y => c * uf (lam • y)) (fun y => vf (lam • y) + C) x
      = c * lam ^ 2 * chemotaxisDiv uf vf (lam • x) := by
  have hdiffU : ∀ z, DifferentiableAt ℝ uf z := fun z => (huf z).differentiableAt (by decide)
  have hdiffV : ∀ z, DifferentiableAt ℝ vf z := fun z => (hvf z).differentiableAt (by decide)
  have hPV : ∀ (z : Plane) (i : Fin 2), DifferentiableAt ℝ (fun y => pderiv vf y i) z :=
    fun z i => pderiv_differentiableAt vf hvf i z
  have hcomp : ∀ i : Fin 2,
      pderiv (fun y => (c * uf (lam • y)) * grad (fun y => vf (lam • y) + C) y i) x i
        = (c * lam ^ 2) * pderiv (fun z => uf z * pderiv vf z i) (lam • x) i := by
    intro i
    have hgradV : ∀ y : Plane, grad (fun y => vf (lam • y) + C) y i
        = lam * pderiv vf (lam • y) i := by
      intro y
      have e1 : grad (fun y => vf (lam • y) + C) y i
          = pderiv (fun y => vf (lam • y) + C) y i := rfl
      have e2 : (fun y => vf (lam • y)) = fun y => 1 * vf (lam • y) := by
        funext y
        ring
      rw [e1, pderiv_add_const, e2, pderiv_scaled _ 1 _ _ _ (hdiffV _)]
      ring
    have hFun : (fun y => (c * uf (lam • y)) * grad (fun y => vf (lam • y) + C) y i)
        = fun y => (c * lam) * (fun z => uf z * pderiv vf z i) (lam • y) := by
      funext y
      rw [hgradV y]
      change (c * uf (lam • y)) * (lam * pderiv vf (lam • y) i)
        = (c * lam) * (uf (lam • y) * pderiv vf (lam • y) i)
      ring
    have hH : DifferentiableAt ℝ (fun z => uf z * pderiv vf z i) (lam • x) :=
      (hdiffU _).mul (hPV _ i)
    have hscale := pderiv_scaled (fun z => uf z * pderiv vf z i) (c * lam) lam x i hH
    rw [hFun, hscale]
    ring
  have hLHS : chemotaxisDiv (fun y => c * uf (lam • y)) (fun y => vf (lam • y) + C) x
      = ∑ i : Fin 2,
        pderiv (fun y => (c * uf (lam • y)) * grad (fun y => vf (lam • y) + C) y i) x i := rfl
  have hRHS : chemotaxisDiv uf vf (lam • x)
      = ∑ i : Fin 2, pderiv (fun z => uf z * pderiv vf z i) (lam • x) i := by
    have e : chemotaxisDiv uf vf (lam • x)
        = ∑ i : Fin 2, pderiv (fun y => uf y * grad vf y i) (lam • x) i := rfl
    rw [e]
    apply Finset.sum_congr rfl
    intro i _
    have hgrad : (fun y => uf y * grad vf y i) = fun z => uf z * pderiv vf z i := by
      funext y
      have e1 : grad vf y i = pderiv vf y i := rfl
      rw [e1]
    rw [hgrad]
  rw [hLHS, hRHS, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => hcomp i)

private theorem contDiffAt_dilation (lam : ℝ) (x : Plane) :
    ContDiffAt ℝ 2 (lam • ·) x :=
  ContDiffAt.smul (f := fun _ => lam) contDiffAt_const contDiffAt_id

/-- **Scale invariance of the two-dimensional parabolic–elliptic Patlak–Keller–Segel system.**
Fix sensitivity `χ > 0` and nonnegative initial
density `u₀ ∈ L¹₊(ℝ²)` with positive total mass `M = ∫ u₀ > 0`. For cell density
`u ≥ 0` and potential `v` on `ℝ² × (0, T)` satisfying `∂ₜu = Δu - χ ∇ · (u ∇v)`,
`-Δv = u`, `u(·, 0) = u₀` with `L¹` initial trace, with `v` given by the
logarithmic convolution `v(x, t) = -(2π)⁻¹ ∫ ln|x - y| u(y, t) dy` for the
Euclidean norm, the mass-preserving parabolic dilation `u_λ(x, t) = λ² u(λx, λ²t)`
(`λ > 0`) preserves the total mass and the system: `∫ u₀,λ = ∫ u₀`, and
`(u_λ, N ∗ u_λ)` solves the system on `ℝ² × (0, T / λ²)` with initial data `u₀,λ`,
where the rescaled potential is the Newtonian potential of the rescaled density.
The exponent `2` is the `L¹`-critical scaling in dimension `2`. Integrability of
the time slices and of the logarithmic kernel, `C²` spatial regularity, and the
`L¹` initial trace are the source-backed regularity making the mass, the
derivatives, and the convolution meaningful.

Sources: E. F. Keller and L. A. Segel, "Initiation of slime mold aggregation
viewed as an instability", Journal of Theoretical Biology 26(3) (1970), 399–415,
https://doi.org/10.1016/0022-5193(70)90092-5; J. Dolbeault and B. Perthame,
"Optimal critical mass in the two dimensional Keller–Segel model in ℝ²",
Comptes Rendus Mathématique 339(9) (2004), 611–616, Eqs. (1)–(2),
https://doi.org/10.1016/j.crma.2004.08.011. -/
public theorem parabolic_scaling_invariance
    (χ : ℝ) (hχ : 0 < χ)
    (u₀ : Plane → ℝ)
    (hu₀_nonneg : ∀ x, 0 ≤ u₀ x)
    (hu₀_mem : MemLp u₀ 1 volume)
    (hM : 0 < mass u₀)
    (T : ℝ) (hT : 0 < T)
    (u v : Plane → ℝ → ℝ)
    (hsol : IsPKSSolution χ u₀ T u v)
    (lam : ℝ) (hlam : 0 < lam) :
    mass (rescaledInitial u₀ lam) = mass u₀ ∧
    IsPKSSolution χ (rescaledInitial u₀ lam) (T / lam ^ 2)
      (rescaledCell u lam)
      (fun x t => newtonPotential (fun y => rescaledCell u lam y t) x)
    := by
  obtain ⟨hnn, hinit, htrace, hint, hregU, hregV, htime, hlog, hnewt, hpoiss, hpde⟩ := hsol
  -- `hχ`, `hu₀_nonneg` and `hM` are part of the pinned statement; the scaling
  -- argument is linear and needs none of them.
  have _hχ := hχ
  have _hu₀_nonneg := hu₀_nonneg
  have _hM := hM
  have hlam2 : 0 < lam ^ 2 := pow_pos hlam 2
  have hlam2ne : lam ^ 2 ≠ 0 := ne_of_gt hlam2
  have hu₀_int : Integrable u₀ volume := memLp_one_iff_integrable.mp hu₀_mem
  have htime_mem : ∀ t : ℝ, t ∈ Set.Ioo 0 (T / lam ^ 2) → lam ^ 2 * t ∈ Set.Ioo 0 T := by
    intro t ht
    simp only [Set.mem_Ioo] at ht ⊢
    obtain ⟨ht0, htT⟩ := ht
    constructor
    · exact mul_pos hlam2 ht0
    · rw [lt_div_iff₀ hlam2] at htT
      rwa [mul_comm (lam ^ 2) t]
  have hmass : mass (rescaledInitial u₀ lam) = mass u₀ := by
    have hmass_eq : mass (rescaledInitial u₀ lam)
        = ∫ x, lam ^ 2 * u₀ (lam • x) ∂volume := rfl
    have e1 : (∫ x, lam ^ 2 * u₀ (lam • x) ∂volume)
        = lam ^ 2 * ∫ x, u₀ (lam • x) ∂volume :=
      integral_const_mul _ _
    have e2 : ∫ x, u₀ (lam • x) ∂volume = (lam ^ 2)⁻¹ * ∫ x, u₀ x ∂volume := by
      have h := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Plane))
        (f := u₀) (R := lam) (hR := le_of_lt hlam)
      rw [finrank_plane, smul_eq_mul] at h
      exact h
    have hmass0 : mass u₀ = ∫ x, u₀ x ∂volume := rfl
    rw [hmass_eq, e1, e2, hmass0, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 (ne_of_gt hlam)), one_mul]
  have hVeq_all : ∀ t : ℝ, t ∈ Set.Ioo 0 (T / lam ^ 2) →
      (fun y => (fun x t => newtonPotential (fun w => rescaledCell u lam w t) x) y t)
      = fun y => v (lam • y) (lam ^ 2 * t)
        + (1 / (2 * Real.pi)) * Real.log lam * ∫ z, u z (lam ^ 2 * t) ∂volume := by
    intro t ht
    have hs := htime_mem t ht
    funext y
    have hK1y : Integrable (fun z => Real.log ‖lam • y - z‖ * u z (lam ^ 2 * t)) volume :=
      hlog _ _ hs
    have hK2 : Integrable (fun z => u z (lam ^ 2 * t)) volume := hint _ hs
    have hv : v (lam • y) (lam ^ 2 * t)
        = -(1 / (2 * Real.pi)) * ∫ z, Real.log ‖lam • y - z‖ * u z (lam ^ 2 * t) ∂volume :=
      hnewt _ _ hs
    have hshift :=
      (newton_rescaled u lam hlam y (lam ^ 2 * t) (v (lam • y) (lam ^ 2 * t)) hK1y hK2 hv).2
    exact hshift
  have c1 : ∀ x t, t ∈ Set.Ioo 0 (T / lam ^ 2) → 0 ≤ rescaledCell u lam x t := by
    intro x t ht
    have hs := htime_mem t ht
    have hnn' := hnn (lam • x) (lam ^ 2 * t) hs
    change 0 ≤ lam ^ 2 * u (lam • x) (lam ^ 2 * t)
    exact mul_nonneg (by positivity) hnn'
  have c2 : ∀ x, rescaledCell u lam x 0 = rescaledInitial u₀ lam x := by
    intro x
    have h0 : lam ^ 2 * (0 : ℝ) = 0 := mul_zero _
    change lam ^ 2 * u (lam • x) (lam ^ 2 * 0) = lam ^ 2 * u₀ (lam • x)
    rw [h0, hinit (lam • x)]
  have c3 : Filter.Tendsto
      (fun t => eLpNorm (fun x => rescaledCell u lam x t - rescaledInitial u₀ lam x) 1 volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hpoint : ∀ t : ℝ, t ∈ Set.Ioo 0 (T / lam ^ 2) →
        eLpNorm (fun x => rescaledCell u lam x t - rescaledInitial u₀ lam x) 1 volume
        = eLpNorm (fun x => u x (lam ^ 2 * t) - u₀ x) 1 volume := by
      intro t ht
      have hs := htime_mem t ht
      have hu_int : Integrable (fun x => u x (lam ^ 2 * t)) volume := hint _ hs
      have hH : AEStronglyMeasurable (fun x => u x (lam ^ 2 * t) - u₀ x) volume :=
        (hu_int.sub hu₀_int).aestronglyMeasurable
      have heq : (fun x => rescaledCell u lam x t - rescaledInitial u₀ lam x)
          = fun x => lam ^ 2 * ((fun x => u x (lam ^ 2 * t) - u₀ x) (lam • x)) := by
        funext x
        change lam ^ 2 * u (lam • x) (lam ^ 2 * t) - lam ^ 2 * u₀ (lam • x)
          = lam ^ 2 * (u (lam • x) (lam ^ 2 * t) - u₀ (lam • x))
        ring
      rw [heq]
      exact eLpNorm_comp_dilation (fun x => u x (lam ^ 2 * t) - u₀ x) lam hlam hH
    have hscale_tendsto : Filter.Tendsto (fun t : ℝ => lam ^ 2 * t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hcont : ContinuousAt (fun t : ℝ => lam ^ 2 * t) 0 :=
          continuousAt_const.mul continuousAt_id
        have ht : Filter.Tendsto (fun t : ℝ => lam ^ 2 * t) (nhdsWithin 0 (Set.Ioi 0))
            (nhds (lam ^ 2 * 0)) :=
          hcont.tendsto.mono_left nhdsWithin_le_nhds
        rw [mul_zero] at ht
        exact ht
      · apply eventually_nhdsWithin_of_forall
        intro t ht
        simp only [Set.mem_Ioi] at ht ⊢
        exact mul_pos hlam2 ht
    have hcomp := htrace.comp hscale_tendsto
    have hmem : Set.Ioo (0 : ℝ) (T / lam ^ 2) ∈ nhdsWithin 0 (Set.Ioi 0) := by
      have hT' : 0 < T / lam ^ 2 := div_pos hT hlam2
      have heq : Set.Ioo (0 : ℝ) (T / lam ^ 2) = Set.Ioi 0 ∩ Set.Iio (T / lam ^ 2) := by
        ext t
        simp
      rw [heq]
      exact inter_mem_nhdsWithin _ (Iio_mem_nhds hT')
    have hev : ((fun s => eLpNorm (fun x => u x s - u₀ x) 1 volume) ∘ (fun t => lam ^ 2 * t))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun t => eLpNorm (fun x => rescaledCell u lam x t - rescaledInitial u₀ lam x)
          1 volume) := by
      change ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
        ((fun s => eLpNorm (fun x => u x s - u₀ x) 1 volume) ∘ (fun t => lam ^ 2 * t)) t
        = (fun t => eLpNorm (fun x => rescaledCell u lam x t - rescaledInitial u₀ lam x) 1 volume) t
      filter_upwards [hmem] with t ht
      change eLpNorm (fun x => u x (lam ^ 2 * t) - u₀ x) 1 volume
        = eLpNorm (fun x => rescaledCell u lam x t - rescaledInitial u₀ lam x) 1 volume
      exact (hpoint t ht).symm
    exact hcomp.congr' hev
  have c4 : ∀ t, t ∈ Set.Ioo 0 (T / lam ^ 2) →
      Integrable (fun y => rescaledCell u lam y t) volume := by
    intro t ht
    have hs := htime_mem t ht
    have hu_int : Integrable (fun y => u y (lam ^ 2 * t)) volume := hint _ hs
    have hcomp : Integrable ((fun z => u z (lam ^ 2 * t)) ∘ (lam • ·)) volume :=
      hu_int.comp_smul (ne_of_gt hlam)
    have hcongr : (fun y => rescaledCell u lam y t)
        = fun y => lam ^ 2 * ((fun z => u z (lam ^ 2 * t)) ∘ (lam • ·)) y := rfl
    rw [hcongr]
    exact hcomp.const_mul (lam ^ 2)
  have c5 : ∀ x t, t ∈ Set.Ioo 0 (T / lam ^ 2) →
      ContDiffAt ℝ 2 (fun y => rescaledCell u lam y t) x := by
    intro x t ht
    have hs := htime_mem t ht
    have hcompU : ContDiffAt ℝ 2 ((fun z => u z (lam ^ 2 * t)) ∘ (lam • ·)) x :=
      ContDiffAt.comp x (hregU _ _ hs) (contDiffAt_dilation lam x)
    exact ContDiffAt.smul (f := fun _ => lam ^ 2) contDiffAt_const hcompU
  have c6 : ∀ x t, t ∈ Set.Ioo 0 (T / lam ^ 2) →
      ContDiffAt ℝ 2
        (fun y => (fun x t => newtonPotential (fun w => rescaledCell u lam w t) x) y t) x := by
    intro x t ht
    have hs := htime_mem t ht
    rw [hVeq_all t ht]
    have hcompV : ContDiffAt ℝ 2 ((fun z => v z (lam ^ 2 * t)) ∘ (lam • ·)) x :=
      ContDiffAt.comp x (hregV _ _ hs) (contDiffAt_dilation lam x)
    exact ContDiffAt.add hcompV contDiffAt_const
  have c7 : ∀ x t, t ∈ Set.Ioo 0 (T / lam ^ 2) →
      DifferentiableAt ℝ (fun s => rescaledCell u lam x s) t := by
    intro x t ht
    have hs := htime_mem t ht
    have hu : DifferentiableAt ℝ (fun s => u (lam • x) s) (lam ^ 2 * t) := htime _ _ hs
    have hcomp : DifferentiableAt ℝ ((fun s => u (lam • x) s) ∘ (fun s => lam ^ 2 * s)) t :=
      hu.comp t (differentiableAt_const_mul_self _ _)
    exact (differentiableAt_const _).mul hcomp
  have c8 : ∀ x t, t ∈ Set.Ioo 0 (T / lam ^ 2) →
      Integrable (fun y => Real.log ‖x - y‖ * rescaledCell u lam y t) volume := by
    intro x t ht
    have hs := htime_mem t ht
    have hK1 : Integrable (fun z => Real.log ‖lam • x - z‖ * u z (lam ^ 2 * t)) volume :=
      hlog _ _ hs
    have hK2 : Integrable (fun z => u z (lam ^ 2 * t)) volume := hint _ hs
    have hv : v (lam • x) (lam ^ 2 * t)
        = -(1 / (2 * Real.pi)) * ∫ z, Real.log ‖lam • x - z‖ * u z (lam ^ 2 * t) ∂volume :=
      hnewt _ _ hs
    have hNR :=
      (newton_rescaled u lam hlam x (lam ^ 2 * t) (v (lam • x) (lam ^ 2 * t)) hK1 hK2 hv).1
    exact hNR
  have c9 : ∀ x t, t ∈ Set.Ioo 0 (T / lam ^ 2) →
      (fun x t => newtonPotential (fun y => rescaledCell u lam y t) x) x t
      = newtonPotential (fun y => rescaledCell u lam y t) x :=
    fun x t _ => rfl
  have c10 : ∀ x t, t ∈ Set.Ioo 0 (T / lam ^ 2) →
      -laplacian
          (fun y => (fun x t => newtonPotential (fun w => rescaledCell u lam w t) x) y t) x
      = rescaledCell u lam x t := by
    intro x t ht
    have hs := htime_mem t ht
    rw [hVeq_all t ht, laplacian_add_const]
    have e2 : (fun y => v (lam • y) (lam ^ 2 * t)) = fun y => 1 * v (lam • y) (lam ^ 2 * t) := by
      funext y
      ring
    rw [e2]
    have hreg : ∀ z, ContDiffAt ℝ 2 (fun y => v y (lam ^ 2 * t)) z := fun z => hregV z _ hs
    rw [laplacian_scaled _ 1 _ _ hreg]
    have hpoiss' := hpoiss (lam • x) (lam ^ 2 * t) hs
    have hU : rescaledCell u lam x t = lam ^ 2 * u (lam • x) (lam ^ 2 * t) := rfl
    rw [hU]
    have hring : -(1 * lam ^ 2 * laplacian (fun y => v y (lam ^ 2 * t)) (lam • x))
        = lam ^ 2 * (-laplacian (fun y => v y (lam ^ 2 * t)) (lam • x)) := by
      ring
    rw [hring, hpoiss']
  have c11 : ∀ x t, t ∈ Set.Ioo 0 (T / lam ^ 2) →
      timeDeriv (rescaledCell u lam) x t
      = laplacian (fun y => rescaledCell u lam y t) x
        - χ * chemotaxisDiv (fun y => rescaledCell u lam y t)
          (fun y => (fun x t => newtonPotential (fun w => rescaledCell u lam w t) x) y t) x := by
    intro x t ht
    have hs := htime_mem t ht
    have hPDE := hpde (lam • x) (lam ^ 2 * t) hs
    have hTu : timeDeriv (rescaledCell u lam) x t
        = lam ^ 2 * lam ^ 2 * timeDeriv u (lam • x) (lam ^ 2 * t) :=
      timeDeriv_scaled u (lam ^ 2) lam (lam ^ 2) x t (htime _ _ hs)
    have hLu : laplacian (fun y => rescaledCell u lam y t) x
        = lam ^ 2 * lam ^ 2 * laplacian (fun y => u y (lam ^ 2 * t)) (lam • x) :=
      laplacian_scaled (fun y => u y (lam ^ 2 * t)) (lam ^ 2) lam x (fun z => hregU z _ hs)
    have hCuv : chemotaxisDiv (fun y => rescaledCell u lam y t)
          (fun y => (fun x t => newtonPotential (fun w => rescaledCell u lam w t) x) y t) x
        = lam ^ 2 * lam ^ 2 * chemotaxisDiv (fun y => u y (lam ^ 2 * t))
          (fun y => v y (lam ^ 2 * t)) (lam • x) := by
      rw [hVeq_all t ht]
      exact chemotaxisDiv_scaled (fun y => u y (lam ^ 2 * t)) (fun y => v y (lam ^ 2 * t))
        (lam ^ 2) lam x ((1 / (2 * Real.pi)) * Real.log lam * ∫ z, u z (lam ^ 2 * t) ∂volume)
        (fun z => hregU z _ hs) (fun z => hregV z _ hs)
    rw [hTu, hLu, hCuv]
    linear_combination (lam ^ 2 * lam ^ 2) * hPDE
  refine ⟨hmass, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩

end WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted
