/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.DiscBoundaryChart
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A radial convolution as a Helgason–Fourier multiplier

In the upper half-plane chart pointing at a prescribed boundary point, the Poisson kernel is
height. Moving the origin to a point `p` by the affine hyperbolic isometry `u ↦ p.re + p.im*u`
multiplies all heights by `p.im`. This gives the convolution multiplier by a change of variables
and Fubini, without assuming a spectral decomposition or inversion formula.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Matrix
open scoped UpperHalfPlane MatrixGroups

namespace Complex.UnitDisc

private def affineMove (p : ℍ) : GL (Fin 2) ℝ :=
  .mkOfDetNeZero !![p.im, p.re; 0, 1] (by simp [p.im_ne_zero])

private theorem affineMove_smul (p z : ℍ) :
    affineMove p • z = p.re +ᵥ (⟨p.im, p.im_pos⟩ : {r : ℝ // 0 < r}) • z := by
  apply UpperHalfPlane.ext
  have hd : 0 < (affineMove p).det.val := by simpa [affineMove] using p.im_pos
  rw [UpperHalfPlane.coe_smul_of_det_pos hd]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, affineMove, UpperHalfPlane.coe_vadd,
    UpperHalfPlane.coe_pos_real_smul, Complex.real_smul, add_comm]

private theorem affineMove_origin (p : ℍ) : affineMove p • UpperHalfPlane.I = p := by
  rw [affineMove_smul]
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_pos_real_smul,
    Complex.real_smul]

private theorem affineMove_isometry (p : ℍ) : Isometry ((affineMove p) • · : ℍ → ℍ) := by
  simp_rw [affineMove_smul]
  exact (UpperHalfPlane.isometry_real_vadd p.re).comp (UpperHalfPlane.isometry_pos_mul _)

private theorem wave_affine (ρ : ℂ) (b : Circle) (p z : ℍ) :
    horocyclicWave ρ b (boundaryChart b (affineMove p • z)) =
      horocyclicWave ρ b (boundaryChart b p) * horocyclicWave ρ b (boundaryChart b z) := by
  simp only [horocyclicWave_boundaryChart, affineMove_smul, UpperHalfPlane.vadd_im,
    UpperHalfPlane.pos_real_im, Real.log_mul p.im_ne_zero z.im_ne_zero, ofReal_add, mul_add,
    exp_add]

/-- For a radial interaction with complex distance profile `k` on the curvature `−1` hyperbolic
plane, every horocyclic wave of complex parameter `ρ` and boundary direction `b` is multiplied
under the integral operator by `∫ k(d(i,u)) e(ρ,b,u) dm(u)` in the chart pointing at `b`.
Here `p` is any half-plane point and `dm=dx dy/y²`. Integrals are totalized as in Mathlib.
Sources: derived by the hyperbolic change of variables from P. Chossat (2020), Eqs. (22)–(24)
and Proposition 4, doi:10.1186/s13408-020-0079-y. -/
theorem radialIntegral_horocyclicWave (k : ℝ → ℂ) (ρ : ℂ) (b : Circle) (p : ℍ) :
    (∫ z : ℍ, k (dist p z) * horocyclicWave ρ b (boundaryChart b z)) =
      horocyclicWave ρ b (boundaryChart b p) *
        ∫ z : ℍ, k (dist UpperHalfPlane.I z) * horocyclicWave ρ b (boundaryChart b z) := by
  rw [← integral_smul_eq_self (g := affineMove p)
    (fun z : ℍ ↦ k (dist p z) * horocyclicWave ρ b (boundaryChart b z))]
  have hd (z : ℍ) : dist p (affineMove p • z) = dist UpperHalfPlane.I z := by
    simpa only [affineMove_origin] using (affineMove_isometry p).dist_eq UpperHalfPlane.I z
  simp only [hd, wave_affine]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

/-- In the chart at unit boundary point `b`, the Helgason–Fourier coefficient at complex
parameter `ρ` of a field `f` in upper half-plane coordinates is its hyperbolic area integral
against the disc wave with parameter `−ρ`. The integral is zero if not integrable.
Sources: P. Chossat (2020), Definition 3, Eq. (24), doi:10.1186/s13408-020-0079-y. -/
def helgasonCoefficient (ρ : ℂ) (b : Circle) (f : ℍ → ℂ) : ℂ :=
  ∫ z : ℍ, f z * horocyclicWave (-ρ) b (boundaryChart b z)

/-- For a complex distance profile `k`, a field `f` in the upper half-plane chart at the
unit boundary point `b`, and complex parameter `ρ`, transforming the radial integral operator
multiplies the transform of `f` by the transform of the origin profile. The weighted double
integrand `k(d(z,u)) f(u) e(−ρ,b,z)` must be integrable for product hyperbolic area. This is a
pointwise statement at the chosen transform parameters, not an assertion of absolute convergence
at every complex parameter for arbitrary `L¹` data.
Sources: P. Chossat (2020), Definition 3 and Proposition 4, doi:10.1186/s13408-020-0079-y;
the pointwise Fubini hypothesis is explicit here. -/
theorem helgasonCoefficient_radialIntegral (k : ℝ → ℂ) (f : ℍ → ℂ) (ρ : ℂ) (b : Circle)
    (h : Integrable (fun p : ℍ × ℍ ↦ k (dist p.1 p.2) * f p.2 *
      horocyclicWave (-ρ) b (boundaryChart b p.1)) (volume.prod volume)) :
    helgasonCoefficient ρ b (fun z ↦ ∫ u : ℍ, k (dist z u) * f u) =
      helgasonCoefficient ρ b f *
        helgasonCoefficient ρ b (fun z ↦ k (dist UpperHalfPlane.I z)) := by
  unfold helgasonCoefficient
  have hi (z : ℍ) := (integral_mul_const (horocyclicWave (-ρ) b (boundaryChart b z))
    (fun u : ℍ ↦ k (dist z u) * f u) (μ := volume)).symm
  simp only [hi]
  rw [integral_integral_swap h]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  have he : (∫ z : ℍ, k (dist z u) * f u * horocyclicWave (-ρ) b (boundaryChart b z)) =
      f u * (∫ z : ℍ, k (dist u z) * horocyclicWave (-ρ) b (boundaryChart b z)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [dist_comm z u]
    ring
  rw [he, radialIntegral_horocyclicWave, mul_assoc]

end Complex.UnitDisc
