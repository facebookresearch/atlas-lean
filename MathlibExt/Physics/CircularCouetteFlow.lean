/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Sqrt


/-!
# Circular Couette flow between rotating cylinders

For `0 < a < b`, real angular velocities and positive viscosity and density, the explicit
angular velocity is smooth on the closed radial interval and satisfies both boundary values.
Every radial pressure with the prescribed derivative gives a smooth steady incompressible
solution on the open annulus. The profile is unique among `C²` rotational profiles with these
boundary values and a differentiable pressure satisfying the steady equations.

The proof computes coordinate derivatives and the Laplacian. For uniqueness, Rolle's theorem
on a closed circle forces the rotational ODE; constancy of the weighted derivative and a second
application of Rolle's theorem determine the profile. The torque is constant throughout the
closed radial interval, including within-set derivatives at both endpoints, and equal angular
velocities give rigid rotation and zero torque.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books (2010), Sections 41-1 and 41-6, Eqs. (41.1)–(41.11),
https://www.feynmanlectures.caltech.edu/II_41.html.
-/

open Set
open scoped ContDiff

namespace MathlibExt.Physics

private lemma profile_smooth {a b A B : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ ∞ (fun r : ℝ => -A / (2 * r ^ 2) + B) (Icc a b) := by
  apply ContDiffOn.add
  · apply ContDiffOn.div contDiffOn_const (contDiffOn_const.mul (contDiffOn_id.pow 2))
    intro r hr
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha hr.1)))
  · exact contDiffOn_const

private lemma profile_hasDerivAt {A B r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => -A / (2 * r ^ 2) + B) (A / r ^ 3) r := by
  have hd := ((hasDerivAt_const r (-A)).div
    (((hasDerivAt_id r).pow 2).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr))).add_const B
  have heq : (0 * (2 * r ^ 2) - -A * (2 * (2 * r ^ (2 - 1) * 1))) /
      (2 * r ^ 2) ^ 2 = A / r ^ 3 := by
    field_simp
    ring
  simpa only [Pi.pow_apply, Pi.div_apply, id_eq, Nat.cast_ofNat, heq] using! hd

private lemma radius_smooth {a b : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
      Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) {x | a < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ∧
        Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < b} := by
  apply ContDiffOn.sqrt (by fun_prop)
  intro x hx hz
  have hpos := ha.trans hx.1
  exact (ne_of_gt hpos) (by simp [hz])

private lemma velocity_smooth {a b : ℝ} {Ω : ℝ → ℝ} (ha : 0 < a)
    (hΩ : ContDiffOn ℝ ∞ Ω (Icc a b)) :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
      Ω (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) • WithLp.toLp 2 ![-x 1, x 0, 0])
      {x | a < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ∧ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < b} := by
  have hc := hΩ.comp (radius_smooth ha) (fun x hx => ⟨hx.1.le, hx.2.le⟩)
  apply hc.smul
  apply PiLp.contDiff_toLp.comp_contDiffOn
  apply contDiffOn_pi.2
  intro i
  fin_cases i
  · change ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => -x 1) _
    fun_prop
  · change ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x 0) _
    fun_prop
  · change ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ)) _
    exact contDiffOn_const

private lemma pressure_smooth {a b A B ρ : ℝ} {p : ℝ → ℝ} (ha : 0 < a)
    (hp : ∀ r ∈ Ioo a b, HasDerivAt p (ρ * r * (-A / (2 * r ^ 2) + B) ^ 2) r) :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
      p (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)))
      {x | a < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ∧ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < b} := by
  have hprofile : ContDiffOn ℝ ∞ (fun r : ℝ => -A / (2 * r ^ 2) + B) (Ioo a b) :=
    (profile_smooth ha).mono Ioo_subset_Icc_self
  have hderiv : ContDiffOn ℝ ∞ (deriv p) (Ioo a b) :=
    ((contDiffOn_const.mul contDiffOn_id).mul (hprofile.pow 2)).congr
      (fun r hr => (hp r hr).deriv)
  have hp' : ContDiffOn ℝ ∞ p (Ioo a b) :=
    (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).2
      ⟨fun r hr => (hp r hr).differentiableAt.differentiableWithinAt, hderiv⟩
  exact hp'.comp (radius_smooth ha) (fun _ hx => hx)

private noncomputable def spin : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![-EuclideanSpace.proj 1, EuclideanSpace.proj 0, 0]

private lemma spin_apply (x : EuclideanSpace ℝ (Fin 3)) :
    spin x = WithLp.toLp 2 ![-x 1, x 0, 0] := by
  ext i
  fin_cases i <;> simp [spin]

private lemma square_hasFDerivAt (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) x := by
  convert ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt (x := x)).pow 2 |>.add
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt (x := x)).pow 2)
    using 1 <;> simp [funext_iff]

private lemma velocity_hasFDerivAt {q : ℝ → ℝ} {q' : ℝ}
    (x : EuclideanSpace ℝ (Fin 3)) (hq : HasDerivAt q q' (x 0 ^ 2 + x 1 ^ 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => q (y 0 ^ 2 + y 1 ^ 2) • spin y)
      (q (x 0 ^ 2 + x 1 ^ 2) • spin +
        (q' • ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
          (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1)).smulRight (spin x)) x := by
  simpa only [Function.comp_def] using!
    (hq.comp_hasFDerivAt x (square_hasFDerivAt x)).smul (spin.hasFDerivAt (x := x))

private lemma velocity_convection {q : ℝ → ℝ} {q' : ℝ}
    (x : EuclideanSpace ℝ (Fin 3)) (hq : HasDerivAt q q' (x 0 ^ 2 + x 1 ^ 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => q (y 0 ^ 2 + y 1 ^ 2) • spin y) x
      (q (x 0 ^ 2 + x 1 ^ 2) • spin x) =
        -(q (x 0 ^ 2 + x 1 ^ 2) ^ 2) • WithLp.toLp 2 ![x 0, x 1, 0] := by
  rw [(velocity_hasFDerivAt x hq).fderiv]
  ext i
  fin_cases i <;> simp [spin_apply, EuclideanSpace.proj] <;> ring

private lemma velocity_divergence {q : ℝ → ℝ} {q' : ℝ}
    (x : EuclideanSpace ℝ (Fin 3)) (hq : HasDerivAt q q' (x 0 ^ 2 + x 1 ^ 2)) :
    (∑ i : Fin 3,
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => q (y 0 ^ 2 + y 1 ^ 2) • spin y) x
        (EuclideanSpace.single i 1)) i) = 0 := by
  rw [(velocity_hasFDerivAt x hq).fderiv]
  simp [Fin.sum_univ_succ, spin_apply, EuclideanSpace.proj]
  ring

private lemma radial_pressure_gradient {ρ : ℝ} {Ω p : ℝ → ℝ}
    (x : EuclideanSpace ℝ (Fin 3)) (hs : x 0 ^ 2 + x 1 ^ 2 ≠ 0)
    (hp : HasDerivAt p
      (ρ * Real.sqrt (x 0 ^ 2 + x 1 ^ 2) * Ω (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) ^ 2)
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))) :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) => p (Real.sqrt (y 0 ^ 2 + y 1 ^ 2))) x =
      (ρ * Ω (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) ^ 2) • WithLp.toLp 2 ![x 0, x 1, 0] := by
  have hr : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (Ne.symm hs)))
  have hd := hp.comp_hasFDerivAt x ((square_hasFDerivAt x).sqrt hs)
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) =>
      p (Real.sqrt (y 0 ^ 2 + y 1 ^ 2)))
      ((ρ * Ω (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) ^ 2) • WithLp.toLp 2 ![x 0, x 1, 0]) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hd using 1
    · rfl
    · ext y
      simp [PiLp.inner_apply, Fin.sum_univ_succ, EuclideanSpace.proj, RCLike.inner_apply]
      field_simp
  exact hg.gradient

private lemma velocity_second {q : ℝ → ℝ}
    (x e : EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    (hq : ContDiffAt ℝ 2 q (x 0 ^ 2 + x 1 ^ 2)) :
    (fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
      q (y 0 ^ 2 + y 1 ^ 2) • spin y)) x e e) i =
      deriv (deriv q) (x 0 ^ 2 + x 1 ^ 2) *
          (2 * x 0 * e 0 + 2 * x 1 * e 1) ^ 2 * (spin x) i +
        deriv q (x 0 ^ 2 + x 1 ^ 2) * (2 * e 0 ^ 2 + 2 * e 1 ^ 2) * (spin x) i +
        2 * deriv q (x 0 ^ 2 + x 1 ^ 2) *
          (2 * x 0 * e 0 + 2 * x 1 * e 1) * (spin e) i := by
  let v := fun y : EuclideanSpace ℝ (Fin 3) => q (y 0 ^ 2 + y 1 ^ 2) • spin y
  have hqc := (hq.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt x
    (square_hasFDerivAt x)
  have hqd := ((hq.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    |>.comp_hasFDerivAt x (square_hasFDerivAt x)
  have hl := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt (x := x)).mul_const
    (2 * e 0) |>.add
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt (x := x)).mul_const (2 * e 1))
  have hw := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt (x := spin x)).comp x
    (spin.hasFDerivAt (x := x))
  have hg := (hqc.mul_const ((spin e) i)).add ((hqd.mul hl).mul hw)
  simp only [Pi.add_def, Pi.mul_def, Function.comp_def, EuclideanSpace.proj,
    PiLp.proj_apply] at hg
  have hlocal := Filter.Tendsto.eventually (square_hasFDerivAt x).continuousAt
    (hq.eventually (by norm_num))
  have heq : (fun y : EuclideanSpace ℝ (Fin 3) => (fderiv ℝ v y e) i) =ᶠ[nhds x]
      (fun y => q (y 0 ^ 2 + y 1 ^ 2) * (spin e) i +
        deriv q (y 0 ^ 2 + y 1 ^ 2) * (y 0 * (2 * e 0) + y 1 * (2 * e 1)) * (spin y) i) := by
    filter_upwards [hlocal] with y hy
    rw [(velocity_hasFDerivAt y (hy.differentiableAt (by norm_num)).hasDerivAt).fderiv]
    simp [spin_apply, EuclideanSpace.proj]; ring_nf; simp
  have hsmooth : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 3) => y 0 ^ 2 + y 1 ^ 2) x := by fun_prop
  have hv : ContDiffAt ℝ 2 v x := by
    simpa only [v, Function.comp_def] using!
      (hq.comp x hsmooth).smul spin.contDiff.contDiffAt
  have hvd := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (fderiv ℝ v y e) i) x e =
      (fderiv ℝ (fderiv ℝ v) x e e) i := by
    have hd := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt).comp x
      (hvd.hasFDerivAt.clm_apply (hasFDerivAt_const e x))
    simpa [EuclideanSpace.proj] using!
      congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L e) hd.fderiv
  rw [← hdf, heq.fderiv_eq]
  rw [hg.fderiv]
  simp [spin_apply]
  ring

private lemma velocity_laplacian {q : ℝ → ℝ}
    (x : EuclideanSpace ℝ (Fin 3)) (hq : ContDiffAt ℝ 2 q (x 0 ^ 2 + x 1 ^ 2)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) =>
      q (y 0 ^ 2 + y 1 ^ 2) • spin y) x =
      (4 * (x 0 ^ 2 + x 1 ^ 2) * deriv (deriv q) (x 0 ^ 2 + x 1 ^ 2) +
        8 * deriv q (x 0 ^ 2 + x 1 ^ 2)) • spin x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  ext i
  simp only [Fin.sum_univ_succ, PiLp.add_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp_rw [velocity_second x _ i hq]
  fin_cases i <;> simp [spin_apply] <;> ring

private lemma square_profile_hasDerivAt {A B s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s : ℝ => -A / (2 * s) + B) (A / (2 * s ^ 2)) s := by
  have hd := ((hasDerivAt_const s (-A)).div ((hasDerivAt_id s).const_mul 2)
    (mul_ne_zero (by norm_num) hs)).add_const B
  have heq : (0 * (2 * s) - -A * (2 * 1)) / (2 * s) ^ 2 = A / (2 * s ^ 2) := by
    field_simp
    ring
  simpa only [Pi.div_apply, id_eq, heq] using! hd

private lemma square_profile_deriv_two {A B s : ℝ} (hs : s ≠ 0) :
    deriv (deriv (fun s : ℝ => -A / (2 * s) + B)) s = -A / s ^ 3 := by
  have hn : ∀ᶠ t : ℝ in nhds s, t ≠ 0 := eventually_ne_nhds hs
  have heq : deriv (fun s : ℝ => -A / (2 * s) + B) =ᶠ[nhds s]
      (fun t => A / (2 * t ^ 2)) := by
    filter_upwards [hn] with t ht
    exact (square_profile_hasDerivAt ht).deriv
  rw [heq.deriv_eq]
  have hd : HasDerivAt (fun t : ℝ => A / (2 * t ^ 2)) (-A / s ^ 3) s := by
    simpa only [neg_neg, add_zero] using profile_hasDerivAt (A := -A) (B := 0) hs
  exact hd.deriv

private noncomputable def circle (r t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos t • WithLp.toLp 2 ![r, 0, 0] + Real.sin t • WithLp.toLp 2 ![0, r, 0]

private lemma circle_hasDerivAt (r t : ℝ) : HasDerivAt (circle r) (spin (circle r t)) t := by
  have hd := (Real.hasDerivAt_cos t).smul_const (WithLp.toLp 2 ![r, 0, 0]) |>.add
    ((Real.hasDerivAt_sin t).smul_const (WithLp.toLp 2 ![0, r, 0]))
  have heq : (-Real.sin t) • WithLp.toLp 2 ![r, 0, 0] +
      Real.cos t • WithLp.toLp 2 ![0, r, 0] = spin (circle r t) := by
    ext i
    fin_cases i <;> simp [circle, spin_apply]
  simpa only [Pi.add_def, Pi.smul_def, heq] using! hd

private lemma circle_square (r t : ℝ) :
    circle r t 0 ^ 2 + circle r t 1 ^ 2 = r ^ 2 := by
  have ht := congrArg (fun s : ℝ => r ^ 2 * s) (Real.cos_sq_add_sin_sq t)
  simp [circle]
  nlinarith

private lemma rotational_ode {a b η ρ : ℝ} {Ω : ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin 3) → ℝ} (ha : 0 < a) (hη : 0 < η)
    (hΩ : ContDiffOn ℝ 2 Ω (Icc a b))
    (hP : DifferentiableOn ℝ P {x | a < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ∧
      Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < b})
    (hv : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 3) | a < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ∧
        Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < b},
      ρ • fderiv ℝ (fun y => Ω (Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) •
          WithLp.toLp 2 ![-y 1, y 0, 0]) x
        (Ω (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) • WithLp.toLp 2 ![-x 1, x 0, 0]) =
      -gradient P x + η • Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) =>
        Ω (Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • WithLp.toLp 2 ![-y 1, y 0, 0]) x)
    (r : ℝ) (hr : r ∈ Ioo a b) :
    r ^ 2 * deriv (deriv (Ω ∘ Real.sqrt)) (r ^ 2) +
      2 * deriv (Ω ∘ Real.sqrt) (r ^ 2) = 0 := by
  let q : ℝ → ℝ := Ω ∘ Real.sqrt
  have hrpos := ha.trans hr.1
  have hr0 := ne_of_gt hrpos
  have hΩr : ContDiffAt ℝ 2 Ω (Real.sqrt (r ^ 2)) := by
    simpa only [Real.sqrt_sq hrpos.le] using hΩ.contDiffAt (Icc_mem_nhds hr.1 hr.2)
  have hq : ContDiffAt ℝ 2 q (r ^ 2) :=
    hΩr.comp (r ^ 2) (Real.contDiffAt_sqrt (pow_ne_zero 2 hr0))
  have hD : IsOpen {x : EuclideanSpace ℝ (Fin 3) |
      a < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ∧ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < b} :=
    isOpen_Ioo.preimage (by fun_prop)
  have heqv : (fun y : EuclideanSpace ℝ (Fin 3) =>
      Ω (Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • WithLp.toLp 2 ![-y 1, y 0, 0]) =
      (fun y => q (y 0 ^ 2 + y 1 ^ 2) • spin y) := by
    funext y
    rw [spin_apply]
    rfl
  have hder (t : ℝ) : HasDerivAt (P ∘ circle r)
      (η * (4 * r ^ 2 * deriv (deriv q) (r ^ 2) + 8 * deriv q (r ^ 2)) * r ^ 2) t := by
    let x := circle r t
    have hs : x 0 ^ 2 + x 1 ^ 2 = r ^ 2 := circle_square r t
    have hx : x ∈ {x : EuclideanSpace ℝ (Fin 3) |
        a < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ∧ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < b} := by
      change a < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ∧ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < b
      rw [hs, Real.sqrt_sq hrpos.le]
      exact hr
    have hqx : ContDiffAt ℝ 2 q (x 0 ^ 2 + x 1 ^ 2) := by rw [hs]; exact hq
    have hm := hv x hx
    rw [heqv, congrFun heqv x,
      velocity_convection x (hqx.differentiableAt (by norm_num)).hasDerivAt,
      velocity_laplacian x hqx, hs] at hm
    have hrad : inner ℝ (WithLp.toLp 2 ![x 0, x 1, 0]) (spin x) = 0 := by
      simp [spin_apply, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
      ring
    have hspin : inner ℝ (spin x) (spin x) = r ^ 2 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      simp [spin_apply, Fin.sum_univ_succ]
      nlinarith
    have hinner := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => inner ℝ z (spin x)) hm
    simp only [inner_add_left, inner_neg_left, real_inner_smul_left, hrad, hspin,
      inner_gradient_left, mul_zero] at hinner
    have hval : fderiv ℝ P x (spin x) =
        η * (4 * r ^ 2 * deriv (deriv q) (r ^ 2) + 8 * deriv q (r ^ 2)) * r ^ 2 := by
      linarith
    have hd : HasDerivAt (P ∘ circle r) (fderiv ℝ P x (spin x)) t :=
      (hP.hasFDerivAt (hD.mem_nhds hx)).comp_hasDerivAt t (circle_hasDerivAt r t)
    simpa only [hval] using hd
  have hboundary : (P ∘ circle r) 0 = (P ∘ circle r) (2 * Real.pi) := by
    simp [circle]
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_zero (mul_pos (by norm_num) Real.pi_pos)
    (fun t _ => (hder t).continuousAt.continuousWithinAt) hboundary (fun t _ => hder t)
  have hz : 4 * r ^ 2 * deriv (deriv q) (r ^ 2) + 8 * deriv q (r ^ 2) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (pow_ne_zero 2 hr0))).resolve_left
      (ne_of_gt hη)
  change r ^ 2 * deriv (deriv q) (r ^ 2) + 2 * deriv q (r ^ 2) = 0
  linarith

private lemma profile_unique_from_ode {α β : ℝ} {q q₀ : ℝ → ℝ}
    (hα : 0 < α) (hαβ : α < β)
    (hq : ContDiffOn ℝ 2 q (Icc α β)) (hq₀ : ContDiffOn ℝ 2 q₀ (Icc α β))
    (haeq : q α = q₀ α) (hbeq : q β = q₀ β)
    (hode : ∀ s ∈ Ioo α β, s * deriv (deriv q) s + 2 * deriv q s = 0)
    (hode₀ : ∀ s ∈ Ioo α β, s * deriv (deriv q₀) s + 2 * deriv q₀ s = 0) :
    EqOn q q₀ (Icc α β) := by
  have hdiff (s : ℝ) (hs : s ∈ Ioo α β) :=
    (hq.contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by norm_num)
  have hdiff₀ (s : ℝ) (hs : s ∈ Ioo α β) :=
    (hq₀.contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by norm_num)
  obtain ⟨c, hc, hczero⟩ := exists_hasDerivAt_eq_zero hαβ
    (hq.continuousOn.sub hq₀.continuousOn)
    (by simp [haeq, hbeq]) (fun s hs => (hdiff s hs).hasDerivAt.sub (hdiff₀ s hs).hasDerivAt)
  let flux : ℝ → ℝ := fun s => s ^ 2 * (deriv q s - deriv q₀ s)
  have hflux (s : ℝ) (hs : s ∈ Ioo α β) : HasDerivAt flux 0 s := by
    have hdq := ((hq.contDiffAt (Icc_mem_nhds hs.1 hs.2)).derivWithin
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hdq₀ := ((hq₀.contDiffAt (Icc_mem_nhds hs.1 hs.2)).derivWithin
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd := (hasDerivAt_pow 2 s).mul (hdq.hasDerivAt.sub hdq₀.hasDerivAt)
    have hz : (2 * s) * (deriv q s - deriv q₀ s) +
        s ^ 2 * (deriv (deriv q) s - deriv (deriv q₀) s) = 0 := by
      have h := congrArg (fun z : ℝ => s * z) (hode s hs)
      have h₀ := congrArg (fun z : ℝ => s * z) (hode₀ s hs)
      nlinarith
    simpa only [flux, Pi.mul_def, Pi.sub_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, hz]
      using! hd
  have heqderiv (s : ℝ) (hs : s ∈ Ioo α β) : deriv q s = deriv q₀ s := by
    have heq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hflux s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hflux s hs).deriv) hs hc
    have hz : flux s = 0 := by simpa [flux, hczero] using heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (pow_ne_zero 2 (ne_of_gt (hα.trans hs.1))))
  intro s hs
  rcases eq_or_lt_of_le hs.1 with heq | hlt
  · simpa only [← heq] using haeq
  · have hcont : ContinuousOn (q - q₀) (Icc α s) :=
      (hq.continuousOn.sub hq₀.continuousOn).mono
        (fun t ht => ⟨ht.1, ht.2.trans hs.2⟩)
    have hd (t : ℝ) (ht : t ∈ Ioo α s) : HasDerivAt (q - q₀) 0 t := by
      have ht' : t ∈ Ioo α β := ⟨ht.1, ht.2.trans_le hs.2⟩
      simpa only [heqderiv t ht', sub_self] using
        (hdiff t ht').hasDerivAt.sub (hdiff₀ t ht').hasDerivAt
    obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope (q - q₀) (fun _ => 0) hlt hcont hd
    have hz : (q s - q₀ s) / (s - α) = 0 := by simpa [haeq] using ht.symm
    exact sub_eq_zero.mp ((div_eq_zero_iff).mp hz |>.resolve_right
      (sub_ne_zero.mpr (ne_of_gt hlt)))

/-- For `0 < a < b`, real cylinder angular velocities `ωa`, `ωb`, viscosity `η > 0`, and density
`ρ > 0`, the angular velocity `omega r = -A / (2 * r ^ 2) + B`, with
`A = 2 * a ^ 2 * b ^ 2 / (b ^ 2 - a ^ 2) * (ωb - ωa)` and
`B = (b ^ 2 * ωb - a ^ 2 * ωa) / (b ^ 2 - a ^ 2)`, is smooth on `[a, b]` and satisfies no slip.
On the open annulus in Euclidean three-space, its velocity is `omega r • (-y, x, 0)`. For every
radial pressure with derivative `ρ * r * omega r ^ 2`, velocity and pressure are smooth and solve
`ρ • (v · ∇)v = -∇p + η • Δv` and `∇ · v = 0`, with no body force.

The profile is unique on `[a, b]` among `C²` rotational profiles with the same boundary values
solving these steady equations with a differentiable pressure field. The convective derivative
is `fderiv ℝ v x (v x)`; divergence is the sum of the three diagonal coordinate derivatives.
Smoothness and the equations are asserted only on the annulus, excluding the singular axis.

For any axial length `l`, the torque exerted by the outer fluid on the inner fluid is
`2 * π * η * l * r ^ 3 * omega' r =
4 * π * η * l * a ^ 2 * b ^ 2 / (b ^ 2 - a ^ 2) * (ωb - ωa)` at every `r ∈ [a, b]`.
Endpoint derivatives are taken within `[a, b]`. Equal cylinder angular velocities give rigid
rotation and zero transmitted torque. The discussion of Taylor vortex bands is physical context;
no quantitative stability threshold is asserted.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books (2010), Sections 41-1 and 41-6, Eqs. (41.1)–(41.11),
https://www.feynmanlectures.caltech.edu/II_41.html. -/
public theorem circular_couette_flow {a b ωa ωb η ρ : ℝ}
    (ha : 0 < a) (hab : a < b) (hη : 0 < η) (hρ : 0 < ρ) :
    let A : ℝ := 2 * a ^ 2 * b ^ 2 / (b ^ 2 - a ^ 2) * (ωb - ωa)
    let B : ℝ := (b ^ 2 * ωb - a ^ 2 * ωa) / (b ^ 2 - a ^ 2)
    let omega : ℝ → ℝ := fun r => -A / (2 * r ^ 2) + B
    let radius : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    let D : Set (EuclideanSpace ℝ (Fin 3)) := {x | a < radius x ∧ radius x < b}
    let velocity : (ℝ → ℝ) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun Ω x =>
      Ω (radius x) • (WithLp.toLp 2 ![-x 1, x 0, 0])
    let Steady : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
        (EuclideanSpace ℝ (Fin 3) → ℝ) → Prop := fun v P =>
      ContDiffOn ℝ 2 v D ∧ DifferentiableOn ℝ P D ∧
        ∀ x ∈ D,
          ρ • fderiv ℝ v x (v x) = -gradient P x + η • Laplacian.laplacian v x ∧
            (∑ i : Fin 3, (fderiv ℝ v x (EuclideanSpace.single i 1)) i) = 0
    let torque : ℝ → ℝ → ℝ := fun l r =>
      2 * Real.pi * η * l * r ^ 3 * derivWithin omega (Icc a b) r
    ContDiffOn ℝ ∞ omega (Icc a b) ∧
    omega a = ωa ∧ omega b = ωb ∧
    (∀ p : ℝ → ℝ, (∀ r ∈ Ioo a b, HasDerivAt p (ρ * r * omega r ^ 2) r) →
      ContDiffOn ℝ ∞ (velocity omega) D ∧ ContDiffOn ℝ ∞ (p ∘ radius) D ∧
        Steady (velocity omega) (p ∘ radius)) ∧
    (∀ (Ω : ℝ → ℝ) (P : EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiffOn ℝ 2 Ω (Icc a b) → Ω a = ωa → Ω b = ωb →
        Steady (velocity Ω) P → EqOn Ω omega (Icc a b)) ∧
    (∀ (l : ℝ) (r : ℝ), r ∈ Icc a b →
      torque l r = 4 * Real.pi * η * l * a ^ 2 * b ^ 2 / (b ^ 2 - a ^ 2) * (ωb - ωa)) ∧
    (ωa = ωb → EqOn omega (fun _ => ωa) (Icc a b) ∧
      ∀ (l : ℝ) (r : ℝ), r ∈ Icc a b → torque l r = 0)
    := by
  dsimp only
  let A : ℝ := 2 * a ^ 2 * b ^ 2 / (b ^ 2 - a ^ 2) * (ωb - ωa)
  let B : ℝ := (b ^ 2 * ωb - a ^ 2 * ωa) / (b ^ 2 - a ^ 2)
  let omega : ℝ → ℝ := fun r => -A / (2 * r ^ 2) + B
  have hb : 0 < b := ha.trans hab
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hden : b ^ 2 - a ^ 2 ≠ 0 := by
    nlinarith
  have htorque (l r : ℝ) (hr : r ∈ Icc a b) :
      2 * Real.pi * η * l * r ^ 3 * derivWithin omega (Icc a b) r =
        4 * Real.pi * η * l * a ^ 2 * b ^ 2 / (b ^ 2 - a ^ 2) * (ωb - ωa) := by
    apply mul_left_cancel₀ (ne_of_gt hρ)
    have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hr.1)
    rw [(profile_hasDerivAt hr0).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hab) r hr)]
    dsimp [A]
    field_simp
    ring
  refine ⟨profile_smooth ha, ?_, ?_, ?_, ?_, htorque, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · intro p hp
    refine ⟨velocity_smooth ha (profile_smooth ha), pressure_smooth ha hp, ?_⟩
    refine ⟨(velocity_smooth ha (profile_smooth ha)).of_le (by norm_num),
      (pressure_smooth ha hp).differentiableOn (by norm_num), ?_⟩
    intro x hx
    let q : ℝ → ℝ := fun s => -A / (2 * s) + B
    have hs : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
      intro hz
      have hpos := ha.trans hx.1
      exact (ne_of_gt hpos) (by simp [hz])
    have heqv : (fun y : EuclideanSpace ℝ (Fin 3) =>
        omega (Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • WithLp.toLp 2 ![-y 1, y 0, 0]) =
        (fun y => q (y 0 ^ 2 + y 1 ^ 2) • spin y) := by
      funext y
      rw [spin_apply]
      dsimp [omega, q]
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have heqvx := congrFun heqv x
    have homega : omega (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) = q (x 0 ^ 2 + x 1 ^ 2) := by
      dsimp [omega, q]
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hqs : ContDiffAt ℝ 2 q (x 0 ^ 2 + x 1 ^ 2) :=
      (contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
        (mul_ne_zero (by norm_num) hs)).add contDiffAt_const
    have hq' : HasDerivAt q (A / (2 * (x 0 ^ 2 + x 1 ^ 2) ^ 2)) (x 0 ^ 2 + x 1 ^ 2) :=
      square_profile_hasDerivAt hs
    have hlap : Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) =>
        q (y 0 ^ 2 + y 1 ^ 2) • spin y) x = 0 := by
      rw [velocity_laplacian x hqs, hq'.deriv, square_profile_deriv_two hs]
      have hc : 4 * (x 0 ^ 2 + x 1 ^ 2) * (-A / (x 0 ^ 2 + x 1 ^ 2) ^ 3) +
          8 * (A / (2 * (x 0 ^ 2 + x 1 ^ 2) ^ 2)) = 0 := by
        field_simp
        ring
      rw [hc, zero_smul]
    have hg := radial_pressure_gradient (Ω := omega) x hs
      (hp (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) hx)
    constructor
    · simp only [Function.comp_def]
      rw [heqv, heqvx, velocity_convection x hq', hlap, hg, homega]
      simp [smul_smul]
    · rw [heqv]
      exact velocity_divergence x hq'
  · intro Ω P hΩ hΩa hΩb hsteady
    let q : ℝ → ℝ := Ω ∘ Real.sqrt
    let q₀ : ℝ → ℝ := fun s => -A / (2 * s) + B
    have hsq : 0 < a ^ 2 := pow_pos ha 2
    have hsab : a ^ 2 < b ^ 2 := by nlinarith
    have hsqrt : ContDiffOn ℝ 2 Real.sqrt (Icc (a ^ 2) (b ^ 2)) :=
      contDiffOn_id.sqrt (fun s hs => ne_of_gt (lt_of_lt_of_le hsq hs.1))
    have hq : ContDiffOn ℝ 2 q (Icc (a ^ 2) (b ^ 2)) :=
      hΩ.comp hsqrt (fun s hs =>
        ⟨by simpa only [Real.sqrt_sq ha.le] using Real.sqrt_le_sqrt hs.1,
         by simpa only [Real.sqrt_sq hb.le] using Real.sqrt_le_sqrt hs.2⟩)
    have hq₀ : ContDiffOn ℝ 2 q₀ (Icc (a ^ 2) (b ^ 2)) :=
      (contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id)
        (fun (s : ℝ) (hs : s ∈ Icc (a ^ 2) (b ^ 2)) =>
          mul_ne_zero (by norm_num) (ne_of_gt (lt_of_lt_of_le hsq hs.1)))).add
          contDiffOn_const
    have hq₀a : q₀ (a ^ 2) = ωa := by dsimp [q₀, A, B]; field_simp; ring
    have hq₀b : q₀ (b ^ 2) = ωb := by dsimp [q₀, A, B]; field_simp; ring
    have hqa : q (a ^ 2) = q₀ (a ^ 2) := by
      simpa only [q, Function.comp_def, Real.sqrt_sq ha.le, hΩa] using hq₀a.symm
    have hqb : q (b ^ 2) = q₀ (b ^ 2) := by
      simpa only [q, Function.comp_def, Real.sqrt_sq hb.le, hΩb] using hq₀b.symm
    have hode (s : ℝ) (hs : s ∈ Ioo (a ^ 2) (b ^ 2)) :
        s * deriv (deriv q) s + 2 * deriv q s = 0 := by
      have hspos := hsq.trans hs.1
      have hr : Real.sqrt s ∈ Ioo a b :=
        ⟨by simpa only [Real.sqrt_sq ha.le] using Real.sqrt_lt_sqrt (sq_nonneg a) hs.1,
         by simpa only [Real.sqrt_sq hb.le] using Real.sqrt_lt_sqrt hspos.le hs.2⟩
      have ht := rotational_ode ha hη hΩ hsteady.2.1 (fun x hx => (hsteady.2.2 x hx).1)
        (Real.sqrt s) hr
      simpa only [Real.sq_sqrt hspos.le] using ht
    have hode₀ (s : ℝ) (hs : s ∈ Ioo (a ^ 2) (b ^ 2)) :
        s * deriv (deriv q₀) s + 2 * deriv q₀ s = 0 := by
      have hs0 : s ≠ 0 := ne_of_gt (hsq.trans hs.1)
      rw [square_profile_deriv_two hs0, (square_profile_hasDerivAt hs0).deriv]
      field_simp
      ring
    have heq := profile_unique_from_ode hsq hsab hq hq₀ hqa hqb hode hode₀
    intro r hr
    have hrpos := lt_of_lt_of_le ha hr.1
    have hrsq : r ^ 2 ∈ Icc (a ^ 2) (b ^ 2) := by
      constructor <;> nlinarith [hr.1, hr.2]
    simpa only [q, q₀, Function.comp_def, Real.sqrt_sq hrpos.le] using heq hrsq
  · intro heq
    constructor
    · intro r hr
      dsimp [A, B]
      rw [heq]
      field_simp
      ring
    · intro l r hr
      rw [htorque l r hr, heq]
      simp

end MathlibExt.Physics
