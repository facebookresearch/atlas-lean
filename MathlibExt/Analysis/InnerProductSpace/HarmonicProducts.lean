/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Products of harmonic functions

The Laplacian of a product of $C^2$ real functions is
$\Delta(uv)=u\,\Delta v+v\,\Delta u+2\langle\nabla u,\nabla v\rangle$, by the product rule applied
twice in an orthonormal basis. Hence the product of two harmonic functions on an open set is
harmonic exactly when their gradients are orthogonal there; with $u=v=h$, a function $h$ such that
$h$ and $h^2$ are harmonic on a connected open set has zero gradient, so it is constant.
-/

public section

open InnerProductSpace Filter Topology Laplacian

namespace HarmonicProducts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Laplacian of a product.** If $u,v:E\to\mathbb R$ are $C^2$ near $x$, then
$\Delta(uv)(x)=u(x)\,\Delta v(x)+v(x)\,\Delta u(x)+2\langle\nabla u(x),\nabla v(x)\rangle$.

Source: proved here. -/
theorem laplacian_mul {u v : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    Δ (fun y ↦ u y * v y) x =
      u x * Δ v x + v x * Δ u x + 2 * inner ℝ (gradient u x) (gradient v x) := by
  set b := stdOrthonormalBasis ℝ E
  have hdu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hdv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y :=
    (hv.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hDu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDv : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hux := hdu.self_of_nhds
  have hvx := hdv.self_of_nhds
  -- the second derivative of the product
  have hD2 : fderiv ℝ (fderiv ℝ fun y ↦ u y * v y) x =
      (u x • fderiv ℝ (fderiv ℝ v) x + (fderiv ℝ u x).smulRight (fderiv ℝ v x)) +
        (v x • fderiv ℝ (fderiv ℝ u) x + (fderiv ℝ v x).smulRight (fderiv ℝ u x)) := by
    have hev : (fderiv ℝ fun y ↦ u y * v y) =ᶠ[𝓝 x]
        fun y ↦ u y • fderiv ℝ v y + v y • fderiv ℝ u y :=
      (hdu.and hdv).mono fun y hy ↦ fderiv_fun_mul hy.1 hy.2
    rw [hev.fderiv_eq, fderiv_fun_add (f := fun y ↦ u y • fderiv ℝ v y)
      (g := fun y ↦ v y • fderiv ℝ u y) (hux.smul hDv) (hvx.smul hDu), fderiv_fun_smul hux hDv,
      fderiv_fun_smul hvx hDu]
  have hlap : ∀ f : E → ℝ, Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := fun f ↦ by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f b) x]
    simp [iteratedFDeriv_two_apply]
  have hinner : inner ℝ (gradient u x) (gradient v x) =
      ∑ i, fderiv ℝ u x (b i) * fderiv ℝ v x (b i) := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_left, real_inner_comm, inner_gradient_left]
  rw [hlap, hlap, hlap, hD2, hinner, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- On an open set where `h` is harmonic, its Laplacian vanishes. -/
private theorem laplacian_eq_zero {h : E → ℝ} {D : Set E} (hh : HarmonicOnNhd h D) {x : E}
    (hx : x ∈ D) : Δ h x = 0 :=
  (hh x hx).2.self_of_nhds

private theorem laplacian_mul_harmonic {u v : E → ℝ} {D : Set E} (hu : HarmonicOnNhd u D)
    (hv : HarmonicOnNhd v D) {x : E} (hx : x ∈ D) :
    Δ (fun y ↦ u y * v y) x = 2 * inner ℝ (gradient u x) (gradient v x) := by
  rw [laplacian_mul (hu x hx).1 (hv x hx).1, laplacian_eq_zero hu hx, laplacian_eq_zero hv hx]
  ring

private theorem harmonicOnNhd_mul_iff_aux {u v : E → ℝ} {D : Set E} (hD : IsOpen D)
    (hu : HarmonicOnNhd u D) (hv : HarmonicOnNhd v D) :
    HarmonicOnNhd (fun y ↦ u y * v y) D ↔ ∀ x ∈ D, inner ℝ (gradient u x) (gradient v x) = 0 := by
  constructor
  · intro h x hx
    have := laplacian_mul_harmonic hu hv hx
    rw [laplacian_eq_zero h hx] at this
    linarith
  · intro h x hx
    refine ⟨(hu x hx).1.mul (hv x hx).1, ?_⟩
    filter_upwards [hD.mem_nhds hx] with y hy
    rw [laplacian_mul_harmonic hu hv hy, h y hy, mul_zero, Pi.zero_apply]

/-- **A product of harmonic functions is harmonic iff their gradients are orthogonal.** Let $u$
and $v$ be harmonic on an open set $D\subseteq\mathbb R^n$. Then $uv$ is harmonic on $D$ if and
only if $\nabla u(x)\cdot\nabla v(x)=0$ for every $x\in D$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 22.2, p. 335, https://bass.math.uconn.edu/. The proof is derived here. -/
theorem harmonicOnNhd_mul_iff {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) (hu : HarmonicOnNhd u D)
    (hv : HarmonicOnNhd v D) :
    HarmonicOnNhd (fun y ↦ u y * v y) D ↔ ∀ x ∈ D, inner ℝ (gradient u x) (gradient v x) = 0 :=
  harmonicOnNhd_mul_iff_aux hD hu hv

/-- **A harmonic function with harmonic square is constant.** Let $D\subseteq\mathbb R^n$ be a
connected open set, and let $h$ and $h^2$ be harmonic on $D$. Then $h$ is constant on $D$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 22.3, p. 335, https://bass.math.uconn.edu/. The proof is derived here. -/
theorem eq_of_harmonicOnNhd_sq {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) (hD' : IsConnected D)
    (hh : HarmonicOnNhd h D) (hh2 : HarmonicOnNhd (fun y ↦ h y ^ 2) D)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (hy : y ∈ D) : h x = h y := by
  have hsq : HarmonicOnNhd (fun y ↦ h y * h y) D := by simpa [sq] using hh2
  have hgrad := (harmonicOnNhd_mul_iff_aux hD hh hh).mp hsq
  have hdiff : DifferentiableOn ℝ h D := fun z hz ↦
    ((hh z hz).1.differentiableAt (by norm_num)).differentiableWithinAt
  refine hD.is_const_of_fderiv_eq_zero hD'.isPreconnected hdiff (fun z hz ↦ ?_) hx hy
  have h0 : gradient h z = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]; exact hgrad z hz
  ext w
  rw [Pi.zero_apply, zero_apply, ← inner_gradient_left, h0, inner_zero_left]

end HarmonicProducts
