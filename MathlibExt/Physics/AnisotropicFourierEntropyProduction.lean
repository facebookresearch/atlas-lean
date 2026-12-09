/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Star.Real

public section

/-!
# Anisotropic Fourier conduction and nonnegative entropy production

## Main results

`anisotropic_fourier_entropy_production` gives the entropy flux and supply,
converts local energy conservation under Fourier's law to the anisotropic heat equation, and
computes the thermal entropy production. On an open solid with positive density, specific heat
capacity and temperature, spatially differentiable temperature and heat flux, and time
differentiable temperature, it characterizes nonnegative production for every gradient by
positive semidefiniteness of the symmetric conductivity part, and by nonnegative conductivity
in the isotropic case. The conductivity need not be symmetric or differentiable.

Sources: J. Fourier, *Théorie analytique de la chaleur* (Firmin Didot, 1822), English translation
by A. Freeman (Cambridge University Press, 1878); S. R. de Groot and P. Mazur,
*Non-Equilibrium Thermodynamics* (North-Holland, 1962; Dover, 1984), Chapter IV, Section 2;
L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, second edition (Pergamon Press, 1987),
Section 49, https://doi.org/10.1016/C2013-0-03799-1.
-/

open scoped Topology

namespace MathlibExt.Physics


private lemma quadratic_coordinates (A : Matrix (Fin 3) (Fin 3) ℝ)
    (g : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ g (Matrix.toEuclideanLin A g) = g.ofLp ⬝ᵥ A.mulVec g.ofLp := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, star_trivial]
  exact dotProduct_comm _ _

private lemma symmetric_quadratic (A : Matrix (Fin 3) (Fin 3) ℝ)
    (g : Fin 3 → ℝ) :
    g ⬝ᵥ ((1 / 2 : ℝ) • (A + A.transpose)).mulVec g = g ⬝ᵥ A.mulVec g := by
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    Matrix.dotProduct_transpose_mulVec]
  ring

private lemma production_criterion (A : Matrix (Fin 3) (Fin 3) ℝ)
    (θ : ℝ) (hθ : 0 < θ) :
    (∀ g : EuclideanSpace ℝ (Fin 3), 0 ≤ inner ℝ g (Matrix.toEuclideanLin A g) / θ ^ 2) ↔
      ((1 / 2 : ℝ) • (A + A.transpose)).PosSemidef := by
  have hsq : 0 < θ ^ 2 := sq_pos_of_pos hθ
  have hsym : ((1 / 2 : ℝ) • (A + A.transpose)).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose, Matrix.transpose_apply, add_comm]
    ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [hsym, true_and, star_trivial, symmetric_quadratic]
  constructor
  · intro h g
    have hg := h (WithLp.toLp 2 g)
    rw [quadratic_coordinates] at hg
    simpa only [zero_mul] using (le_div_iff₀ hsq).mp hg
  · intro h g
    rw [quadratic_coordinates]
    exact div_nonneg (h g.ofLp) hsq.le

private lemma isotropic_criterion (A : Matrix (Fin 3) (Fin 3) ℝ)
    (θ : ℝ) (hθ : 0 < θ) (k : ℝ) (hA : A = k • 1) :
    (∀ g : EuclideanSpace ℝ (Fin 3), 0 ≤ inner ℝ g (Matrix.toEuclideanLin A g) / θ ^ 2) ↔
      0 ≤ k := by
  rw [production_criterion A θ hθ, hA]
  have heq : (1 / 2 : ℝ) • (k • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (k • (1 : Matrix (Fin 3) (Fin 3) ℝ)).transpose) = Matrix.diagonal (fun _ => k) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [heq, Matrix.posSemidef_diagonal_iff]
  exact ⟨fun h => h 0, fun h _ => h⟩

private lemma reciprocal_inner (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) :
    inner ℝ v (gradient (fun y => 1 / f y) x) =
      -(inner ℝ v (gradient f x)) / (f x) ^ 2 := by
  have hd := (hasDerivAt_inv hx).comp_hasFDerivAt x hf.hasFDerivAt
  have heq : fderiv ℝ (fun y => 1 / f y) x = -((f x) ^ 2)⁻¹ • fderiv ℝ f x := by
    simpa only [one_div, Function.comp_def] using hd.fderiv
  rw [inner_gradient_right, heq, inner_gradient_right]
  simp [div_eq_mul_inv, mul_comm]

/-- On an open rigid solid in three-dimensional Euclidean space, let density, specific heat
capacity and temperature be positive, and let the real conductivity matrix depend on position.
Assume Fourier's constitutive law `q = -K ∇T`. Local energy conservation then gives
`ρ cᵥ ∂ₜT = div(K ∇T) + qdot`. The entropy flux is `q/T`, the entropy supply is `qdot/T`, and
conduction produces `σₛ = q · ∇(1/T) = -(q · ∇T)/T² = (∇T)ᵀK∇T/T²`.
At each position and time this quadratic production is nonnegative for every vector representing
an arbitrary temperature gradient if and only if `(K + Kᵀ)/2` is positive semidefinite.
For `K = k I₃` the criterion is exactly `k ≥ 0`; no symmetry assumption is made on `K`.

Spatial differentiability of temperature and heat flux, and time differentiability of
temperature, are the classical regularity conditions needed for these local identities.
Divergence is written as the trace of the spatial Fréchet derivative. All field conditions and
conclusions are restricted to the open solid; time ranges over the real numbers.

Sources: J. Fourier, *Théorie analytique de la chaleur* (Firmin Didot, 1822), English translation
by A. Freeman (Cambridge University Press, 1878); S. R. de Groot and P. Mazur,
*Non-Equilibrium Thermodynamics* (North-Holland, 1962; Dover, 1984), Chapter IV, Section 2;
L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, second edition (Pergamon Press, 1987),
Section 49, https://doi.org/10.1016/C2013-0-03799-1. -/
public theorem anisotropic_fourier_entropy_production
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (hΩ : IsOpen Ω)
    (ρ cᵥ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T qdot : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (K : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (q : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (hρ : ∀ x ∈ Ω, 0 < ρ x) (hcᵥ : ∀ x ∈ Ω, 0 < cᵥ x)
    (hT : ∀ x ∈ Ω, ∀ t, 0 < T x t)
    (hT_space : ∀ t, DifferentiableOn ℝ (fun x => T x t) Ω)
    (hT_time : ∀ x ∈ Ω, Differentiable ℝ (T x))
    (hq_space : ∀ t, DifferentiableOn ℝ (fun x => q x t) Ω)
    (hFourier : ∀ x ∈ Ω, ∀ t,
      q x t = -Matrix.toEuclideanLin (K x) (gradient (fun y => T y t) x)) :
    let div : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
        EuclideanSpace ℝ (Fin 3) → ℝ := fun f x =>
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (fderiv ℝ f x).toLinearMap
    let Jₛ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun x t => (T x t)⁻¹ • q x t
    let rₛ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t => qdot x t / T x t
    let σₛ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t =>
      inner ℝ (q x t) (gradient (fun y => 1 / T y t) x)
    ∀ x ∈ Ω, ∀ t,
      Jₛ x t = (1 / T x t) • q x t ∧
      rₛ x t = qdot x t / T x t ∧
      (ρ x * cᵥ x * deriv (T x) t + div (fun y => q y t) x = qdot x t →
        ρ x * cᵥ x * deriv (T x) t =
          div (fun y => Matrix.toEuclideanLin (K y) (gradient (fun z => T z t) y)) x +
            qdot x t) ∧
      σₛ x t = -(inner ℝ (q x t) (gradient (fun y => T y t) x)) / (T x t) ^ 2 ∧
      σₛ x t = inner ℝ (gradient (fun y => T y t) x)
        (Matrix.toEuclideanLin (K x) (gradient (fun y => T y t) x)) / (T x t) ^ 2 ∧
      ((∀ g : EuclideanSpace ℝ (Fin 3),
          0 ≤ inner ℝ g (Matrix.toEuclideanLin (K x) g) / (T x t) ^ 2) ↔
        ((1 / 2 : ℝ) • (K x + (K x).transpose)).PosSemidef) ∧
      (∀ k : ℝ, K x = k • (1 : Matrix (Fin 3) (Fin 3) ℝ) →
        ((∀ g : EuclideanSpace ℝ (Fin 3),
          0 ≤ inner ℝ g (Matrix.toEuclideanLin (K x) g) / (T x t) ^ 2) ↔ 0 ≤ k)) := by
  dsimp only
  intro x hx t
  have _ := hρ x hx
  have _ := hcᵥ x hx
  have _ := hT_time x hx
  have _ := hq_space t
  have hσ := reciprocal_inner (fun y => T y t) x (q x t)
    ((hT_space t).differentiableAt (hΩ.mem_nhds hx)) (ne_of_gt (hT x hx t))
  refine ⟨by simp only [one_div], rfl, ?_, hσ, ?_,
    production_criterion (K x) (T x t) (hT x hx t),
    fun k hk => isotropic_criterion (K x) (T x t) (hT x hx t) k hk⟩
  · intro hbalance
    have heq : (fun y => q y t) =ᶠ[𝓝 x]
        (fun y => -Matrix.toEuclideanLin (K y) (gradient (fun z => T z t) y)) :=
      Filter.Eventually.mono (hΩ.mem_nhds hx) (fun y hy => hFourier y hy t)
    have hdiv :
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (fderiv ℝ (fun y => q y t) x).toLinearMap =
        -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (fderiv ℝ (fun y => Matrix.toEuclideanLin (K y)
            (gradient (fun z => T z t) y)) x).toLinearMap := by
      rw [heq.fderiv_eq, fderiv_fun_neg]
      simp
    rw [hdiv] at hbalance
    linarith
  · rw [hσ, hFourier x hx t, inner_neg_left, neg_neg, real_inner_comm]

end MathlibExt.Physics
