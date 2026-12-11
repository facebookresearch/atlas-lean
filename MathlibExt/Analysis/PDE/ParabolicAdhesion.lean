/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.KineticAdhesion
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weak parabolic moment equation

In a formal expansion of the rescaled kinetic equation in powers of `ε`, write `c₀, c₁, c₂`
for the coefficients and `u = ∫ c₀ dv`. The order-zero velocity equation fixes the stress, the
order-one equation fixes the flux of `c₁`, and the order-two mass equation supplies `∂ₜu`.
The proof eliminates both unknown moments. Testing twice in space keeps both derivatives on the
test function: even a spatially varying fiber tensor is allowed.
-/

@[expose] public section

open MeasureTheory Metric
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

namespace KineticAdhesion

private theorem integral_weighted_const {d : ℕ} (k : ℝ) (g f : E d → ℝ) :
    (∫ x, g x * (k * f x)) = k * ∫ x, g x * f x := by
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

/-- **Parabolic moment closure with myopic diffusion and non-local adhesion.**
In dimension `d > 0`, take `a > 0`, a sensing radius `r`, radial profile `F`, strength `χ` at
an interior time `t`, angular densities `q(x,·)`, and formal kinetic coefficients `c₀,c₁,c₂`
(the last two evaluated at `t`). Let `u = M(c₀,1)`, `Jᵢ = M(c₁,vᵢ)`, `Pᵢⱼ = M(c₀,vᵢvⱼ)`,
`Dᵢⱼ = ∫ θᵢθⱼ q dθ` and `B = χ Aᵣu`, with `Aᵣ` the adhesion velocity (3.16).
Assume that each angular density has integral one and zero first angular moment. Assume that
at `t` the order-zero quadratic relaxation moments vanish at every `x`, and that the next two
coefficient balances hold for every smooth compactly supported spatial test `g`:
* at order one, for each `i`, `∫ g R(c₁,vᵢ) + ∑ⱼ ∫ (∂ⱼg) Pᵢⱼ + ∫ g u Bᵢ = 0`;
* at order two, `d/dt ∫ g u = ∑ᵢ ∫ (∂ᵢg) Jᵢ + ∫ g R(c₂,1)`.
Here `R` includes both friction and turning. Then for every such test `ψ`,
`(a+1) d/dt ∫ ψu = [d/((2a+1)(d+2))] ∑ᵢⱼ ∫ (∂ⱼ∂ᵢψ) Dᵢⱼ u + ∑ᵢ ∫ (∂ᵢψ) u Bᵢ`.
The plus sign in the tested adhesion term is the weak form of `−div(uB)`. This implication of
the coefficient equations does not assert existence of an expansion or convergence to one.

Sources: A. Zhigun and M. L. Rajendran, *Modelling non-local cell-cell adhesion: a multiscale
approach*, arXiv:2308.05676v2, §3.3, (3.13)–(3.18) and Remark 3.7; weak moment derivation here. -/
theorem parabolicLimit {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 < a) (r t : ℝ)
    (F : ℝ → ℝ) (χ : E d → ℝ) (q : E d → sphere (0 : E d) 1 → ℝ)
    (c₀ : ℝ → E d → E d → ℝ) (c₁ c₂ : E d → E d → ℝ) :
    let u := fun s x => velocityMoment (c₀ s x) 1
    let J := fun (i : Fin d) x => velocityMoment (c₁ x) (fun v => v i)
    let P := fun (i j : Fin d) x => velocityMoment (c₀ t x) (fun v => v i * v j)
    let D := fun (i j : Fin d) x => angularMoment (q x) (fun v => v i * v j)
    let b := fun (i : Fin d) x => u t x * χ x * adhesionVelocity r F (u t) x i
    (∀ x, angularMoment (q x) 1 = 1) →
    (∀ x (i : Fin d), angularMoment (q x) (fun v => v i) = 0) →
    (∀ x (i j : Fin d), relaxationMoment a (q x) (c₀ t x) (fun v => v i * v j) = 0) →
    (∀ g, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ i,
      (∫ x, g x * relaxationMoment a (q x) (c₁ x) (fun v => v i)) +
        (∑ j, ∫ x, partialDeriv j g x * P i j x) + (∫ x, g x * b i x) = 0) →
    (∀ g, ContDiff ℝ ∞ g → HasCompactSupport g →
      HasDerivAt (fun s => ∫ x, g x * u s x) ((∑ i, ∫ x, partialDeriv i g x * J i x) +
        ∫ x, g x * relaxationMoment a (q x) (c₂ x) 1) t) →
    ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      HasDerivAt (fun s => (a + 1) * ∫ x, ψ x * u s x)
        ((2 * a + 1)⁻¹ * (d / ((d : ℝ) + 2)) *
          (∑ i, ∑ j, ∫ x, partialDeriv j (partialDeriv i ψ) x * (D i j x * u t x)) +
          ∑ i, ∫ x, partialDeriv i ψ x * b i x) t := by
  intro u J P D b hn hc heq hflux hmass ψ hψ hψc
  let β : ℝ := (2 * a + 1)⁻¹ * (d / ((d : ℝ) + 2))
  have hP (i j : Fin d) (x : E d) : P i j x = β * (D i j x * u t x) :=
    equilibrium_secondMoment hd ha i j (heq x i j)
  have hJ (i : Fin d) (x : E d) : relaxationMoment a (q x) (c₁ x) (fun v => v i) =
      (-(a + 1)) * J i x := by
    rw [relaxationMoment_homogeneous hd a (q x) (c₁ x) _ 1 (by intros; simp), hc]
    simp only [J, Nat.cast_one, mul_one, mul_zero, zero_mul, zero_sub]
    ring
  have hzero (x : E d) := relaxationMoment_one hd a (hn x) (c₂ x)
  have hrow (i : Fin d) :
      (a + 1) * (∫ x, partialDeriv i ψ x * J i x) =
        β * (∑ j, ∫ x, partialDeriv j (partialDeriv i ψ) x * (D i j x * u t x)) +
          ∫ x, partialDeriv i ψ x * b i x := by
    have hs : ContDiff ℝ ∞ (partialDeriv i ψ) :=
      (hψ.fderiv_right (by simp)).clm_apply contDiff_const
    have hr := hflux _ hs (hψc.fderiv_apply ℝ _) i
    simp_rw [hJ, hP, integral_weighted_const] at hr
    rw [← Finset.mul_sum] at hr
    linarith only [hr]
  have h := (hmass ψ hψ hψc).const_mul (a + 1)
  simp only [hzero, mul_zero, integral_zero, add_zero] at h
  rw [Finset.mul_sum] at h
  simp_rw [hrow] at h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  exact h

end KineticAdhesion
