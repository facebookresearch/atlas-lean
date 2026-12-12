/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.FilamentAngleBistability
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Symmetric and polarized steady states of two coupled lamellipodia

Two back-to-back planar lamellipodia with filament angles `ω`, `ω'` and a common size
`S = y + ŷ`, coupled through a constant membrane force `f_mem` and a size-dependent stress-fibre
force `f_stress(S)`, as a vector field on `ℝ × ℝ × ℝ`; asymptotic stability of an equilibrium of
an autonomous ODE on a normed space; and the four stable steady states of the coupled system:
two symmetric stationary ones and two polarized migrating ones.

## References

S. Hirsch, A. Manhart and C. Schmeiser, "Mathematical modeling of myosin induced bistability of
lamellipodial fragments", Journal of Mathematical Biology 74 (2017), 1–22, Section 6, "Coupling
of two opposing lamellipodia–bistability", Theorem 3, https://doi.org/10.1007/s00285-016-1008-2.
-/

@[expose] public section

namespace WantedExt.Biology.CoupledLamellipodiaWanted

open Filter
open scoped Topology
open MathlibExt.Analysis.ODE (IsForwardSolution IsLyapunovStable)
open WantedExt.Biology.FilamentAngleBistabilityWanted
  (angleDomain twistingTorque angleField edgeVelocity)

/-- The vector field of two back-to-back planar lamellipodia with filament angles `ω` and `ω'` and
size `S = y + ŷ` (the sum of their edge positions), at the state `x = (S, ω, ω')`:
`S' = (v sin ω - (f_stress(S) + f_mem) / (μ_A L)) + (v sin ω' - (f_stress(S) + f_mem) / (μ_A L))`,
the sum of the two edge velocities, and, for each angle `θ ∈ {ω, ω'}`,
`θ' = m(θ) cos θ ((f_stress(S) - f_mem) / 4 + h(θ))`, with `m` any multiplier (the source's
`1 / g`) and `h(θ) = μ_T (π - 2θ - φ₀) - 2θ μ̄_TM (π - 2θ - φ̄)₊` the twisting torque
`twistingTorque μT μTM φ₀ φBar`, where `x₊ = max(x, 0)`. When `μ_A L = 0` the division gives
`x / 0 = 0`.

Source: S. Hirsch, A. Manhart and C. Schmeiser, "Mathematical modeling of myosin induced
bistability of lamellipodial fragments", Journal of Mathematical Biology 74 (2017), 1–22,
Section 6, Case A, Eqs. (18)–(20), here with a general multiplier `m` in place of `1 / g`. -/
noncomputable def coupledField (m : ℝ → ℝ) (μT μTM φ₀ φBar v μA L fMem : ℝ) (fStress : ℝ → ℝ)
    (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (edgeVelocity v μA L (fStress x.1) fMem x.2.1 + edgeVelocity v μA L (fStress x.1) fMem x.2.2,
    angleField m μT μTM φ₀ φBar (fStress x.1) fMem x.2.1,
    angleField m μT μTM φ₀ φBar (fStress x.1) fMem x.2.2)

/-- **Local asymptotic stability of a point.** For a vector field `f` on a real normed space,
`xs` is Lyapunov stable for `x' = f(x)`, and there is `r > 0` such that every forward solution
`x` (defined for all `t ≥ 0`) with `‖x 0 - xs‖ < r` converges to `xs` as `t → ∞`. Like
`IsLyapunovStable`, it is relative to forward solutions and does not assert that they exist.

Source: H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.1, Definition 4.1
(p. 112), with the equilibrium shifted from the origin to `xs`. -/
def IsLocallyAsymptoticallyStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E)
    (xs : E) : Prop :=
  IsLyapunovStable f xs ∧ ∃ r > 0, ∀ x : ℝ → E, IsForwardSolution f x → ‖x 0 - xs‖ < r →
    Tendsto x atTop (𝓝 xs)

/-- **Symmetric and polarized steady states of two coupled lamellipodia (Theorem 3 of
Hirsch–Manhart–Schmeiser, repaired).** Assume `0 < φ₀ < φBar < π`, `μ_T > 0` and the
twisting-stiffness condition of their Lemma 1, a drag `μ_A > 0`, a length `L > 0`, and a
multiplier `m` continuous and strictly positive on `[0, π/2]`. Let `ω₁₀ = (π - φ₀) / 2` be the
cross-link zero of the twisting torque `h`, and `ω₃₀`, below the myosin activation threshold
`(π - φBar) / 2`, its smallest zero in `(0, π/2)`.
Then there are `C, ε > 0` with the following property. Let `|f_mem| < ε` and `v > 0` with
`μ_A v L < ε`, write `δ = |f_mem| + μ_A v L`, and let `f_stress` be continuously differentiable
with `0 < f_stress' < ε` everywhere and taking every value `c` with `|c| ≤ δ`. Then
`2 C δ < ω₁₀ - ω₃₀`, and for each of the four pairs `(a, b)` with `a, b ∈ {ω₁₀, ω₃₀}` the
coupled field `coupledField` has an equilibrium `(S, ω, ω')` such that:

1. it is locally asymptotically stable;
2. `ω` and `ω'` lie in `(0, π/2)` with `|ω - a| ≤ C δ` and `|ω' - b| ≤ C δ`, and `ω = ω'` when
   `a = b`;
3. the two edge velocities there are `v sin ω - (f_stress(S) + f_mem) / (μ_A L) =
   (v / 2)(sin ω - sin ω')` and its negative, so the symmetric states are stationary;
4. when `a = ω₁₀` and `b = ω₃₀` this velocity is positive, and when `a = ω₃₀` and `b = ω₁₀` it is
   negative: the polarized states migrate with the cross-link-dominated lamellipodium in front.

Source: S. Hirsch, A. Manhart and C. Schmeiser, "Mathematical modeling of myosin induced
bistability of lamellipodial fragments", Journal of Mathematical Biology 74 (2017), 1–22,
Section 6, Theorem 3 and Eqs. (18)–(26), https://doi.org/10.1007/s00285-016-1008-2. The source
does not prove the theorem in this form: it does not assume that `f_stress` takes every value
`c` with `|c| ≤ δ`; it leaves `v > 0` implicit; it writes the distances to `ω₁₀` and `ω₃₀` as
`O(f_mem + μ_A v L)` and does not state the bound `2 C δ < ω₁₀ - ω₃₀`; it says "stable", read
here as local asymptotic stability relative to forward solutions; it has `1 / g` for a specific
`g` in place of `m`; and, as in `filament_angle_bistability`, the assumption `φ₀ > 0`
strengthens its angle assumptions so that the upper ordering is strict. The assumptions that
`f_stress` is continuously differentiable and that `f_stress' < ε` are the source's; the
statement keeps them. -/
public theorem_wanted coupled_lamellipodia_steady_states (μT μTM φ₀ φBar μA L : ℝ)
    (hμT : 0 < μT) (hφ₀ : 0 < φ₀) (hφ₀Bar : φ₀ < φBar) (hφBar : φBar < Real.pi)
    (hμA : 0 < μA) (hL : 0 < L)
    (hmyosin : (φBar + Real.pi - 2 * φ₀ +
        2 * Real.sqrt ((Real.pi - φ₀) * (φBar - φ₀))) / (Real.pi - φBar) ^ 2 < μTM / μT)
    (m : ℝ → ℝ) (hm : ContinuousOn m angleDomain)
    (hmpos : ∀ ω ∈ angleDomain, 0 < m ω) :
    ∃ ω₃₀ : ℝ, 0 < ω₃₀ ∧ ω₃₀ < (Real.pi - φBar) / 2 ∧
      twistingTorque μT μTM φ₀ φBar ω₃₀ = 0 ∧
      (∀ ω ∈ Set.Ioo 0 ω₃₀, twistingTorque μT μTM φ₀ φBar ω ≠ 0) ∧
      ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
        ∀ (fMem v : ℝ) (fStress : ℝ → ℝ), |fMem| < ε → 0 < v → μA * v * L < ε →
          ContDiff ℝ 1 fStress → (∀ s, 0 < deriv fStress s ∧ deriv fStress s < ε) →
          (∀ c : ℝ, |c| ≤ |fMem| + μA * v * L → ∃ s, fStress s = c) →
          let δ := |fMem| + μA * v * L
          let ω₁₀ := (Real.pi - φ₀) / 2
          2 * C * δ < ω₁₀ - ω₃₀ ∧
          ∀ a b : ℝ, (a = ω₁₀ ∨ a = ω₃₀) → (b = ω₁₀ ∨ b = ω₃₀) →
            ∃ S ω ω' : ℝ,
              coupledField m μT μTM φ₀ φBar v μA L fMem fStress (S, ω, ω') = 0 ∧
              IsLocallyAsymptoticallyStable (coupledField m μT μTM φ₀ φBar v μA L fMem fStress)
                (S, ω, ω') ∧
              ω ∈ Set.Ioo 0 (Real.pi / 2) ∧ ω' ∈ Set.Ioo 0 (Real.pi / 2) ∧
              |ω - a| ≤ C * δ ∧ |ω' - b| ≤ C * δ ∧ (a = b → ω = ω') ∧
              edgeVelocity v μA L (fStress S) fMem ω = v / 2 * (Real.sin ω - Real.sin ω') ∧
              edgeVelocity v μA L (fStress S) fMem ω' = -(v / 2 * (Real.sin ω - Real.sin ω')) ∧
              (a = ω₁₀ → b = ω₃₀ → 0 < v / 2 * (Real.sin ω - Real.sin ω')) ∧
              (a = ω₃₀ → b = ω₁₀ → v / 2 * (Real.sin ω - Real.sin ω') < 0)

end WantedExt.Biology.CoupledLamellipodiaWanted
