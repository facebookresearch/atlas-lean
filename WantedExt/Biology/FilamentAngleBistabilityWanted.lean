/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.EquilibriumStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace WantedExt.Biology.FilamentAngleBistabilityWanted

open MathlibExt.Dynamics.EquilibriumStability

/-- The closed interval `[0, π/2]` of physical filament angles `ω`; the crossing angle of the
two filament families is `π - 2ω`. -/
noncomputable def angleDomain : Set ℝ := Set.Icc 0 (Real.pi / 2)

/-- The twisting torque `h(ω) = μ_T (π - 2ω - φ₀) - 2ω μ̄_TM (π - 2ω - φ̄)₊`: the cross-link
torque minus the angle-selective myosin torque, where `x₊ = max(x, 0)`. -/
noncomputable def twistingTorque (μT μTM φ₀ φBar ω : ℝ) : ℝ :=
  μT * (Real.pi - 2 * ω - φ₀) -
    2 * ω * μTM * max (Real.pi - 2 * ω - φBar) 0

/-- The angular vector field `F(ω) = m(ω) cos ω ((f_stress - f_mem)/4 + h(ω))`, where `h` is
`twistingTorque` and `m` is any multiplier; positivity of `m` is a hypothesis of the theorem,
not part of the definition. -/
noncomputable def angleField (m : ℝ → ℝ) (μT μTM φ₀ φBar fStress fMem ω : ℝ) : ℝ :=
  m ω * Real.cos ω * ((fStress - fMem) / 4 + twistingTorque μT μTM φ₀ φBar ω)

/-- `p` is a forward solution of `ω' = F(ω)` in the physical interval: for every `t ≥ 0`,
`p(t) ∈ [0, π/2]` and `p'(t) = F(p(t))`, the derivative at `t = 0` taken from the right. -/
def IsAngleSolution (F : ℝ → ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → p t ∈ angleDomain ∧ HasDerivWithinAt p (F (p t)) (Set.Ici 0) t

/-- Asymptotic stability of the angle `a` relative to `[0, π/2]`: `a` is Lyapunov stable for the
solutions of `ω' = F(ω)` that stay in `[0, π/2]` (`IsAngleSolution F`), and for some `r > 0`
every such solution starting in `[0, π/2] ∩ (a - r, a + r)` converges to `a`. -/
def IsAsymptoticallyStable (F : ℝ → ℝ) (a : ℝ) : Prop :=
  IsLyapunovStable (IsAngleSolution F) a angleDomain ∧
    ∃ r : ℝ, 0 < r ∧ IsGloballyAttracting (IsAngleSolution F) a
      (angleDomain ∩ Set.Ioo (a - r) (a + r))

/-- The normal edge velocity `v sin ω - (f_stress + f_mem) / (μ_A L)` in the planar reduction. -/
noncomputable def edgeVelocity (v μA L fStress fMem ω : ℝ) : ℝ :=
  v * Real.sin ω - (fStress + fMem) / (μA * L)

/-- `y` follows the edge equation along the angular trajectory `p`: for every `t ≥ 0`,
`y'(t) = v sin p(t) - (f_stress + f_mem) / (μ_A L)`, the derivative at `t = 0` taken from the
right. -/
def IsEdgeSolution (v μA L fStress fMem : ℝ) (p y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt y (edgeVelocity v μA L fStress fMem (p t)) (Set.Ici 0) t

/-- **Filament-angle bistability, Lemma 1 and Theorem 2 of Hirsch–Manhart–Schmeiser.**
Under the twisting-stiffness condition of their Lemma 1, the unperturbed torque has exactly
three simple zeros in `(0, π/2)`: the cross-link zero `(π - φ₀)/2` above the myosin activation
threshold `(π - φBar)/2`, and two myosin-branch zeros below it, each with nonzero derivative.
For a sufficiently small force imbalance, the angle equation then has exactly four stationary
angles in `[0, π/2]`, with the displayed cross-link equilibrium above the myosin activation
threshold and two equilibria below it. The cross-link equilibrium and the smaller myosin
equilibrium are locally asymptotically stable; the other two are Lyapunov unstable relative
to the physical interval, including its upper endpoint. At either stable angle, every edge
trajectory is affine with the stated constant velocity.

The assumption `φ₀ > 0` strengthens the source's angle assumptions to make the upper ordering
strict. The suppressed autonomous multiplier is modeled as continuous and strictly positive on
the physical interval; `μA > 0` and `L > 0` express the physical drag and length nondegeneracy.
Forward angular solutions exist from every physical initial angle, so the stability claims do
not depend on an empty solution relation.

Source: S. Hirsch, A. Manhart and C. Schmeiser, "Mathematical modeling of myosin induced
bistability of lamellipodial fragments", Journal of Mathematical Biology 74 (2017), 1–22,
Lemma 1 and Theorem 2, https://doi.org/10.1007/s00285-016-1008-2. -/
theorem_wanted filament_angle_bistability (μT μTM φ₀ φBar v μA L : ℝ)
    (hμT : 0 < μT) (hφ₀ : 0 < φ₀) (hφ₀Bar : φ₀ < φBar) (hφBar : φBar < Real.pi)
    (hμA : 0 < μA) (hL : 0 < L)
    (hmyosin : μTM / μT >
      (φBar + Real.pi - 2 * φ₀ +
        2 * Real.sqrt ((Real.pi - φ₀) * (φBar - φ₀))) / (Real.pi - φBar) ^ 2)
    (m : ℝ → ℝ) (hm : ContinuousOn m angleDomain)
    (hmpos : ∀ ω ∈ angleDomain, 0 < m ω) :
    (∃ ω₁₀ ω₂₀ ω₃₀ : ℝ,
      ω₁₀ = (Real.pi - φ₀) / 2 ∧
      ω₁₀ < Real.pi / 2 ∧ (Real.pi - φBar) / 2 < ω₁₀ ∧
      ω₂₀ < (Real.pi - φBar) / 2 ∧ ω₃₀ < ω₂₀ ∧ 0 < ω₃₀ ∧
      (∀ ω ∈ Set.Ioo 0 (Real.pi / 2), twistingTorque μT μTM φ₀ φBar ω = 0 ↔
        ω = ω₁₀ ∨ ω = ω₂₀ ∨ ω = ω₃₀) ∧
      (∃ d₁₀ : ℝ, d₁₀ ≠ 0 ∧ HasDerivAt (twistingTorque μT μTM φ₀ φBar) d₁₀ ω₁₀) ∧
      (∃ d₂₀ : ℝ, d₂₀ ≠ 0 ∧ HasDerivAt (twistingTorque μT μTM φ₀ φBar) d₂₀ ω₂₀) ∧
      (∃ d₃₀ : ℝ, d₃₀ ≠ 0 ∧ HasDerivAt (twistingTorque μT μTM φ₀ φBar) d₃₀ ω₃₀)) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ fStress fMem : ℝ, |fStress - fMem| < ε →
      let F := angleField m μT μTM φ₀ φBar fStress fMem
      ∃ ω₁ ω₂ ω₃ : ℝ,
        ω₁ = (Real.pi - φ₀) / 2 + (fStress - fMem) / (8 * μT) ∧
        ω₁ < Real.pi / 2 ∧ (Real.pi - φBar) / 2 < ω₁ ∧
        ω₂ < (Real.pi - φBar) / 2 ∧ ω₃ < ω₂ ∧ 0 < ω₃ ∧
        (∀ ω ∈ angleDomain, F ω = 0 ↔
          ω = Real.pi / 2 ∨ ω = ω₁ ∨ ω = ω₂ ∨ ω = ω₃) ∧
        (∀ a ∈ angleDomain, ∃ p : ℝ → ℝ, IsAngleSolution F p ∧ p 0 = a) ∧
        IsAsymptoticallyStable F ω₁ ∧ IsAsymptoticallyStable F ω₃ ∧
        ¬ IsLyapunovStable (IsAngleSolution F) (Real.pi / 2) angleDomain ∧
        ¬ IsLyapunovStable (IsAngleSolution F) ω₂ angleDomain ∧
        (∀ a : ℝ, a = ω₁ ∨ a = ω₃ →
          (∀ y₀ : ℝ, IsEdgeSolution v μA L fStress fMem (fun _ => a)
            (fun t => y₀ + edgeVelocity v μA L fStress fMem a * t)) ∧
          (∀ y : ℝ → ℝ, IsEdgeSolution v μA L fStress fMem (fun _ => a) y →
            ∀ t : ℝ, 0 ≤ t → y t = y 0 + edgeVelocity v μA L fStress fMem a * t))

end WantedExt.Biology.FilamentAngleBistabilityWanted
