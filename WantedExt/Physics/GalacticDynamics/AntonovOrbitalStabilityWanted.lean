/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support

/-! # Orbital stability of isotropic spherical galaxies (Antonov, Lemou–Méhats–Raphaël) -/

open MeasureTheory Set Filter
open scoped ContDiff

namespace WantedExt.Physics.GalacticDynamics

@[expose] public section

/-- Spatial density `ρ_f(x) = ∫ f(x, v) dv` of a phase-space density on `ℝ³ × ℝ³`. -/
noncomputable def galDensity (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ v, f (x, v)

/-- Gravitational potential `U_f(x) = -G ∫ ρ_f(y)/|x - y| dy`, the decaying solution of
`ΔU_f = 4πGρ_f`. -/
noncomputable def galPotential (G : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -G * ∫ y, galDensity f y / ‖x - y‖

/-- Vlasov–Poisson energy `𝓗(f) = ½ ∫∫ |v|² f - (1/(8πG)) ∫ |∇U_f|²`. -/
noncomputable def galHamiltonian (G : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (1 / 2) * (∫ z, ‖z.2‖ ^ 2 * f z) -
    1 / (8 * Real.pi * G) * ∫ x, ‖gradient (galPotential G f) x‖ ^ 2

/-- Isotropic decreasing steady state `Q = F(½|v|² + U_Q(x))`: `F ≥ 0` continuous, `E₀ < 0`,
`F = 0` on `[E₀, ∞)`, `F` is `C¹` with `F' < 0` on `(-∞, E₀)`, and `Q` is nonzero with compact
support. -/
def galIsDecreasingSteadyState (G : ℝ) (F : ℝ → ℝ) (E₀ : ℝ)
    (Q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  Continuous F ∧ (∀ e, 0 ≤ F e) ∧ E₀ < 0 ∧ (∀ e, E₀ ≤ e → F e = 0) ∧
  ContDiffOn ℝ 1 F (Iio E₀) ∧ (∀ e < E₀, deriv F e < 0) ∧
  (∀ z, Q z = F (‖z.2‖ ^ 2 / 2 + galPotential G Q z.1)) ∧ HasCompactSupport Q ∧ ∃ z, Q z ≠ 0

/-- Weak solution of the gravitational Vlasov–Poisson system on `t ≥ 0` in the sense of
Lemou–Méhats–Raphaël: `f(0) = f₀`, `f(t) ≥ 0` integrable, the weak form
`∫∫∫ f (∂ₜg + v·∇ₓg - ∇U_f·∇ᵥg) = 0` holds for smooth compactly supported test functions in
`t > 0`, the energy does not increase, and `f(t)` is equimeasurable with `f₀`
(`|{f(t) > s}| = |{f₀ > s}|` for `s > 0`, i.e. all Casimirs are conserved). -/
def galWeakVPSolution (G : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  f 0 = f₀ ∧ (∀ t, 0 ≤ t → (∀ z, 0 ≤ f t z) ∧ Integrable (f t) ∧
    Integrable (fun z => ‖z.2‖ ^ 2 * f t z)) ∧
  (∀ g : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ, ContDiff ℝ ∞ g →
    HasCompactSupport g → (∀ p ∈ tsupport g, 0 < p.1) →
    ∫ t in Ioi (0 : ℝ), ∫ z, f t z * (deriv (fun s => g (s, z)) t +
      fderiv ℝ (fun w => g (t, w)) z (z.2, -gradient (galPotential G (f t)) z.1)) = 0) ∧
  (∀ t, 0 ≤ t → galHamiltonian G (f t) ≤ galHamiltonian G f₀) ∧
  ∀ t, 0 ≤ t → ∀ s : ℝ, 0 < s → volume {z | s < f t z} = volume {z | s < f₀ z}

end

/-- **Orbital stability of decreasing isotropic models (Lemou–Méhats–Raphaël, Theorem 1.2).** Let
`Q = F(E)` be an isotropic decreasing steady state of the gravitational Vlasov–Poisson system.
For every `M > 0` and `ε > 0` there is `η > 0` such that for every `f₀ ≥ 0` in `L¹ ∩ L^∞` with
`|v|² f₀ ∈ L¹`, `‖f₀ - Q‖_{L¹} ≤ η`, `𝓗(f₀) ≤ 𝓗(Q) + η` and `f₀ ≤ sup Q + M` a.e., every weak
solution `f(t)` with initial datum `f₀` admits a translation shift `z(t)` with
`‖(1 + |v|²)(f(t, x, v) - Q(x - z(t), v))‖_{L¹} ≤ ε` for all `t ≥ 0`.

Antonov's linear stability law, the Doremus–Feix–Baumann theorem and the Guo–Rein
energy–Casimir result (parts 1–2 of the page) are not stated separately here.

Sources: M. Lemou, F. Méhats and P. Raphaël, "Orbital stability of spherical galactic models",
Invent. Math. 187 (2012), 145–194, Theorem 1.2; Y. Guo and G. Rein, "Isotropic steady states in
galactic dynamics", Comm. Math. Phys. 219 (2001), 607–629; J. Binney and S. Tremaine, *Galactic
Dynamics*, 2nd ed. (Princeton University Press, 2008), Section 5.4 and Appendices H–I. -/
public theorem_wanted lemou_mehats_raphael_orbital_stability (G : ℝ) (hG : 0 < G)
    (F : ℝ → ℝ) (E₀ : ℝ) (Q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (hQ : galIsDecreasingSteadyState G F E₀ Q) :
    ∀ M ε : ℝ, 0 < M → 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ f₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ,
        (∀ z, 0 ≤ f₀ z) → Integrable f₀ → Integrable (fun z => ‖z.2‖ ^ 2 * f₀ z) →
        (∀ᵐ z, f₀ z ≤ (⨆ w, Q w) + M) → (∫ z, |f₀ z - Q z|) ≤ η →
        galHamiltonian G f₀ ≤ galHamiltonian G Q + η →
        ∀ f : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ,
          galWeakVPSolution G f₀ f →
          ∃ c : ℝ → EuclideanSpace ℝ (Fin 3), ∀ t : ℝ, 0 ≤ t →
            Integrable (fun w => (1 + ‖w.2‖ ^ 2) * |f t w - Q (w.1 - c t, w.2)|) ∧
            (∫ w, (1 + ‖w.2‖ ^ 2) * |f t w - Q (w.1 - c t, w.2)|) ≤ ε

end WantedExt.Physics.GalacticDynamics
