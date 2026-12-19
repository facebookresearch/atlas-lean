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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support

/-! # Global solutions of the three-dimensional Vlasov–Poisson system -/

open MeasureTheory Set
open scoped ContDiff

namespace WantedExt.Physics.GalacticDynamics

@[expose] public section

/-- Spatial density `ρ(t, x) = ∫ f(t, x, v) dv`. -/
noncomputable def galVPDensity
    (f : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ v, f t (x, v)

/-- Field `E(t, x) = γ ∫ ρ(t, y) (x - y)/|x - y|³ dy` (`γ = 1` plasma, `γ = -1` gravitation). -/
noncomputable def galVPField (γ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  γ • ∫ y, (galVPDensity f t y / ‖x - y‖ ^ 3) • (x - y)

/-- Global classical solution on `[0, ∞)`: `(t, z) ↦ f(t, z)` is `C¹` on `[0, ∞) × ℝ⁶`,
`f(0) = f₀`, `∂ₜf + v·∇ₓf + E·∇ᵥf = 0` for `t > 0`, and `f(t)` has compact support for `t ≥ 0`. -/
def galIsClassicalVP (γ : ℝ) (f₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) =>
    f p.1 p.2) (Ici 0 ×ˢ univ) ∧ f 0 = f₀ ∧
  (∀ t : ℝ, 0 < t → ∀ z, deriv (fun s => f s z) t +
    fderiv ℝ (f t) z (z.2, galVPField γ f t z.1) = 0) ∧
  ∀ t : ℝ, 0 ≤ t → HasCompactSupport (f t)

/-- Global weak solution on `[0, ∞)`: `f(0) = f₀`, `f(t) ≥ 0` integrable, and
`∫∫∫ f (∂ₜg + v·∇ₓg + E·∇ᵥg) = 0` for smooth compactly supported `g` supported in `t > 0`. -/
def galIsWeakVP (γ : ℝ) (f₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  f 0 = f₀ ∧ (∀ t : ℝ, 0 ≤ t → (∀ z, 0 ≤ f t z) ∧ Integrable (f t)) ∧
  (∀ T : ℝ, 0 < T → Integrable
    (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) =>
      f p.1 p.2 * (1 + ‖galVPField γ f p.1 p.2.1‖))
    ((volume.restrict (Icc 0 T)).prod volume)) ∧
  ∀ g : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ, ContDiff ℝ ∞ g →
    HasCompactSupport g → (∀ p ∈ tsupport g, 0 < p.1) →
    ∫ t in Ioi (0 : ℝ), ∫ z, f t z * (deriv (fun s => g (s, z)) t +
      fderiv ℝ (fun w => g (t, w)) z (z.2, galVPField γ f t z.1)) = 0

end

/-- **Pfaffelmoser and Lions–Perthame theorems.** For `γ = ±1`:
1. (Pfaffelmoser) every nonnegative `f₀ ∈ C¹_c(ℝ⁶)` launches a unique global classical solution
   on `[0, ∞)`, with `f(t)` compactly supported for every `t ≥ 0`;
2. (Lions–Perthame) every nonnegative `f₀ ∈ L¹ ∩ L^∞(ℝ⁶)` with `∫∫ |v|^{m₀} f₀ < ∞` for some
   `m₀ > 3` launches a global weak solution whose moments `∫∫ |v|^{m₀} f(t)` stay bounded on
   bounded time intervals.

The classical-regularity and uniqueness clause of Lions–Perthame for `m₀ > 6` is not stated.

Sources: K. Pfaffelmoser, "Global classical solutions of the Vlasov–Poisson system in three
dimensions for general initial data", J. Differential Equations 95 (1992), 281–303,
<https://doi.org/10.1016/0022-0396(92)90033-J>; P.-L. Lions and B. Perthame, "Propagation of
moments and regularity for the 3-dimensional Vlasov–Poisson system", Invent. Math. 105 (1991),
415–430, <https://doi.org/10.1007/BF01232273>; J. Schaeffer, Comm. Partial Differential
Equations 16 (1991), 1313–1335. -/
public theorem_wanted pfaffelmoser_lions_perthame (γ : ℝ) (hγ : γ = 1 ∨ γ = -1) :
    (∀ f₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ 1 f₀ → HasCompactSupport f₀ → (∀ z, 0 ≤ f₀ z) →
      (∃ f, galIsClassicalVP γ f₀ f) ∧
      ∀ f g, galIsClassicalVP γ f₀ f → galIsClassicalVP γ f₀ g → ∀ t : ℝ, 0 ≤ t → f t = g t) ∧
    ∀ (f₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ) (m₀ C₀ : ℝ),
      3 < m₀ → (∀ z, 0 ≤ f₀ z) → Integrable f₀ → (∀ᵐ z, f₀ z ≤ C₀) →
      Integrable (fun z => ‖z.2‖ ^ m₀ * f₀ z) →
      ∃ f, galIsWeakVP γ f₀ f ∧ ∀ T : ℝ, 0 < T → ∃ B : ℝ, ∀ t ∈ Icc 0 T,
        Integrable (fun z => ‖z.2‖ ^ m₀ * f t z) ∧ ∫ z, ‖z.2‖ ^ m₀ * f t z ≤ B

end WantedExt.Physics.GalacticDynamics
