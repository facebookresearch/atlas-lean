/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Floquet monodromy and the Hill discriminant -/

open Set Filter MeasureTheory Matrix
open scoped Topology

namespace WantedExt.Physics

/-- The real transfer matrix acts on real or complex Cauchy data. -/
public noncomputable def floquetCauchyAction {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : Fin 2 → 𝕜) : Fin 2 → 𝕜 :=
  A.val.map (algebraMap ℝ 𝕜) *ᵥ z

/-- The continuously differentiable representative of a local `W^{2,1}` solution:
its first derivative is locally absolutely continuous, and the equation holds almost everywhere.
All derivatives are with respect to the real spatial variable. -/
public noncomputable def IsFloquetSchrodingerSolution {𝕜 : Type*} [RCLike 𝕜]
    (ħ m : ℝ) (V : ℝ → ℝ) (E : ℝ) (ψ : ℝ → 𝕜) : Prop :=
  (∀ x, HasDerivAt ψ (deriv ψ x) x) ∧
  (∀ b c, AbsolutelyContinuousOnInterval ψ b c ∧
    AbsolutelyContinuousOnInterval (deriv ψ) b c) ∧
  LocallyIntegrable (deriv (deriv ψ)) volume ∧
  (∀ᵐ x ∂volume, HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x ∧
    -(ħ ^ 2 / (2 * m)) • deriv (deriv ψ) x + V x • ψ x = E • ψ x)

/-- Carathéodory Cauchy data away from the interaction set `D`, represented by their left limits.
At an interaction, the right limit is `J x` times the left limit. Real determinant-one jumps
are the connected real self-adjoint matching conditions for the Schrödinger expression. -/
public noncomputable def IsFloquetPointSolution {𝕜 : Type*} [RCLike 𝕜]
    (ħ m : ℝ) (V : ℝ → ℝ) (E : ℝ) (D : Set ℝ)
    (J : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ) (Y : ℝ → Fin 2 → 𝕜) : Prop :=
  (∀ b c, Disjoint (uIcc b c) D → AbsolutelyContinuousOnInterval Y b c) ∧
  LocallyIntegrable (fun x => ![Y x 1, (2 * m / ħ ^ 2 * (V x - E)) • Y x 0]) volume ∧
  (∀ᵐ x ∂volume, x ∉ D →
    HasDerivAt Y (![Y x 1, (2 * m / ħ ^ 2 * (V x - E)) • Y x 0]) x) ∧
  (∀ x, Tendsto Y (𝓝[<] x) (𝓝 (Y x))) ∧
  (∀ x ∈ D, Tendsto Y (𝓝[>] x) (𝓝 (floquetCauchyAction (J x) (Y x))))

/-- A periodic real unimodular evolution, with unique Cauchy solutions over either scalar field. -/
public noncomputable def IsFloquetTransfer (ħ m a : ℝ) (V : ℝ → ℝ) (E : ℝ) (D : Set ℝ)
    (J : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (T : ℝ → ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ) : Prop :=
  (∀ x, T x x = 1) ∧
  (∀ x y z, T x y * T y z = T x z) ∧
  (∀ x y, T (x + a) (y + a) = T x y) ∧
  (∀ (𝕜 : Type) [RCLike 𝕜] (y : ℝ) (z : Fin 2 → 𝕜),
    ∃! Y : ℝ → Fin 2 → 𝕜, IsFloquetPointSolution ħ m V E D J Y ∧ Y y = z) ∧
  (∀ (𝕜 : Type) [RCLike 𝕜] (Y : ℝ → Fin 2 → 𝕜),
    IsFloquetPointSolution ħ m V E D J Y →
    ∀ x y, Y x = floquetCauchyAction (T x y) (Y y))

/-- The Floquet monodromy matrix and discriminant at a real energy `E`, for positive `ħ`,
mass `m`, and period `a`, and a real locally integrable, almost-everywhere `a`-periodic potential.
The returned pair consists of monodromy `M x₀` in `SL(2, ℝ)` at each base point and its trace
`Δ x₀`. Its defining conditions require `M x₀ = T (x₀ + a) x₀` for the unique Cauchy evolution,
base-point conjugacy in `SL(2, ℝ)`, and a base-point independent discriminant.

The point-interaction refinement uses a locally finite periodic set `D` and real determinant-one
matching matrices `J`, periodic on `D`. Cauchy data always mean left limits, including at `na`.
These specify connected real self-adjoint point-interaction matching conditions using the
left-sided transfer convention.

With `D = ∅` (in particular, taking `J = 1`), the defining conditions include the unique real
canonical solutions with data `(1, 0)` and `(0, 1)`, their constant unit Wronskian, the canonical
matrix formula, its determinant one, and the discriminant formula. Complex solutions use the
continuously differentiable representative of `W^{2,1}_{loc}`, expressed by local absolute
continuity of the solution and its derivative and the almost-everywhere Carathéodory equation.

Sources: M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*
(Academic Press, 1978), Section XIII.16, pp. 279–294; M. S. P. Eastham, *The Spectral Theory of
Periodic Differential Equations* (Scottish Academic Press, 1973), Chapters 1–2; G. Teschl,
*Mathematical Methods in Quantum Mechanics*, 2nd edition (AMS, 2014), Graduate Studies in
Mathematics 157, https://bookstore.ams.org/gsm-157. -/
public def_wanted floquet_monodromy_discriminant (ħ m a : ℝ)
    (hħ : 0 < ħ) (hm : 0 < m) (ha : 0 < a) (V : ℝ → ℝ)
    (hV : LocallyIntegrable V volume) (hperiod : ∀ᵐ x ∂volume, V (x + a) = V x)
    (E : ℝ) (D : Set ℝ) (J : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hfinite : ∀ b c : ℝ, (D ∩ uIcc b c).Finite)
    (hDperiod : ∀ x : ℝ, x + a ∈ D ↔ x ∈ D)
    (hJperiod : ∀ x ∈ D, J (x + a) = J x) :
    { data : (ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ) × (ℝ → ℝ) //
      let M := data.1
      let Δ := data.2
      ∃ T : ℝ → ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ,
        IsFloquetTransfer ħ m a V E D J T ∧
        (∀ x₀, M x₀ = T (x₀ + a) x₀ ∧ Δ x₀ = Matrix.trace (M x₀).val) ∧
        (∀ x₀, (M x₀).val.det = 1) ∧
        (∀ x₀, M x₀ = T x₀ 0 * M 0 * (T x₀ 0)⁻¹ ∧ Δ x₀ = Δ 0) ∧
        (∀ (𝕜 : Type) [RCLike 𝕜] (Y : ℝ → Fin 2 → 𝕜),
          IsFloquetPointSolution ħ m V E D J Y → ∀ n : ℤ,
          Y (((n + 1 : ℤ) : ℝ) * a) = floquetCauchyAction (M 0) (Y ((n : ℝ) * a))) ∧
        (D = ∅ → ∃ φ₁ φ₂ : ℝ → ℝ,
          IsFloquetSchrodingerSolution ħ m V E φ₁ ∧
          IsFloquetSchrodingerSolution ħ m V E φ₂ ∧
          φ₁ 0 = 1 ∧ deriv φ₁ 0 = 0 ∧ φ₂ 0 = 0 ∧ deriv φ₂ 0 = 1 ∧
          (∀ ψ : ℝ → ℝ, IsFloquetSchrodingerSolution ħ m V E ψ →
            ψ 0 = 1 → deriv ψ 0 = 0 → ψ = φ₁) ∧
          (∀ ψ : ℝ → ℝ, IsFloquetSchrodingerSolution ħ m V E ψ →
            ψ 0 = 0 → deriv ψ 0 = 1 → ψ = φ₂) ∧
          (M 0).val = !![φ₁ a, φ₂ a; deriv φ₁ a, deriv φ₂ a] ∧
          Δ 0 = φ₁ a + deriv φ₂ a ∧
          (∀ x, φ₁ x * deriv φ₂ x - deriv φ₁ x * φ₂ x = 1) ∧
          (∀ (𝕜 : Type) [RCLike 𝕜] (ψ : ℝ → 𝕜),
            IsFloquetSchrodingerSolution ħ m V E ψ → ∀ x y,
            ![ψ x, deriv ψ x] = floquetCauchyAction (T x y) (![ψ y, deriv ψ y]))) }

end WantedExt.Physics
