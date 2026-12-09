/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Monotone.Defs

/-!
# Basic reproduction number of a multiscale model with environmental transmission

The disease-free equilibrium and the next-generation-matrix threshold `R₀` of an
SEIR–environment model coupled to a within-host target-cell model, with the
within-host quasi-steady state.
-/

namespace WantedExt.Biology.MultiscaleR0

open Matrix
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- Disease-free susceptible hosts `S₀ = Λ / μ`. -/
noncomputable def S0 (Λ μ : ℝ) : ℝ := Λ / μ

/-- Disease-free target cells `T₀ = b / d`. -/
noncomputable def T0 (b d : ℝ) : ℝ := b / d

/-- Pre-symptomatic contribution `R₀ᴱ = β_E(0, 0) S₀ / (α + μ)`. -/
noncomputable def R0E (βE : ℝ → ℝ → ℝ) (Λ μ α : ℝ) : ℝ :=
  βE 0 0 * S0 Λ μ / (α + μ)

/-- Symptomatic contribution `R₀ᴵ = α β_I(0, 0) S₀ / ((α + μ) (ω + γ + μ))`. -/
noncomputable def R0I (βI : ℝ → ℝ → ℝ) (Λ μ α ω γ : ℝ) : ℝ :=
  α * βI 0 0 * S0 Λ μ / ((α + μ) * (ω + γ + μ))

/-- Environmental contribution
`R₀ᶻ = β_Z(0) S₀ (α ξ_I + (ω + γ + μ) ξ_E) / ((α + μ) (ω + γ + μ) δ)`. -/
noncomputable def R0Z (βZ : ℝ → ℝ) (Λ μ α ω γ ξE ξI δ : ℝ) : ℝ :=
  βZ 0 * S0 Λ μ * (α * ξI + (ω + γ + μ) * ξE) / ((α + μ) * (ω + γ + μ) * δ)

/-- Within-host reproduction number `R₀ʷ = κ p b / (c q d)`. -/
noncomputable def R0W (κ p b c q d : ℝ) : ℝ :=
  κ * p * b / (c * q * d)

/-- Between-host new-infection matrix, compartments `(E, I, Z)`. -/
noncomputable def Fb (βE βI : ℝ → ℝ → ℝ) (βZ : ℝ → ℝ) (Λ μ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![βE 0 0 * S0 Λ μ, βI 0 0 * S0 Λ μ, βZ 0 * S0 Λ μ; 0, 0, 0; 0, 0, 0]

/-- Between-host transfer matrix, compartments `(E, I, Z)`. -/
noncomputable def Vb (α μ ω γ ξE ξI δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![α + μ, 0, 0; -α, ω + γ + μ, 0; -ξE, -ξI, δ]

/-- Within-host new-infection matrix, compartments `(T*, V)`, scaled by `1 / ε`. -/
noncomputable def Fw (ε κ b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, κ * T0 b d / ε; 0, 0]

/-- Within-host transfer matrix, compartments `(T*, V)`, scaled by `1 / ε`. -/
noncomputable def Vw (ε q p c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q / ε, 0; (-p) / ε, c / ε]

/-- Environmental-intake coupling block, scaled by `1 / ε`: the `V` equation sees `η(Z)`. -/
noncomputable def coupleC (η : ℝ → ℝ) (ε : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, (-deriv η 0) / ε]

/-- Full new-infection matrix over `(E, I, Z) ⊕ (T*, V)`. -/
noncomputable def Ffull (βE βI : ℝ → ℝ → ℝ) (βZ : ℝ → ℝ) (Λ μ κ b d : ℝ)
    (ε : ℝ) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
  fromBlocks (Fb βE βI βZ Λ μ) (0 : Matrix (Fin 3) (Fin 2) ℝ)
    (0 : Matrix (Fin 2) (Fin 3) ℝ) (Fw ε κ b d)

/-- Full transfer matrix over `(E, I, Z) ⊕ (T*, V)`; block lower triangular. -/
noncomputable def Vfull (α μ ω γ ξE ξI δ q p c : ℝ) (η : ℝ → ℝ) (ε : ℝ) :
    Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
  fromBlocks (Vb α μ ω γ ξE ξI δ) (0 : Matrix (Fin 3) (Fin 2) ℝ)
    (coupleC η ε) (Vw ε q p c)

/-- Disease-free equilibrium
`(S, E, I, R, Z, T, T*, V) = (Λ/μ, 0, 0, 0, 0, b/d, 0, 0)`. -/
noncomputable def dfe (Λ μ b d : ℝ) : Fin 8 → ℝ :=
  ![S0 Λ μ, 0, 0, 0, 0, T0 b d, 0, 0]

/-- Right-hand side of the multiscale model, in `(S, E, I, R, Z, T, T*, V)` order.
The last three rows carry the fast time scale `1 / ε`. -/
noncomputable def modelField (βE βI : ℝ → ℝ → ℝ) (βZ η : ℝ → ℝ)
    (Λ μ α ω γ ξE ξI δ b κ d q p c ε : ℝ) : (Fin 8 → ℝ) → (Fin 8 → ℝ) :=
  fun x =>
    ![Λ - βE (x 7) (x 1) * x 0 * x 1 - βI (x 7) (x 2) * x 0 * x 2
        - βZ (x 4) * x 0 * x 4 - μ * x 0,
      βE (x 7) (x 1) * x 0 * x 1 + βI (x 7) (x 2) * x 0 * x 2
        + βZ (x 4) * x 0 * x 4 - (α + μ) * x 1,
      α * x 1 - (ω + γ + μ) * x 2,
      γ * x 2 - μ * x 3,
      ξE * x 1 + ξI * x 2 - δ * x 4,
      (b - κ * x 7 * x 5 - d * x 5) / ε,
      (κ * x 7 * x 5 - q * x 6) / ε,
      (η (x 4) + p * x 6 - c * x 7) / ε]

/-- Quasi-steady target cells `T = b / (κ V + d)`. -/
noncomputable def qssT (b κ d V : ℝ) : ℝ := b / (κ * V + d)

/-- Quasi-steady infected cells `T* = b κ V / (q (κ V + d))`. -/
noncomputable def qssTs (b κ d q V : ℝ) : ℝ := b * κ * V / (q * (κ * V + d))

/-- Within-host quasi-steady equation for `V` at fixed `Z`:
`c κ V² + (c d - κ η(Z) - b κ p / q) V - d η(Z) = 0`. -/
noncomputable def qssQuad (η : ℝ → ℝ) (c κ d b p q Z V : ℝ) : ℝ :=
  c * κ * V ^ 2 + (c * d - κ * η Z - b * κ * p / q) * V - d * η Z

/-- **Basic reproduction number of the multiscale model with environmental transmission.**

For the SEIR–environment model coupled to the within-host target-cell model, with
`Λ, μ, α, ω, γ, δ, b, κ, d, q, p, c, ε > 0`, `ξ_E, ξ_I ≥ 0`, `β_E(0, 0), β_I(0, 0), β_Z(0) > 0` and
a `C²` intake `η` with `η(0) = 0`, `η(Z) > 0` and `η'(Z) > 0` for `Z > 0`, and `η' ≥ 0`, `η'' ≤ 0`
on `Z ≥ 0`, the disease-free equilibrium is
`(S, E, I, R, Z, T, T*, V) = (Λ/μ, 0, 0, 0, 0, b/d, 0, 0)`, and the next-generation matrix gives
`R₀ = max {R₀ᵇ, R₀ʷ}` with `R₀ᵇ = R₀ᴱ + R₀ᴵ + R₀ᶻ`, the pre-symptomatic, symptomatic and
environmental contributions, while `R₀ʷ` is the within-host reproduction number. For fixed `Z > 0`
the within-host quasi-steady state is `T = b / (κ V + d)`, `T* = b κ V / (q (κ V + d))` with
`V = f(Z)` the unique positive root of the quasi-steady equation; `f` is strictly increasing and
strictly concave in `Z`.

Source: X. Wang, S. Wang, J. Wang, L. Rong, "A Multiscale Model of COVID-19 Dynamics",
Bulletin of Mathematical Biology (2022), model Eq. (1) with assumptions (H1)–(H4),
Eqs. (2)–(4); slow-system analysis Eqs. (5)–(12).
https://doi.org/10.1007/s11538-022-01058-8

The page's monotonicity and concavity assumptions on the transmission rates drive the
slow-system stability analysis; the threshold formula needs only positivity at the
disease-free equilibrium. The within-host blocks carry the fast time scale `1 / ε`
with `0 < ε`, as in Eqs. (2)–(3); `R₀ = ρ(F V⁻¹)` is independent of `ε`. The intake
hypotheses `η' ≥ 0`, `η'' ≤ 0` and `η'(Z) > 0` for `Z > 0` (source assumption (H4))
carry the strict monotonicity and strict concavity of `f`. -/
theorem_wanted multiscale_R0
    (βE βI : ℝ → ℝ → ℝ) (βZ η : ℝ → ℝ)
    (Λ μ α ω γ ξE ξI δ b κ d q p c ε : ℝ)
    (hΛ : 0 < Λ) (hμ : 0 < μ) (hα : 0 < α) (hω : 0 < ω) (hγ : 0 < γ)
    (hξE : 0 ≤ ξE) (hξI : 0 ≤ ξI) (hδ : 0 < δ)
    (hb : 0 < b) (hκ : 0 < κ) (hd : 0 < d) (hq : 0 < q) (hp : 0 < p) (hc : 0 < c)
    (hε : 0 < ε)
    (hβE : 0 < βE 0 0) (hβI : 0 < βI 0 0) (hβZ : 0 < βZ 0)
    (hη0 : η 0 = 0) (hηpos : ∀ Z : ℝ, 0 < Z → 0 < η Z)
    (hη_smooth : ContDiff ℝ 2 η)
    (hη'_nonneg : ∀ Z : ℝ, 0 ≤ Z → 0 ≤ deriv η Z)
    (hη''_nonpos : ∀ Z : ℝ, 0 ≤ Z → deriv (deriv η) Z ≤ 0)
    (hη'_pos : ∀ Z : ℝ, 0 < Z → 0 < deriv η Z)
    (hη_diff0 : DifferentiableAt ℝ η 0) :
    modelField βE βI βZ η Λ μ α ω γ ξE ξI δ b κ d q p c ε (dfe Λ μ b d) = 0
      ∧ R0 (Fb βE βI βZ Λ μ) (Vb α μ ω γ ξE ξI δ)
          = R0E βE Λ μ α + R0I βI Λ μ α ω γ + R0Z βZ Λ μ α ω γ ξE ξI δ
      ∧ R0 (Fw ε κ b d) (Vw ε q p c) = R0W κ p b c q d
      ∧ R0 (Ffull βE βI βZ Λ μ κ b d ε) (Vfull α μ ω γ ξE ξI δ q p c η ε)
          = max (R0 (Fb βE βI βZ Λ μ) (Vb α μ ω γ ξE ξI δ))
            (R0 (Fw ε κ b d) (Vw ε q p c))
      ∧ ∃ f : ℝ → ℝ,
        (∀ Z : ℝ, 0 < Z →
          0 < f Z
            ∧ qssQuad η c κ d b p q Z (f Z) = 0
            ∧ ∀ V : ℝ, 0 < V → qssQuad η c κ d b p q Z V = 0 → V = f Z)
        ∧ StrictMonoOn f (Set.Ioi (0 : ℝ))
        ∧ StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) f
        ∧ ∀ Z : ℝ, 0 < Z →
          b - κ * f Z * qssT b κ d (f Z) - d * qssT b κ d (f Z) = 0
            ∧ κ * f Z * qssT b κ d (f Z) - q * qssTs b κ d q (f Z) = 0
            ∧ η Z + p * qssTs b κ d q (f Z) - c * f Z = 0

end WantedExt.Biology.MultiscaleR0
