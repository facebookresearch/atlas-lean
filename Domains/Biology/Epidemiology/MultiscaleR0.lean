/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic reproduction number of a multiscale model with environmental transmission

The disease-free equilibrium and the next-generation-matrix threshold `R₀` of an
SEIR–environment model coupled to a within-host target-cell model, with the
within-host quasi-steady state.
-/

@[expose] public section

namespace WantedExt.Biology.MultiscaleR0

open Matrix
open scoped ENNReal
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- **Disease-free susceptible host population.**

For host recruitment `Λ` and natural mortality `μ`, the disease-free susceptible level is
`S₀ = Λ / μ`.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(disease-free equilibrium display before Eq. (2))][wang2022multiscale]. -/
noncomputable def S0 (Λ μ : ℝ) : ℝ := Λ / μ

/-- **Disease-free target-cell population.**

For target-cell production `b` and natural death `d`, the disease-free target-cell level is
`T₀ = b / d`.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(disease-free equilibrium display before Eq. (2))][wang2022multiscale]. -/
noncomputable def T0 (b d : ℝ) : ℝ := b / d

/-- **Pre-symptomatic reproduction contribution.**

For a pre-symptomatic transmission-rate function `β_E` and real parameters `Λ`, `μ`, and `α`,
`R₀ᴱ = β_E(0, 0) S₀ / (α + μ)`, where `S₀ = Λ / μ`.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eq. (4) and the display following it)][wang2022multiscale]. -/
noncomputable def R0E (βE : ℝ → ℝ → ℝ) (Λ μ α : ℝ) : ℝ :=
  βE 0 0 * S0 Λ μ / (α + μ)

/-- **Symptomatic reproduction contribution.**

For a symptomatic transmission-rate function `β_I` and real parameters `Λ`, `μ`, `α`, `ω`,
and `γ`, `R₀ᴵ = α β_I(0, 0) S₀ / ((α + μ) (ω + γ + μ))`, where `S₀ = Λ / μ`.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eq. (4) and the display following it)][wang2022multiscale]. -/
noncomputable def R0I (βI : ℝ → ℝ → ℝ) (Λ μ α ω γ : ℝ) : ℝ :=
  α * βI 0 0 * S0 Λ μ / ((α + μ) * (ω + γ + μ))

/-- **Environmental reproduction contribution.**

For an environmental transmission-rate function `β_Z`, real parameters `Λ`, `μ`, `α`, `ω`,
`γ`, `ξ_E`, `ξ_I`, and `δ`, and `S₀ = Λ / μ`,
`R₀ᶻ = β_Z(0) S₀ (α ξ_I + (ω + γ + μ) ξ_E) / ((α + μ) (ω + γ + μ) δ)`.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eq. (4) and the display following it)][wang2022multiscale]. -/
noncomputable def R0Z (βZ : ℝ → ℝ) (Λ μ α ω γ ξE ξI δ : ℝ) : ℝ :=
  βZ 0 * S0 Λ μ * (α * ξI + (ω + γ + μ) * ξE) / ((α + μ) * (ω + γ + μ) * δ)

/-- **Within-host reproduction number.**

For within-host parameters `κ`, `p`, `b`, `c`, `q`, and `d`, the reproduction number is
`R₀ʷ = κ p b / (c q d)`.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eq. (4) and the display following it)][wang2022multiscale]. -/
noncomputable def R0W (κ p b c q d : ℝ) : ℝ :=
  κ * p * b / (c * q * d)

/-- **Between-host new-infection matrix.**

For infected compartments `(E, I, Z)`, the between-host new-infection matrix is
`[[β_E(0,0) S₀, β_I(0,0) S₀, β_Z(0) S₀], [0,0,0], [0,0,0]]`, where `S₀ = Λ / μ`.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eq. (2))][wang2022multiscale]. -/
noncomputable def Fb (βE βI : ℝ → ℝ → ℝ) (βZ : ℝ → ℝ) (Λ μ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![βE 0 0 * S0 Λ μ, βI 0 0 * S0 Λ μ, βZ 0 * S0 Λ μ; 0, 0, 0; 0, 0, 0]

/-- **Between-host transfer matrix.**

For infected compartments `(E, I, Z)`, the between-host transfer matrix is
`[[α+μ, 0, 0], [-α, ω+γ+μ, 0], [-ξ_E, -ξ_I, δ]]`.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eq. (3))][wang2022multiscale]. -/
noncomputable def Vb (α μ ω γ ξE ξI δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![α + μ, 0, 0; -α, ω + γ + μ, 0; -ξE, -ξI, δ]

/-- **Within-host new-infection matrix.**

For infected compartments `(T*, V)`, the within-host new-infection matrix is
`[[0, κ T₀ / ε], [0, 0]]`, where `T₀ = b / d`; the factor `1 / ε` carries the fast time scale.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eq. (2))][wang2022multiscale]. -/
noncomputable def Fw (ε κ b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, κ * T0 b d / ε; 0, 0]

/-- **Within-host transfer matrix.**

For infected compartments `(T*, V)`, the within-host transfer matrix is
`[[q / ε, 0], [-p / ε, c / ε]]`; the factor `1 / ε` carries the fast time scale.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eq. (3))][wang2022multiscale]. -/
noncomputable def Vw (ε q p c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q / ε, 0; (-p) / ε, c / ε]

/-- **Environmental-intake coupling block.**

The coupling from `(E, I, Z)` to `(T*, V)` has the single nonzero entry `-η'(0) / ε` in the
`V` row and `Z` column; the factor `1 / ε` carries the fast time scale.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eq. (3))][wang2022multiscale]. -/
noncomputable def coupleC (η : ℝ → ℝ) (ε : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, (-deriv η 0) / ε]

/-- **Full new-infection matrix.**

Over `(E, I, Z) ⊕ (T*, V)`, the full new-infection matrix is the block diagonal matrix
`[[Fᵇ, 0], [0, Fʷ]]`, where `Fᵇ` and `Fʷ` are the between-host and within-host blocks.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eq. (2))][wang2022multiscale]. -/
noncomputable def Ffull (βE βI : ℝ → ℝ → ℝ) (βZ : ℝ → ℝ) (Λ μ κ b d : ℝ)
    (ε : ℝ) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
  fromBlocks (Fb βE βI βZ Λ μ) (0 : Matrix (Fin 3) (Fin 2) ℝ)
    (0 : Matrix (Fin 2) (Fin 3) ℝ) (Fw ε κ b d)

/-- **Full transfer matrix.**

Over `(E, I, Z) ⊕ (T*, V)`, the full transfer matrix is the block lower-triangular matrix
`[[Vᵇ, 0], [C, Vʷ]]`, where `Vᵇ`, `Vʷ`, and `C` are the transfer and coupling blocks.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eq. (3))][wang2022multiscale]. -/
noncomputable def Vfull (α μ ω γ ξE ξI δ q p c : ℝ) (η : ℝ → ℝ) (ε : ℝ) :
    Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
  fromBlocks (Vb α μ ω γ ξE ξI δ) (0 : Matrix (Fin 3) (Fin 2) ℝ)
    (coupleC η ε) (Vw ε q p c)

/-- **Disease-free equilibrium.**

In `(S, E, I, R, Z, T, T*, V)` order, the disease-free equilibrium is
`(Λ / μ, 0, 0, 0, 0, b / d, 0, 0)`.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(disease-free equilibrium display before Eq. (2))][wang2022multiscale]. -/
noncomputable def dfe (Λ μ b d : ℝ) : Fin 8 → ℝ :=
  ![S0 Λ μ, 0, 0, 0, 0, T0 b d, 0, 0]

/-- **Multiscale model field.**

For a state `x = (S, E, I, R, Z, T, T*, V)`, the eight components are
`Λ - β_E(V,E) S E - β_I(V,I) S I - β_Z(Z) S Z - μ S`,
`β_E(V,E) S E + β_I(V,I) S I + β_Z(Z) S Z - (α+μ) E`,
`α E - (ω+γ+μ) I`, `γ I - μ R`, `ξ_E E + ξ_I I - δ Z`,
`(b - κ V T - d T) / ε`, `(κ V T - q T*) / ε`, and
`(η(Z) + p T* - c V) / ε`, respectively. The final three components carry the fast time scale.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eq. (1))][wang2022multiscale]. -/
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

/-- **Quasi-steady target-cell level.**

At viral load `V`, the quasi-steady target-cell level is `T = b / (κ V + d)`.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eq. (6))][wang2022multiscale]. -/
noncomputable def qssT (b κ d V : ℝ) : ℝ := b / (κ * V + d)

/-- **Quasi-steady infected-cell level.**

At viral load `V`, the quasi-steady infected-cell level is
`T* = b κ V / (q (κ V + d))`.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eq. (6))][wang2022multiscale]. -/
noncomputable def qssTs (b κ d q V : ℝ) : ℝ := b * κ * V / (q * (κ * V + d))

/-- **Within-host quasi-steady viral-load equation.**

At environmental load `Z`, the quasi-steady viral load `V` satisfies
`c κ V² + (c d - κ η(Z) - b κ p / q) V - d η(Z) = 0`; this definition is its left-hand side.

Source: [X. Wang, S. Wang, J. Wang and L. Rong, *A Multiscale Model of COVID-19 Dynamics*
(Eqs. (7)–(8))][wang2022multiscale]. -/
noncomputable def qssQuad (η : ℝ → ℝ) (c κ d b p q Z V : ℝ) : ℝ :=
  c * κ * V ^ 2 + (c * d - κ * η Z - b * κ * p / q) * V - d * η Z

private noncomputable def qssPoly (c κ d K y V : ℝ) : ℝ :=
  c * κ * V ^ 2 + (c * d - κ * y - K) * V - d * y

private noncomputable def qssDiscriminant (c κ d K y : ℝ) : ℝ :=
  (c * d - κ * y - K) ^ 2 + 4 * c * κ * d * y

private noncomputable def qssPositiveRoot (c κ d K y : ℝ) : ℝ :=
  (-(c * d - κ * y - K) + Real.sqrt (qssDiscriminant c κ d K y)) / (2 * c * κ)

private noncomputable def qssNegativeRoot (c κ d K y : ℝ) : ℝ :=
  (-(c * d - κ * y - K) - Real.sqrt (qssDiscriminant c κ d K y)) / (2 * c * κ)

private theorem qss_sqrt_gt_abs (c κ d K y : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hd : 0 < d) (hy : 0 < y) :
    |c * d - κ * y - K| < Real.sqrt (qssDiscriminant c κ d K y) := by
  have hlt : (c * d - κ * y - K) ^ 2 < qssDiscriminant c κ d K y := by
    have hpos : 0 < 4 * c * κ * d * y := by positivity
    dsimp [qssDiscriminant]
    linarith
  simpa only [Real.sqrt_sq_eq_abs] using
    Real.sqrt_lt_sqrt (sq_nonneg (c * d - κ * y - K)) hlt

private theorem qss_positiveRoot_pos (c κ d K y : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hd : 0 < d) (hy : 0 < y) : 0 < qssPositiveRoot c κ d K y := by
  have hs := qss_sqrt_gt_abs c κ d K y hc hκ hd hy
  have hB : c * d - κ * y - K ≤ |c * d - κ * y - K| := le_abs_self _
  dsimp [qssPositiveRoot]
  apply div_pos
  · linarith
  · positivity

private theorem qss_negativeRoot_neg (c κ d K y : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hd : 0 < d) (hy : 0 < y) : qssNegativeRoot c κ d K y < 0 := by
  have hs := qss_sqrt_gt_abs c κ d K y hc hκ hd hy
  have hB : -(c * d - κ * y - K) ≤ |c * d - κ * y - K| := neg_le_abs _
  dsimp [qssNegativeRoot]
  apply div_neg_of_neg_of_pos
  · linarith
  · positivity

private theorem qssPoly_factor (c κ d K y V : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hd : 0 < d) (hy : 0 ≤ y) :
    qssPoly c κ d K y V = c * κ * (V - qssPositiveRoot c κ d K y) *
      (V - qssNegativeRoot c κ d K y) := by
  have hD : 0 ≤ qssDiscriminant c κ d K y := by
    have hnonneg : 0 ≤ 4 * c * κ * d * y := by positivity
    dsimp [qssDiscriminant]
    nlinarith [sq_nonneg (c * d - κ * y - K)]
  have hs := Real.sq_sqrt hD
  dsimp [qssPoly, qssPositiveRoot, qssNegativeRoot, qssDiscriminant] at hs ⊢
  field_simp [hc.ne', hκ.ne']
  ring_nf at hs ⊢
  nlinarith

private theorem qssPoly_positiveRoot (c κ d K y : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hd : 0 < d) (hy : 0 ≤ y) : qssPoly c κ d K y (qssPositiveRoot c κ d K y) = 0 := by
  rw [qssPoly_factor c κ d K y _ hc hκ hd hy]
  ring

private theorem qssPoly_positive_unique (c κ d K y V : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hd : 0 < d) (hy : 0 < y) (hV : 0 < V) (hQV : qssPoly c κ d K y V = 0) :
    V = qssPositiveRoot c κ d K y := by
  rw [qssPoly_factor c κ d K y V hc hκ hd hy.le] at hQV
  rcases mul_eq_zero.mp hQV with h | h
  · exact sub_eq_zero.mp <|
      (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc.ne' hκ.ne')
  · have hn := qss_negativeRoot_neg c κ d K y hc hκ hd hy
    nlinarith

private theorem lt_qssPositiveRoot_of_qssPoly_neg (c κ d K y V : ℝ) (hc : 0 < c)
    (hκ : 0 < κ) (hd : 0 < d) (hy : 0 < y) (hV : 0 ≤ V)
    (hQ : qssPoly c κ d K y V < 0) : V < qssPositiveRoot c κ d K y := by
  rw [qssPoly_factor c κ d K y V hc hκ hd hy.le] at hQ
  have hn := qss_negativeRoot_neg c κ d K y hc hκ hd hy
  by_contra h
  have hVr : 0 ≤ V - qssPositiveRoot c κ d K y := sub_nonneg.mpr (le_of_not_gt h)
  have hVn : 0 < V - qssNegativeRoot c κ d K y := by linarith
  have hnonneg : 0 ≤ c * κ * (V - qssPositiveRoot c κ d K y) *
      (V - qssNegativeRoot c κ d K y) :=
    mul_nonneg (mul_nonneg (mul_nonneg hc.le hκ.le) hVr) hVn.le
  exact (not_lt_of_ge hnonneg) hQ

private theorem qssRoot_strictMonoOn (η : ℝ → ℝ) (c κ d K : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (hd : 0 < d)
    (hη0 : η 0 = 0) (hηpos : ∀ Z : ℝ, 0 < Z → 0 < η Z)
    (hη_smooth : ContDiff ℝ 2 η)
    (hη'_nonneg : ∀ Z : ℝ, 0 ≤ Z → 0 ≤ deriv η Z)
    (hη'_pos : ∀ Z : ℝ, 0 < Z → 0 < deriv η Z)
    (hη_diff0 : DifferentiableAt ℝ η 0) :
    StrictMonoOn (fun Z => qssPositiveRoot c κ d K (η Z)) (Set.Ioi (0 : ℝ)) := by
  have hηcont : ContinuousOn η (Set.Ici (0 : ℝ)) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx
    · exact hη_diff0.continuousAt.continuousWithinAt
    · exact (differentiableAt_of_deriv_ne_zero (hη'_pos x hx).ne').continuousAt.continuousWithinAt
  have hηmono : MonotoneOn η (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hηcont
      (hη_smooth.differentiable (by norm_num)).differentiableOn (by
        intro x hx
        exact hη'_nonneg x (le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hx)))
  have hηnonneg : ∀ Z : ℝ, 0 ≤ Z → 0 ≤ η Z := by
    intro Z hZ
    rw [← hη0]
    exact hηmono (by simp) hZ hZ
  have hηstrict : StrictMonoOn η (Set.Ici (0 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hηcont (by
      intro x hx
      exact hη'_pos x (by simpa only [interior_Ici, Set.mem_Ioi] using hx))
  intro x hx z hz hxz
  have hηxz : η x < η z := hηstrict hx.le hz.le hxz
  have hfxpos := qss_positiveRoot_pos c κ d K (η x) hc hκ hd (hηpos x hx)
  have hroot := qssPoly_positiveRoot c κ d K (η x) hc hκ hd (hηnonneg x hx.le)
  have hQneg : qssPoly c κ d K (η z) (qssPositiveRoot c κ d K (η x)) < 0 := by
    rw [show qssPoly c κ d K (η z) (qssPositiveRoot c κ d K (η x)) =
      qssPoly c κ d K (η x) (qssPositiveRoot c κ d K (η x)) -
        (κ * qssPositiveRoot c κ d K (η x) + d) * (η z - η x) by
          simp only [qssPoly]
          ring]
    rw [hroot, zero_sub]
    have : 0 < κ * qssPositiveRoot c κ d K (η x) + d := by positivity
    exact neg_neg_of_pos (mul_pos this (sub_pos.mpr hηxz))
  simpa only using lt_qssPositiveRoot_of_qssPoly_neg c κ d K (η z)
    (qssPositiveRoot c κ d K (η x)) hc hκ hd (hηpos z hz) hfxpos.le hQneg

private theorem qssRoot_strictConcaveOn (η : ℝ → ℝ) (c κ d K : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (hd : 0 < d) (hK : 0 < K)
    (hη0 : η 0 = 0) (hηpos : ∀ Z : ℝ, 0 < Z → 0 < η Z)
    (hη_smooth : ContDiff ℝ 2 η)
    (hη'_nonneg : ∀ Z : ℝ, 0 ≤ Z → 0 ≤ deriv η Z)
    (hη''_nonpos : ∀ Z : ℝ, 0 ≤ Z → deriv (deriv η) Z ≤ 0)
    (hη'_pos : ∀ Z : ℝ, 0 < Z → 0 < deriv η Z)
    (hη_diff0 : DifferentiableAt ℝ η 0) :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ))
      (fun Z => qssPositiveRoot c κ d K (η Z)) := by
  let f : ℝ → ℝ := fun Z => qssPositiveRoot c κ d K (η Z)
  change StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) f
  have hfmono : StrictMonoOn f (Set.Ioi (0 : ℝ)) := by
    simpa only [f] using qssRoot_strictMonoOn η c κ d K hc hκ hd hη0 hηpos hη_smooth
      hη'_nonneg hη'_pos hη_diff0
  have hηcont : ContinuousOn η (Set.Ici (0 : ℝ)) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx
    · exact hη_diff0.continuousAt.continuousWithinAt
    · exact (differentiableAt_of_deriv_ne_zero (hη'_pos x hx).ne').continuousAt.continuousWithinAt
  have hηconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) η := by
    apply concaveOn_of_deriv2_nonpos (convex_Ici 0) hηcont
      (hη_smooth.differentiable (by norm_num)).differentiableOn
      hη_smooth.differentiable_deriv_two.differentiableOn
    intro z hz
    change deriv (deriv η) z ≤ 0
    exact hη''_nonpos z (le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hz))
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hzt : 0 < a * x + b * y := by
    simpa only [Set.mem_Ioi, smul_eq_mul] using (convex_Ioi 0) hx hy ha.le hb.le hab
  let Vx := f x
  let Vy := f y
  let Vt := a * Vx + b * Vy
  let Xx := κ * Vx + d
  let Xy := κ * Vy + d
  let yt := a * η x + b * η y
  have hVxpos : 0 < Vx := by
    dsimp [Vx, f]
    exact qss_positiveRoot_pos c κ d K (η x) hc hκ hd (hηpos x hx)
  have hVypos : 0 < Vy := by
    dsimp [Vy, f]
    exact qss_positiveRoot_pos c κ d K (η y) hc hκ hd (hηpos y hy)
  have hVtpos : 0 < Vt := by dsimp [Vt]; positivity
  have hXxpos : 0 < Xx := by dsimp [Xx]; positivity
  have hXypos : 0 < Xy := by dsimp [Xy]; positivity
  have hVne : Vx ≠ Vy := by
    intro h
    apply hxy
    exact hfmono.injOn hx hy h
  have hrootx : qssPoly c κ d K (η x) Vx = 0 := by
    dsimp [Vx, f]
    exact qssPoly_positiveRoot c κ d K (η x) hc hκ hd (hηpos x hx).le
  have hrooty : qssPoly c κ d K (η y) Vy = 0 := by
    dsimp [Vy, f]
    exact qssPoly_positiveRoot c κ d K (η y) hc hκ hd (hηpos y hy).le
  have hrelx : Xx * (c * Vx - η x) = K * Vx := by
    dsimp [Xx, qssPoly] at hrootx ⊢
    nlinarith
  have hrely : Xy * (c * Vy - η y) = K * Vy := by
    dsimp [Xy, qssPoly] at hrooty ⊢
    nlinarith
  have hyx : η x = c * Vx - K * Vx / Xx := by
    field_simp [hXxpos.ne']
    nlinarith [hrelx]
  have hyy : η y = c * Vy - K * Vy / Xy := by
    field_simp [hXypos.ne']
    nlinarith [hrely]
  have hηcombo : yt ≤ η (a * x + b * y) := by
    dsimp [yt]
    simpa only [smul_eq_mul] using hηconc.2 hx.le hy.le ha.le hb.le hab
  have hweighted : Xx * Xy * qssPoly c κ d K yt Vt =
      -K * κ * d * a * b * (Vx - Vy) ^ 2 := by
    dsimp [yt, Vt]
    rw [hyx, hyy, show b = 1 - a by linarith]
    dsimp [Xx, Xy, qssPoly]
    field_simp [hXxpos.ne', hXypos.ne']
    ring
  have hsquare : 0 < (Vx - Vy) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hVne)
  have hrhs : -K * κ * d * a * b * (Vx - Vy) ^ 2 < 0 := by
    have : 0 < K * κ * d * a * b * (Vx - Vy) ^ 2 := by positivity
    nlinarith
  have hQytneg : qssPoly c κ d K yt Vt < 0 := by
    have hmulneg : Xx * Xy * qssPoly c κ d K yt Vt < 0 := by
      rw [hweighted]
      exact hrhs
    by_contra h
    have hnonneg : 0 ≤ Xx * Xy * qssPoly c κ d K yt Vt :=
      mul_nonneg (mul_pos hXxpos hXypos).le (le_of_not_gt h)
    exact (not_lt_of_ge hnonneg) hmulneg
  have hQztle : qssPoly c κ d K (η (a * x + b * y)) Vt ≤
      qssPoly c κ d K yt Vt := by
    have hden : 0 < κ * Vt + d := by positivity
    dsimp [qssPoly]
    nlinarith
  have hQztneg := lt_of_le_of_lt hQztle hQytneg
  have hfinal : Vt < f (a * x + b * y) := by
    dsimp [f]
    exact lt_qssPositiveRoot_of_qssPoly_neg c κ d K (η (a * x + b * y)) Vt hc hκ hd
      (hηpos (a * x + b * y) hzt) hVtpos.le hQztneg
  change a * f x + b * f y < f (a * x + b * y)
  simpa only [Vt] using hfinal

private theorem r0_firstRow_fin3 {F V : Matrix (Fin 3) (Fin 3) ℝ} {R u v : ℝ}
    (hK : F * V⁻¹ = !![R, u, v; 0, 0, 0; 0, 0, 0]) (hR : 0 ≤ R) :
    R0 F V = R := by
  have hσ : spectrum ℂ ((F * V⁻¹).map (algebraMap ℝ ℂ)) = {(R : ℂ), 0} := by
    rw [hK]
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
    have hd : (Matrix.scalar (Fin 3) z -
        (!![R, u, v; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).map
          (algebraMap ℝ ℂ)).det = (z - R) * z * z := by
      simp [Matrix.det_fin_three, Matrix.scalar_apply, Matrix.diagonal, Matrix.map_apply]
    rw [hd]
    simp [mul_eq_zero, sub_eq_zero]
  rw [R0, spectralRadius, quasispectrum_eq_spectrum_union_zero, hσ]
  simp only [Set.insert_union, iSup_insert, iSup_singleton, sup_idem]
  change (↑‖(R : ℂ)‖₊ ⊔ ↑‖(0 : ℂ)‖₊ : ℝ≥0∞).toReal = R
  simp only [nnNorm_zero, ENNReal.coe_zero]
  rw [max_eq_left zero_le, ENNReal.coe_toReal]
  change ‖(R : ℂ)‖ = R
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]

private theorem r0_firstRow_fin2 {F V : Matrix (Fin 2) (Fin 2) ℝ} {R u : ℝ}
    (hK : F * V⁻¹ = !![R, u; 0, 0]) (hR : 0 ≤ R) : R0 F V = R := by
  have hσ : spectrum ℂ ((F * V⁻¹).map (algebraMap ℝ ℂ)) = {(R : ℂ), 0} := by
    rw [hK]
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
    have hd : (Matrix.scalar (Fin 2) z -
        (!![R, u; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)).det =
        (z - R) * z := by
      simp [Matrix.det_fin_two, Matrix.scalar_apply, Matrix.diagonal, Matrix.map_apply]
    rw [hd]
    simp [mul_eq_zero, sub_eq_zero]
  rw [R0, spectralRadius, quasispectrum_eq_spectrum_union_zero, hσ]
  simp only [Set.insert_union, iSup_insert, iSup_singleton, sup_idem]
  change (↑‖(R : ℂ)‖₊ ⊔ ↑‖(0 : ℂ)‖₊ : ℝ≥0∞).toReal = R
  simp only [nnNorm_zero, ENNReal.coe_zero]
  rw [max_eq_left zero_le, ENNReal.coe_toReal]
  change ‖(R : ℂ)‖ = R
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]

private theorem Vb_inverse (α μ ω γ ξE ξI δ : ℝ)
    (hA : α + μ ≠ 0) (hB : ω + γ + μ ≠ 0) (hδ : δ ≠ 0) :
    (Vb α μ ω γ ξE ξI δ)⁻¹ =
      !![1 / (α + μ), 0, 0;
         α / ((α + μ) * (ω + γ + μ)), 1 / (ω + γ + μ), 0;
         (ξE * (ω + γ + μ) + ξI * α) /
           ((α + μ) * (ω + γ + μ) * δ), ξI / ((ω + γ + μ) * δ), 1 / δ] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Vb, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

private theorem between_formula (βE βI : ℝ → ℝ → ℝ) (βZ : ℝ → ℝ)
    (Λ μ α ω γ ξE ξI δ : ℝ)
    (hΛ : 0 < Λ) (hμ : 0 < μ) (hα : 0 < α) (hω : 0 < ω) (hγ : 0 < γ)
    (hξE : 0 ≤ ξE) (hξI : 0 ≤ ξI) (hδ : 0 < δ)
    (hβE : 0 < βE 0 0) (hβI : 0 < βI 0 0) (hβZ : 0 < βZ 0) :
    R0 (Fb βE βI βZ Λ μ) (Vb α μ ω γ ξE ξI δ) =
      R0E βE Λ μ α + R0I βI Λ μ α ω γ + R0Z βZ Λ μ α ω γ ξE ξI δ := by
  let A := α + μ
  let B := ω + γ + μ
  let R := R0E βE Λ μ α + R0I βI Λ μ α ω γ +
    R0Z βZ Λ μ α ω γ ξE ξI δ
  let u := βI 0 0 * S0 Λ μ / B + βZ 0 * S0 Λ μ * ξI / (B * δ)
  let v := βZ 0 * S0 Λ μ / δ
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hS : 0 < S0 Λ μ := div_pos hΛ hμ
  have hR : 0 ≤ R := by
    dsimp [R, R0E, R0I, R0Z]
    positivity
  apply r0_firstRow_fin3 (R := R) (u := u) (v := v) _ hR
  rw [Vb_inverse α μ ω γ ξE ξI δ hA.ne' hB.ne' hδ.ne']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fb, R, u, v, B, R0E, R0I, R0Z, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals field_simp
  ring

private theorem Vw_inverse (ε q p c : ℝ) (hε : ε ≠ 0) (hq : q ≠ 0) (hc : c ≠ 0) :
    (Vw ε q p c)⁻¹ = !![ε / q, 0; p * ε / (q * c), ε / c] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Vw, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals field_simp
  ring

private theorem within_formula (ε κ b d q p c : ℝ)
    (hε : 0 < ε) (hκ : 0 < κ) (hb : 0 < b) (hd : 0 < d)
    (hq : 0 < q) (hp : 0 < p) (hc : 0 < c) :
    R0 (Fw ε κ b d) (Vw ε q p c) = R0W κ p b c q d := by
  let R := R0W κ p b c q d
  let u := κ * T0 b d / c
  have hR : 0 ≤ R := by dsimp [R, R0W]; positivity
  apply r0_firstRow_fin2 (R := R) (u := u) _ hR
  rw [Vw_inverse ε q p c hε.ne' hq.ne' hc.ne']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fw, R, u, R0W, T0, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals field_simp

private theorem spectralRadius_fromBlocks_zero₁₂ {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ) :
    spectralRadius ℂ ((fromBlocks A 0 C D).map (algebraMap ℝ ℂ)) =
      max (spectralRadius ℂ (A.map (algebraMap ℝ ℂ)))
        (spectralRadius ℂ (D.map (algebraMap ℝ ℂ))) := by
  classical
  simp only [spectralRadius, quasispectrum_eq_spectrum_union_zero]
  have hs : spectrum ℂ ((fromBlocks A 0 C D).map (algebraMap ℝ ℂ)) =
      spectrum ℂ (A.map (algebraMap ℝ ℂ)) ∪ spectrum ℂ (D.map (algebraMap ℝ ℂ)) := by
    ext z
    simp only [Set.mem_union, mem_spectrum_fromBlocks_zero₁₂]
  rw [hs]
  simp only [Set.mem_union, iSup_or, iSup_sup_eq, iSup_singleton, nnNorm_zero,
    ENNReal.coe_zero, zero_sup, sup_comm]

private theorem spectralRadius_matrix_ne_top {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    spectralRadius ℂ M ≠ ⊤ := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm M)

private theorem Vfull_inverse (α μ ω γ ξE ξI δ q p c : ℝ) (η : ℝ → ℝ) (ε : ℝ)
    (hb : IsUnit (Vb α μ ω γ ξE ξI δ)) (hw : IsUnit (Vw ε q p c)) :
    (Vfull α μ ω γ ξE ξI δ q p c η ε)⁻¹ =
      fromBlocks (Vb α μ ω γ ξE ξI δ)⁻¹ 0
        (-((Vw ε q p c)⁻¹ * coupleC η ε * (Vb α μ ω γ ξE ξI δ)⁻¹))
        (Vw ε q p c)⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Vfull, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).1 hb), Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).1 hw)]

private theorem full_formula (βE βI : ℝ → ℝ → ℝ) (βZ η : ℝ → ℝ)
    (Λ μ α ω γ ξE ξI δ b κ d q p c ε : ℝ)
    (hμ : 0 < μ) (hα : 0 < α) (hω : 0 < ω) (hγ : 0 < γ)
    (hδ : 0 < δ) (hq : 0 < q) (hc : 0 < c) (hε : 0 < ε) :
    R0 (Ffull βE βI βZ Λ μ κ b d ε) (Vfull α μ ω γ ξE ξI δ q p c η ε) =
      max (R0 (Fb βE βI βZ Λ μ) (Vb α μ ω γ ξE ξI δ))
        (R0 (Fw ε κ b d) (Vw ε q p c)) := by
  have hbU : IsUnit (Vb α μ ω γ ξE ξI δ) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      show (Vb α μ ω γ ξE ξI δ).det = (α + μ) * (ω + γ + μ) * δ by
        simp [Vb, Matrix.det_fin_three]]
    exact mul_ne_zero
      (mul_ne_zero (ne_of_gt (add_pos hα hμ)) (ne_of_gt (add_pos (add_pos hω hγ) hμ)))
      hδ.ne'
  have hwU : IsUnit (Vw ε q p c) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      show (Vw ε q p c).det = (q / ε) * (c / ε) by simp [Vw, Matrix.det_fin_two]]
    exact mul_ne_zero (div_ne_zero hq.ne' hε.ne') (div_ne_zero hc.ne' hε.ne')
  have hK :
      Ffull βE βI βZ Λ μ κ b d ε * (Vfull α μ ω γ ξE ξI δ q p c η ε)⁻¹ =
        fromBlocks
          (Fb βE βI βZ Λ μ * (Vb α μ ω γ ξE ξI δ)⁻¹) 0
          (-(Fw ε κ b d * (Vw ε q p c)⁻¹ * coupleC η ε *
            (Vb α μ ω γ ξE ξI δ)⁻¹))
          (Fw ε κ b d * (Vw ε q p c)⁻¹) := by
    rw [Vfull_inverse α μ ω γ ξE ξI δ q p c η ε hbU hwU, Ffull,
      Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  simp only [R0, hK, spectralRadius_fromBlocks_zero₁₂,
    ENNReal.toReal_max (spectralRadius_matrix_ne_top _)
      (spectralRadius_matrix_ne_top _)]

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
theorem multiscale_R0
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
            ∧ η Z + p * qssTs b κ d q (f Z) - c * f Z = 0 := by
  let K := b * κ * p / q
  let f : ℝ → ℝ := fun Z => qssPositiveRoot c κ d K (η Z)
  have hK : 0 < K := by dsimp [K]; positivity
  have hfmono : StrictMonoOn f (Set.Ioi (0 : ℝ)) := by
    simpa only [f] using qssRoot_strictMonoOn η c κ d K hc hκ hd hη0 hηpos hη_smooth
      hη'_nonneg hη'_pos hη_diff0
  have hfconc : StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) f := by
    simpa only [f] using qssRoot_strictConcaveOn η c κ d K hc hκ hd hK hη0 hηpos
      hη_smooth hη'_nonneg hη''_nonpos hη'_pos hη_diff0
  refine ⟨?_, between_formula βE βI βZ Λ μ α ω γ ξE ξI δ hΛ hμ hα hω hγ hξE
    hξI hδ hβE hβI hβZ, within_formula ε κ b d q p c hε hκ hb hd hq hp hc,
    full_formula βE βI βZ η Λ μ α ω γ ξE ξI δ b κ d q p c ε hμ hα hω hγ hδ
      hq hc hε, ?_⟩
  · funext i
    fin_cases i <;> simp [modelField, dfe, S0, T0, hη0]
    all_goals try simp only [hε.ne', or_false]
    all_goals field_simp [hμ.ne', hd.ne']
    all_goals ring
  · refine ⟨f, ?_, hfmono, hfconc, ?_⟩
    · intro Z hZ
      have hy := hηpos Z hZ
      refine ⟨?_, ?_, ?_⟩
      · dsimp [f]
        exact qss_positiveRoot_pos c κ d K (η Z) hc hκ hd hy
      · have hroot := qssPoly_positiveRoot c κ d K (η Z) hc hκ hd hy.le
        simpa only [f, K, qssQuad, qssPoly] using hroot
      · intro V hV hroot
        have hroot' : qssPoly c κ d K (η Z) V = 0 := by
          simpa only [K, qssQuad, qssPoly] using hroot
        simpa only [f] using qssPoly_positive_unique c κ d K (η Z) V hc hκ hd hy hV hroot'
    · intro Z hZ
      have hVpos : 0 < f Z := by
        dsimp [f]
        exact qss_positiveRoot_pos c κ d K (η Z) hc hκ hd (hηpos Z hZ)
      have hden : κ * f Z + d ≠ 0 := ne_of_gt (by positivity)
      have hroot : qssQuad η c κ d b p q Z (f Z) = 0 := by
        have := qssPoly_positiveRoot c κ d K (η Z) hc hκ hd (hηpos Z hZ).le
        simpa only [f, K, qssQuad, qssPoly] using this
      refine ⟨?_, ?_, ?_⟩
      · dsimp [qssT]
        field_simp [hden]
        ring
      · dsimp [qssT, qssTs]
        field_simp [hden, hq.ne']
        ring
      · dsimp [qssTs]
        field_simp [hden, hq.ne']
        dsimp [qssQuad] at hroot
        field_simp [hq.ne'] at hroot
        ring_nf at hroot ⊢
        nlinarith

end WantedExt.Biology.MultiscaleR0
