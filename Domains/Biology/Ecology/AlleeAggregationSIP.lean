/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.Analysis.ODE.ScalarLinearNonnegativity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An eco-epidemiological model with Allee effect and prey aggregation

Susceptible prey `S`, infected prey `I` and predators `P` follow

  `S' = a₀ S (1 - (S + I) / K) (S - L) - d₀ Sʳ P - e₀ S I`,
  `I' = -a₁ I + e₀ S I - d₁ I P`,
  `P' = -a₂ P + d₂ Sʳ P + d₃ I P`

(`Params`, `Params.fieldAt`, `Params.field`, `Params.IsSolution`) with the Allee threshold
`-K < L < K` (`IsAllee`: a weak Allee effect for `L ≤ 0`, a strong one for `0 < L < K`) and the
aggregation exponent `0 < r < 1`: only the sublinear amount `Sʳ` of susceptible prey is exposed to
predation. The aggregation term is read as `0` for `S < 0`, so that the field is defined on `ℝ³`.

## Main definitions

* `Params`, `Params.field`, `Params.IsSolution`: the model and its solutions on `[0, ∞)`.
* `Params.IsCoexistenceEquilibrium`, `Params.coexistenceI`, `Params.coexistenceP`: the equilibria
  with all densities positive and the values of `I` and `P` there.
* `jac`, `dL`, `mixed`, `hess`, `IsSimpleZeroPoint`: the derivatives of a family of vector fields
  in the criteria of Sotomayor's theorem and the simple zero eigenvalue.
* `HasSaddleNodeBifurcation`, `HasTranscriticalBifurcation`, `HasHopfBifurcation`: the three
  bifurcations of the family of vector fields at an equilibrium.

## Main results

* `Params.IsSolution.nonneg`: solutions with nonnegative initial densities stay nonnegative.
* `Params.coexistence_formulas`, `Params.coexistence_window_iff`: the values of `I*` and `P*` at a
  coexistence equilibrium and the window of `S*` in which both are positive.

## References

* K. Antwi-Fordjour, Z. Overton and D. Lee, *Dynamics of diseased-impacted prey populations:
  defense and Allee effect mechanisms*, The European Physical Journal Plus 140 (2025), 675,
  <https://doi.org/10.1140/epjp/s13360-025-06611-7>; preprint arXiv:2505.01952v1, whose numbering
  is used: Theorems 3.1, 3.2, 4.4, 5.1–5.3 and 6.1.
-/

@[expose] public section

open Filter Topology Set
open scoped Matrix

namespace Domains.Biology.Ecology.AlleeAggregationSIP

/-- The **positive parameters** of the model other than the Allee threshold: the growth rate `a₀`
and carrying capacity `K` of the susceptible prey, the death rates `a₁`, `a₂` of the infected prey
and the predators, the transmission rate `e₀`, the attack rates `d₀`, `d₁` of the predators on
susceptible and infected prey, the conversion efficiencies `d₂`, `d₃`, and the aggregation
exponent `0 < r < 1`.

Source: Antwi-Fordjour–Overton–Lee (2025), Section 2, model (1). -/
structure Params where
  /-- Growth rate of the susceptible prey. -/
  a₀ : ℝ
  /-- Carrying capacity of the prey. -/
  K : ℝ
  /-- Death rate of the infected prey. -/
  a₁ : ℝ
  /-- Death rate of the predators. -/
  a₂ : ℝ
  /-- Transmission rate. -/
  e₀ : ℝ
  /-- Attack rate on susceptible prey. -/
  d₀ : ℝ
  /-- Attack rate on infected prey. -/
  d₁ : ℝ
  /-- Conversion efficiency of susceptible prey into predators. -/
  d₂ : ℝ
  /-- Conversion efficiency of infected prey into predators. -/
  d₃ : ℝ
  /-- Aggregation exponent. -/
  r : ℝ
  /-- The growth rate is positive. -/
  a₀_pos : 0 < a₀
  /-- The carrying capacity is positive. -/
  K_pos : 0 < K
  /-- The death rate of the infected prey is positive. -/
  a₁_pos : 0 < a₁
  /-- The death rate of the predators is positive. -/
  a₂_pos : 0 < a₂
  /-- The transmission rate is positive. -/
  e₀_pos : 0 < e₀
  /-- The attack rate on susceptible prey is positive. -/
  d₀_pos : 0 < d₀
  /-- The attack rate on infected prey is positive. -/
  d₁_pos : 0 < d₁
  /-- The conversion efficiency of susceptible prey is positive. -/
  d₂_pos : 0 < d₂
  /-- The conversion efficiency of infected prey is positive. -/
  d₃_pos : 0 < d₃
  /-- The aggregation exponent is positive. -/
  r_pos : 0 < r
  /-- The aggregation exponent is less than one. -/
  r_lt_one : r < 1

namespace Params

variable (p : Params)

/-- The **Allee threshold** `L` is in `(-K, K)`: a weak Allee effect for `L ≤ 0` and a strong one
for `0 < L < K`.

Source: Antwi-Fordjour–Overton–Lee (2025), Section 2. -/
def IsAllee (L : ℝ) : Prop :=
  -p.K < L ∧ L < p.K

/-- **Vector field of the model** with the Allee threshold `L`: at the state `x = (S, I, P)`, the
vector with the components
`a₀ S (1 - (S + I) / K) (S - L) - d₀ Sʳ P - e₀ S I`, `-a₁ I + e₀ S I - d₁ I P` and
`-a₂ P + d₂ Sʳ P + d₃ I P`, for all real `S, I, P`, with `Sʳ` read as `0` for `S < 0`.

Source: Antwi-Fordjour–Overton–Lee (2025), Section 2, model (1). -/
noncomputable def field (L : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p.a₀ * x 0 * (1 - (x 0 + x 1) / p.K) * (x 0 - L) - p.d₀ * max (x 0) 0 ^ p.r * x 2 -
      p.e₀ * x 0 * x 1,
    -(p.a₁ * x 1) + p.e₀ * x 0 * x 1 - p.d₁ * x 1 * x 2,
    -(p.a₂ * x 2) + p.d₂ * max (x 0) 0 ^ p.r * x 2 + p.d₃ * x 1 * x 2]

/-- `z` is a **solution** of the model with the Allee threshold `L` on `[0, ∞)`:
`z'(t) = field L (z t)` for every `t ≥ 0`, the derivative at `t = 0` being two-sided.

Source: Antwi-Fordjour–Overton–Lee (2025), model (1) and Theorem 3.1. -/
def IsSolution (L : ℝ) (z : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt z (p.field L (z t)) t

/-- A **coexistence equilibrium** of the model with the Allee threshold `L`: all three densities
are positive and the vector field vanishes.

Source: Antwi-Fordjour–Overton–Lee (2025), Section 4. -/
def IsCoexistenceEquilibrium (L : ℝ) (x : Fin 3 → ℝ) : Prop :=
  0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ p.field L x = 0

/-- The density of infected prey `(a₂ - d₂ Sʳ) / d₃` of a coexistence equilibrium with the
susceptible density `S`.

Source: Antwi-Fordjour–Overton–Lee (2025), Section 4. -/
noncomputable def coexistenceI (S : ℝ) : ℝ :=
  (p.a₂ - p.d₂ * S ^ p.r) / p.d₃

/-- The density of predators `(e₀ S - a₁) / d₁` of a coexistence equilibrium with the susceptible
density `S`.

Source: Antwi-Fordjour–Overton–Lee (2025), Section 4. -/
noncomputable def coexistenceP (S : ℝ) : ℝ :=
  (p.e₀ * S - p.a₁) / p.d₁

/-- The susceptible density `S₂ = a₁ / e₀` of the predator-free equilibrium with infected prey.

Source: Antwi-Fordjour–Overton–Lee (2025), Section 4 and Theorem 5.1. -/
noncomputable def predatorFreeS : ℝ :=
  p.a₁ / p.e₀

/-- The density of infected prey of the predator-free equilibrium with the Allee threshold `L`:
`I₂(L) = a₀ (S₂ - L) (1 - S₂ / K) / (a₀ (S₂ - L) / K + e₀)`, with `S₂ = a₁ / e₀`.

Source: Antwi-Fordjour–Overton–Lee (2025), Section 4 and Theorem 5.1 (derived here). -/
noncomputable def predatorFreeI (L : ℝ) : ℝ :=
  p.a₀ * (p.predatorFreeS - L) * (1 - p.predatorFreeS / p.K) /
    (p.a₀ * (p.predatorFreeS - L) / p.K + p.e₀)

/-- The **branch of predator-free equilibria** `E₂(L) = (S₂, I₂(L), 0)`.

Source: Antwi-Fordjour–Overton–Lee (2025), Section 4 and Theorem 5.1. -/
noncomputable def predatorFree (L : ℝ) : Fin 3 → ℝ :=
  ![p.predatorFreeS, p.predatorFreeI L, 0]

variable {p} {L : ℝ} {z : ℝ → Fin 3 → ℝ} {x : Fin 3 → ℝ}

theorem IsSolution.hasDerivAt_apply (hz : p.IsSolution L z) (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => z s i) (p.field L (z t) i) t :=
  hasDerivAt_pi.1 (hz t ht) i

/-- **Nonnegativity of solutions.** Every solution `(S, I, P)` on `[0, ∞)` with
`S(0), I(0), P(0) ≥ 0` has `S(t), I(t), P(t) ≥ 0` for every `t ≥ 0`.

Source: Antwi-Fordjour–Overton–Lee (2025), Theorem 3.1; the proof, by the scalar linear equations
solved by the three densities, is derived here. -/
theorem IsSolution.nonneg (hz : p.IsSolution L z) (h0 : ∀ i, 0 ≤ z 0 i) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 3) : 0 ≤ z t i := by
  have hc : ∀ i : Fin 3, ContinuousOn (fun s => z s i) (Ici 0) := fun i s hs =>
    (hz.hasDerivAt_apply i hs).continuousAt.continuousWithinAt
  have hmax : ContinuousOn (fun s => max (z s 0) 0) (Ici 0) :=
    Continuous.comp_continuousOn (g := fun u : ℝ => max u 0) (by fun_prop) (hc 0)
  have hrc : ContinuousOn (fun s => max (z s 0) 0 ^ p.r) (Ici 0) :=
    hmax.rpow_const fun _ _ => Or.inr p.r_pos.le
  have hP : ∀ s, 0 ≤ s → 0 ≤ z s 2 := fun s hs =>
    MathlibExt.Analysis.ODE.ScalarLinearNonnegativity.nonneg_of_hasDerivAt_eq_mul_add
      (h := fun _ => 0) (g := fun s => -p.a₂ + p.d₂ * max (z s 0) 0 ^ p.r + p.d₃ * z s 1)
      (fun s hs => by
        convert hz.hasDerivAt_apply 2 hs using 1
        simp [field]
        ring)
      ((continuousOn_const.add (continuousOn_const.mul hrc)).add (continuousOn_const.mul (hc 1)))
      (fun _ _ _ => rfl) (h0 2) hs
  have hI : ∀ s, 0 ≤ s → 0 ≤ z s 1 := fun s hs =>
    MathlibExt.Analysis.ODE.ScalarLinearNonnegativity.nonneg_of_hasDerivAt_eq_mul_add
      (h := fun _ => 0) (g := fun s => -p.a₁ + p.e₀ * z s 0 - p.d₁ * z s 2)
      (fun s hs => by
        convert hz.hasDerivAt_apply 1 hs using 1
        simp [field]
        ring)
      (((continuousOn_const.add (continuousOn_const.mul (hc 0)))).sub
        (continuousOn_const.mul (hc 2)))
      (fun _ _ _ => rfl) (h0 1) hs
  have hS : ∀ s, 0 ≤ s → 0 ≤ z s 0 := fun s hs =>
    MathlibExt.Analysis.ODE.ScalarLinearNonnegativity.nonneg_of_hasDerivAt_eq_mul_add
      (h := fun s => -(p.d₀ * max (z s 0) 0 ^ p.r * z s 2))
      (g := fun s => p.a₀ * (1 - (z s 0 + z s 1) / p.K) * (z s 0 - L) - p.e₀ * z s 1)
      (fun s hs => by
        convert hz.hasDerivAt_apply 0 hs using 1
        simp [field]
        ring)
      (((continuousOn_const.mul (continuousOn_const.sub (((hc 0).add (hc 1)).div_const _))).mul
        ((hc 0).sub continuousOn_const)).sub (continuousOn_const.mul (hc 1)))
      (fun s _ hle => by simp [max_eq_right hle, Real.zero_rpow p.r_pos.ne']) (h0 0) hs
  fin_cases i
  · exact hS t ht
  · exact hI t ht
  · exact hP t ht

/-- **The values of `I` and `P` at a coexistence equilibrium.** At a coexistence equilibrium
`x = (S*, I*, P*)`, `I* = (a₂ - d₂ (S*)ʳ) / d₃` and `P* = (e₀ S* - a₁) / d₁`.

Source: Antwi-Fordjour–Overton–Lee (2025), Section 4 (derived here). -/
theorem coexistence_formulas (hx : p.IsCoexistenceEquilibrium L x) :
    x 1 = p.coexistenceI (x 0) ∧ x 2 = p.coexistenceP (x 0) := by
  obtain ⟨hS, hI, hP, hf⟩ := hx
  have h1 : -(p.a₁ * x 1) + p.e₀ * x 0 * x 1 - p.d₁ * x 1 * x 2 = 0 := by
    have := congrFun hf 1
    simpa [field] using this
  have h2 : -(p.a₂ * x 2) + p.d₂ * x 0 ^ p.r * x 2 + p.d₃ * x 1 * x 2 = 0 := by
    have := congrFun hf 2
    simpa [field, max_eq_left hS.le] using this
  have h2' : x 2 * (-p.a₂ + p.d₂ * x 0 ^ p.r + p.d₃ * x 1) = 0 := by linarith
  have h1' : x 1 * (-p.a₁ + p.e₀ * x 0 - p.d₁ * x 2) = 0 := by linarith
  have e2 : -p.a₂ + p.d₂ * x 0 ^ p.r + p.d₃ * x 1 = 0 :=
    (mul_eq_zero.mp h2').resolve_left hP.ne'
  have e1 : -p.a₁ + p.e₀ * x 0 - p.d₁ * x 2 = 0 := (mul_eq_zero.mp h1').resolve_left hI.ne'
  constructor
  · unfold coexistenceI
    field_simp [p.d₃_pos.ne']
    linarith
  · unfold coexistenceP
    field_simp [p.d₁_pos.ne']
    linarith

/-- **The coexistence window.** For `S > 0` the values `I = (a₂ - d₂ Sʳ) / d₃` and
`P = (e₀ S - a₁) / d₁` are both positive exactly when `a₁ / e₀ < S < (a₂ / d₂) ^ (1 / r)`.

Source: Antwi-Fordjour–Overton–Lee (2025), Section 4 (derived here). -/
theorem coexistence_window_iff {S : ℝ} (hS : 0 < S) :
    (0 < p.coexistenceI S ∧ 0 < p.coexistenceP S) ↔
      p.a₁ / p.e₀ < S ∧ S < (p.a₂ / p.d₂) ^ (1 / p.r) := by
  have hr := p.r_pos
  have h3 : S < (p.a₂ / p.d₂) ^ (1 / p.r) ↔ S ^ p.r < p.a₂ / p.d₂ := by
    rw [one_div]
    exact Real.lt_rpow_inv_iff_of_pos hS.le (div_pos p.a₂_pos p.d₂_pos).le hr
  rw [h3]
  unfold coexistenceI coexistenceP
  rw [div_pos_iff_of_pos_right p.d₃_pos, div_pos_iff_of_pos_right p.d₁_pos, div_lt_iff₀ p.e₀_pos,
    lt_div_iff₀ p.d₂_pos]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- **`E₂(L)` is an equilibrium** whenever `I₂(L) ≠ 0`, that is whenever the denominator in
`predatorFreeI` is nonzero and the numerator does not vanish.

Source: Antwi-Fordjour–Overton–Lee (2025), Section 4 (derived here). -/
theorem field_predatorFree (hI : p.predatorFreeI L ≠ 0) : p.field L (p.predatorFree L) = 0 := by
  have hK := p.K_pos
  have he := p.e₀_pos
  have hden : p.a₀ * (p.predatorFreeS - L) / p.K + p.e₀ ≠ 0 := by
    intro h
    apply hI
    unfold predatorFreeI
    rw [h, div_zero]
  have hI' : p.predatorFreeI L * (p.a₀ * (p.predatorFreeS - L) / p.K + p.e₀) =
      p.a₀ * (p.predatorFreeS - L) * (1 - p.predatorFreeS / p.K) := by
    unfold predatorFreeI
    exact div_mul_cancel₀ _ hden
  have key : p.a₀ * (1 - (p.predatorFreeS + p.predatorFreeI L) / p.K) * (p.predatorFreeS - L) =
      p.e₀ * p.predatorFreeI L := by
    have : p.a₀ * (1 - (p.predatorFreeS + p.predatorFreeI L) / p.K) * (p.predatorFreeS - L) -
        p.e₀ * p.predatorFreeI L =
        p.a₀ * (p.predatorFreeS - L) * (1 - p.predatorFreeS / p.K) -
          p.predatorFreeI L * (p.a₀ * (p.predatorFreeS - L) / p.K + p.e₀) := by
      ring
    rw [hI'] at this
    linarith
  have e0 : p.predatorFree L 0 = p.predatorFreeS := rfl
  have e1 : p.predatorFree L 1 = p.predatorFreeI L := rfl
  have e2 : p.predatorFree L 2 = 0 := rfl
  have f0 : ∀ x : Fin 3 → ℝ, p.field L x 0 = p.a₀ * x 0 * (1 - (x 0 + x 1) / p.K) * (x 0 - L) -
      p.d₀ * max (x 0) 0 ^ p.r * x 2 - p.e₀ * x 0 * x 1 := fun x => rfl
  have f1 : ∀ x : Fin 3 → ℝ, p.field L x 1 =
      -(p.a₁ * x 1) + p.e₀ * x 0 * x 1 - p.d₁ * x 1 * x 2 := fun x => rfl
  have f2 : ∀ x : Fin 3 → ℝ, p.field L x 2 =
      -(p.a₂ * x 2) + p.d₂ * max (x 0) 0 ^ p.r * x 2 + p.d₃ * x 1 * x 2 := fun x => rfl
  have hea : p.e₀ * p.predatorFreeS = p.a₁ := by
    unfold predatorFreeS
    field_simp
  ext i
  fin_cases i
  · change p.field L (p.predatorFree L) 0 = 0
    rw [f0, e0, e1, e2]
    have : p.a₀ * p.predatorFreeS * (1 - (p.predatorFreeS + p.predatorFreeI L) / p.K) *
        (p.predatorFreeS - L) = p.predatorFreeS * (p.e₀ * p.predatorFreeI L) := by
      rw [← key]; ring
    rw [this]
    ring
  · change p.field L (p.predatorFree L) 1 = 0
    rw [f1, e0, e1, e2]
    linear_combination (p.predatorFreeI L) * hea
  · change p.field L (p.predatorFree L) 2 = 0
    rw [f2, e2]
    ring

end Params

/-! ### Derivatives of a family of vector fields and bifurcations -/

section Bifurcations

/-- The **Jacobian matrix** of `x ↦ W L x` at `x`: the entry `(i, j)` is the `i`-th component of
the derivative of `W L` at `x` in the direction of the `j`-th coordinate. -/
noncomputable def jac (W : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (L : ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => fderiv ℝ (W L) x (Pi.single j 1) i

/-- The **derivative `W_L = ∂W/∂L`** of the family at `(x, L)`. -/
noncomputable def dL (W : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (L : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  deriv (fun l => W l x) L

/-- The **mixed derivative `DW_L(x, L) U`**: the derivative in `L` of `D W (x, L) U`. -/
noncomputable def mixed (W : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (L : ℝ) (x U : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  deriv (fun l => fderiv ℝ (W l) x U) L

/-- The **second derivative `D²W(x, L)(U, U)`** of `W L` at `x`. -/
noncomputable def hess (W : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (L : ℝ) (x U : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  fderiv ℝ (fun y => fderiv ℝ (W L) y U) x U

/-- `x` is an equilibrium of `W L` at which the Jacobian matrix has a **simple zero eigenvalue and
no other eigenvalue on the imaginary axis**, with the right null vector `U` and the left null
vector `V` (both nonzero). -/
structure IsSimpleZeroPoint (W : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (L : ℝ) (x U V : Fin 3 → ℝ) :
    Prop where
  /-- `x` is an equilibrium. -/
  equilibrium : W L x = 0
  /-- `U` is a nonzero right null vector. -/
  right : U ≠ 0 ∧ jac W L x *ᵥ U = 0
  /-- `V` is a nonzero left null vector. -/
  left : V ≠ 0 ∧ V ᵥ* jac W L x = 0
  /-- The eigenvalue `0` is simple. -/
  simple : Polynomial.rootMultiplicity 0 (jac W L x).charpoly = 1
  /-- No other eigenvalue is on the imaginary axis. -/
  others : ∀ z : ℂ, z ≠ 0 → Polynomial.aeval z (jac W L x).charpoly = 0 → z.re ≠ 0

/-- The family `W` undergoes a **saddle-node bifurcation** at `(E₀, L₀)` (the conclusion of
Sotomayor's theorem, L. Perko, *Differential Equations and Dynamical Systems*, §4.2, Theorem 1):
the equilibria near
`(E₀, L₀)` form a `C²` curve `s ↦ (γ s, ℓ s)` through it, tangent to `L = L₀` (`ℓ' 0 = 0`,
`ℓ'' 0 ≠ 0`, `γ' 0 ≠ 0`), so that on one side of `L₀` there are no equilibria near `E₀` and on the
other two. -/
def HasSaddleNodeBifurcation (W : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (E₀ : Fin 3 → ℝ) (L₀ : ℝ) :
    Prop :=
  ∃ (γ : ℝ → Fin 3 → ℝ) (ℓ : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ 2 γ ∧ ContDiff ℝ 2 ℓ ∧
    γ 0 = E₀ ∧ ℓ 0 = L₀ ∧ deriv ℓ 0 = 0 ∧ deriv (deriv ℓ) 0 ≠ 0 ∧ deriv γ 0 ≠ 0 ∧
    (∀ s ∈ Ioo (-δ) δ, W (ℓ s) (γ s) = 0) ∧
    ∃ N ∈ 𝓝 (E₀, L₀), ∀ (y : Fin 3 → ℝ) (L : ℝ), (y, L) ∈ N → W L y = 0 →
      ∃ s ∈ Ioo (-δ) δ, y = γ s ∧ L = ℓ s

/-- The family `W` undergoes a **transcritical bifurcation** at `(E₀, L₀)` (the conclusion of
Sotomayor's theorem, L. Perko, *Differential Equations and Dynamical Systems*, §4.2, Theorem 2):
the equilibria near
`(E₀, L₀)` form two `C¹` branches `x₁`, `x₂` of equilibria of `W L`, defined for `L` near `L₀`,
that cross transversally at `(E₀, L₀)` (`x₁ L₀ = x₂ L₀ = E₀`, `x₁' L₀ ≠ x₂' L₀`). -/
def HasTranscriticalBifurcation (W : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (E₀ : Fin 3 → ℝ) (L₀ : ℝ) :
    Prop :=
  ∃ (x₁ x₂ : ℝ → Fin 3 → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ 1 x₁ ∧ ContDiff ℝ 1 x₂ ∧
    x₁ L₀ = E₀ ∧ x₂ L₀ = E₀ ∧ deriv x₁ L₀ ≠ deriv x₂ L₀ ∧
    (∀ L ∈ Ioo (L₀ - δ) (L₀ + δ), W L (x₁ L) = 0 ∧ W L (x₂ L) = 0) ∧
    ∃ N ∈ 𝓝 (E₀, L₀), ∀ (y : Fin 3 → ℝ) (L : ℝ), (y, L) ∈ N → W L y = 0 →
      y = x₁ L ∨ y = x₂ L

/-- The family `W` undergoes a **Hopf bifurcation** at `(E₀, L₀)`, in the sense of the existence
part of the Hopf bifurcation theorem (J. E. Marsden and M. McCracken, *The Hopf Bifurcation and Its
Applications*, Springer 1976): for every `δ > 0` there are a parameter `L` within `δ` of `L₀` and
a nonconstant periodic solution of `x' = W L x` that stays within `δ` of `E₀`. The direction and
the stability of the bifurcating orbits are not part of it. -/
def HasHopfBifurcation (W : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (E₀ : Fin 3 → ℝ) (L₀ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ L : ℝ, |L - L₀| < δ ∧ ∃ (z : ℝ → Fin 3 → ℝ) (T : ℝ), 0 < T ∧
    (∀ t, HasDerivAt z (W L (z t)) t) ∧ (∀ t, z (t + T) = z t) ∧ (∃ s t, z s ≠ z t) ∧
    ∀ t, ‖z t - E₀‖ < δ

end Bifurcations

end Domains.Biology.Ecology.AlleeAggregationSIP
