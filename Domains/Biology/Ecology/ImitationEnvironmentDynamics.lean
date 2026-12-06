/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.LinearizedInstability
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Local stability in imitation–environment coevolutionary dynamics

Cooperators, at frequency `x`, and defectors play a two-strategy game whose payoff matrix
`A(n) = (1 - n) A₀ + n A₁` depends on an environmental state `n`. Cooperation dominates in the
depleted environment `n = 0` (`R₀ > T₀`, `S₀ > P₀`) and defection in the replete one `n = 1`
(`R₁ < T₁`, `S₁ < P₁`) (`Game.IsDominanceReversal`). Strategies spread by pairwise imitation with
an imitation function `g` and imitation intensity `β`; cooperators improve and defectors degrade
the environment (`Game.field`):

  `ẋ = x (1 - x) (g(β (π_C - π_D)) - g(β (π_D - π_C)))`,
  `ṅ = ε n (1 - n) (-1 + (1 + θ) x)`,

with the expected payoffs `π_C`, `π_D` (`Game.payoffC`, `Game.payoffD`).

## Main results

* `Game.field_eq_zero_iff`: in `[0, 1]²` the equilibria are the four corners and the interior
  equilibrium `(x*, n*)` (`Game.interiorEquilibrium`).
* `Game.local_stability`: Theorem 1 of Liu, Cao and Wu. The four corners are saddles and
  unstable; if `g'(0) > 0`, the interior equilibrium is locally exponentially stable when
  `(P₁ - S₁)/(T₁ - R₁) < (S₀ - P₀)/(R₀ - T₀)` and unstable when the reverse inequality holds.

Their Theorem 2 and Corollaries 1 and 2, on periodic orbits, are stated in
`WantedExt.Biology.Ecology.ImitationEnvironmentDynamicsWanted`.

## Implementation notes

* A state is `y : Fin 2 → ℝ` with `x = y 0` and `n = y 1`, and the field is defined on all of
  `ℝ²`. Stability notions are relative to forward solutions on `[0, ∞)`
  (`MathlibExt.Analysis.ODE.IsLyapunovStable`, `IsLocallyExponentiallyStable`). From every state
  of `[0, 1]²` there is a forward solution that stays in it, as the field vanishes on the
  coordinate faces of the square.
* "Saddle" is read as Liu, Cao and Wu's proof reads it: the Jacobian matrix, diagonal at each
  corner, has one positive and one negative eigenvalue. "Unstable" is the failure of Lyapunov
  stability; "stable" is local exponential stability, which a Hurwitz Jacobian gives.
* The source allows `β ≥ 0`. At `β = 0` the first component of the field vanishes identically:
  the edges `n = 0` and `n = 1` and the segment `x = 1 / (1 + θ)` consist of equilibria, and the
  Jacobian matrix at each corner has the eigenvalue `0`, so the corners are not saddles. The
  theorems take `β > 0`.
* The source assumes `g` strictly increasing and continuously differentiable with values in
  `[0, 1]` and `g > 0`. The values are not used. Its proof of the stability of the interior
  equilibrium (Appendix A) uses a Jacobian matrix whose determinant is
  `-2 β x* (1 - x*) g'(0) ∂(π_C - π_D)/∂n · ε n* (1 - n*) (1 + θ)` and is said to be positive,
  which needs `g'(0) > 0`. A strictly increasing `C¹` function can have `g'(0) = 0`, for example
  `g(u) = (1 + u³ / (1 + |u|³)) / 2`; then the Jacobian at the interior equilibrium has trace and
  determinant `0`, and linearization decides nothing. The interior clauses of `local_stability`
  assume `g'(0) > 0`.
* Equation numbers are those printed in arXiv:2210.10552v1: the model is Eq. (2), and the
  stability conditions of Theorem 1 are Eqs. (5) and (6).

## References

* Y. Liu, L. Cao and B. Wu, "General non-linear imitation leads to limit cycles in
  eco-evolutionary dynamics", Chaos, Solitons & Fractals 165 (2022), 112817; numbering of
  arXiv:2210.10552v1, the version read: Section 2, Eqs. (1)–(2); Section 3.1, the fixed points
  (i)–(v) and Theorem 1; Appendix A.
-/

@[expose] public section

open Set Filter Matrix
open scoped Topology

namespace Domains.Biology.Ecology.ImitationEnvironmentDynamics

open MathlibExt.Analysis.ODE

/-- **An environment-dependent two-strategy game.** The payoffs `R₀, S₀, T₀, P₀` of the game
in the depleted environment `n = 0` and `R₁, S₁, T₁, P₁` of the game in the replete environment
`n = 1`, with payoff matrices `A₀ = [[R₀, S₀], [T₀, P₀]]` and `A₁ = [[R₁, S₁], [T₁, P₁]]`: rows
for the focal player's strategy (cooperate, defect), columns for the co-player's.

Source: Y. Liu, L. Cao and B. Wu, "General non-linear imitation leads to limit cycles in
eco-evolutionary dynamics", Chaos, Solitons & Fractals 165 (2022), 112817, numbering of
arXiv:2210.10552v1 (the version read): Section 2, Eq. (1). -/
structure Game where
  /-- Payoff of cooperation against cooperation at `n = 0`. -/
  R₀ : ℝ
  /-- Payoff of cooperation against defection at `n = 0`. -/
  S₀ : ℝ
  /-- Payoff of defection against cooperation at `n = 0`. -/
  T₀ : ℝ
  /-- Payoff of defection against defection at `n = 0`. -/
  P₀ : ℝ
  /-- Payoff of cooperation against cooperation at `n = 1`. -/
  R₁ : ℝ
  /-- Payoff of cooperation against defection at `n = 1`. -/
  S₁ : ℝ
  /-- Payoff of defection against cooperation at `n = 1`. -/
  T₁ : ℝ
  /-- Payoff of defection against defection at `n = 1`. -/
  P₁ : ℝ

namespace Game

variable (G : Game)

/-- **Reversal of dominance.** Cooperation dominates in the depleted environment, `R₀ > T₀` and
`S₀ > P₀`, and defection dominates in the replete environment, `R₁ < T₁` and `S₁ < P₁`.

Source: Liu, Cao and Wu (2022), Section 2, the conditions after Eq. (1). -/
def IsDominanceReversal : Prop := G.T₀ < G.R₀ ∧ G.P₀ < G.S₀ ∧ G.R₁ < G.T₁ ∧ G.S₁ < G.P₁

/-- **Expected payoff of a cooperator.** At cooperator frequency `x` and environmental state
`n`, `π_C(x, n) = R(n) x + S(n) (1 - x)` with `R(n) = (1 - n) R₀ + n R₁` and
`S(n) = (1 - n) S₀ + n S₁`, the first row of `A(n) = (1 - n) A₀ + n A₁`.

Source: Liu, Cao and Wu (2022), Section 2, Eq. (1) and the expression for `π_C` after it. -/
def payoffC (x n : ℝ) : ℝ :=
  ((1 - n) * G.R₀ + n * G.R₁) * x + ((1 - n) * G.S₀ + n * G.S₁) * (1 - x)

/-- **Expected payoff of a defector.** At cooperator frequency `x` and environmental state
`n`, `π_D(x, n) = T(n) x + P(n) (1 - x)` with `T(n) = (1 - n) T₀ + n T₁` and
`P(n) = (1 - n) P₀ + n P₁`, the second row of `A(n) = (1 - n) A₀ + n A₁`.

Source: Liu, Cao and Wu (2022), Section 2, Eq. (1) and the expression for `π_D` after it. -/
def payoffD (x n : ℝ) : ℝ :=
  ((1 - n) * G.T₀ + n * G.T₁) * x + ((1 - n) * G.P₀ + n * G.P₁) * (1 - x)

/-- **The imitation–environment coevolutionary dynamics.** At a state `y : Fin 2 → ℝ` with
cooperator frequency `x = y 0` and environmental state `n = y 1`, for an imitation function
`g : ℝ → ℝ`, imitation intensity `β`, relative speed `ε` of the environment and ratio `θ` of
enhancement to degradation rates,

  `ẋ = x (1 - x) (g(β (π_C - π_D)) - g(β (π_D - π_C)))`,
  `ṅ = ε n (1 - n) (-1 + (1 + θ) x)`,

with `π_C = payoffC x n` and `π_D = payoffD x n`.

Source: Liu, Cao and Wu (2022), Section 2, Eq. (2). -/
def field (g : ℝ → ℝ) (β ε θ : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![y 0 * (1 - y 0) * (g (β * (G.payoffC (y 0) (y 1) - G.payoffD (y 0) (y 1))) -
      g (β * (G.payoffD (y 0) (y 1) - G.payoffC (y 0) (y 1)))),
    ε * y 1 * (1 - y 1) * (-1 + (1 + θ) * y 0)]

/-- **The interior equilibrium.** For ratio `θ` of enhancement to degradation rates,
`x* = 1 / (1 + θ)` and
`n* = ((T₀ - R₀) + θ (P₀ - S₀)) / ((R₁ - T₁ + T₀ - R₀) + θ (S₁ - P₁ + P₀ - S₀))`.

Source: Liu, Cao and Wu (2022), Section 3.1, fixed point (v). -/
noncomputable def interiorEquilibrium (θ : ℝ) : Fin 2 → ℝ :=
  ![1 / (1 + θ), ((G.T₀ - G.R₀) + θ * (G.P₀ - G.S₀)) /
    ((G.R₁ - G.T₁ + G.T₀ - G.R₀) + θ * (G.S₁ - G.P₁ + G.P₀ - G.S₀))]

@[simp] theorem field_apply_zero (g : ℝ → ℝ) (β ε θ : ℝ) (y : Fin 2 → ℝ) :
    G.field g β ε θ y 0 = y 0 * (1 - y 0) * (g (β * (G.payoffC (y 0) (y 1) -
      G.payoffD (y 0) (y 1))) - g (β * (G.payoffD (y 0) (y 1) - G.payoffC (y 0) (y 1)))) :=
  rfl

@[simp] theorem field_apply_one (g : ℝ → ℝ) (β ε θ : ℝ) (y : Fin 2 → ℝ) :
    G.field g β ε θ y 1 = ε * y 1 * (1 - y 1) * (-1 + (1 + θ) * y 0) := rfl

/-! ### The payoff gap and the imitation difference -/

/- The payoff gap `π_C - π_D`, its partial derivatives in `x` and in `n`. -/
private def gap (x n : ℝ) : ℝ := G.payoffC x n - G.payoffD x n

private def gapX (n : ℝ) : ℝ :=
  ((1 - n) * G.R₀ + n * G.R₁) - ((1 - n) * G.S₀ + n * G.S₁) -
    (((1 - n) * G.T₀ + n * G.T₁) - ((1 - n) * G.P₀ + n * G.P₁))

private def gapN (x : ℝ) : ℝ :=
  (G.R₁ - G.R₀) * x + (G.S₁ - G.S₀) * (1 - x) - ((G.T₁ - G.T₀) * x + (G.P₁ - G.P₀) * (1 - x))

private theorem payoffD_sub_payoffC (x n : ℝ) : G.payoffD x n - G.payoffC x n = -G.gap x n := by
  simp only [gap]; ring

/- The imitation difference `Δ(u) = g(β u) - g(-β u)`. -/
private def imit (g : ℝ → ℝ) (β u : ℝ) : ℝ := g (β * u) - g (β * -u)

private theorem field_zero_eq (g : ℝ → ℝ) (β ε θ : ℝ) (y : Fin 2 → ℝ) :
    G.field g β ε θ y 0 = y 0 * (1 - y 0) * imit g β (G.gap (y 0) (y 1)) := by
  simp only [field_apply_zero, imit, payoffD_sub_payoffC, gap]

private theorem imit_pos {g : ℝ → ℝ} (hg : StrictMono g) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    0 < imit g β u :=
  sub_pos.2 (hg (by nlinarith))

private theorem imit_neg {g : ℝ → ℝ} (hg : StrictMono g) {β u : ℝ} (hβ : 0 < β) (hu : u < 0) :
    imit g β u < 0 :=
  sub_neg.2 (hg (by nlinarith))

private theorem imit_mono {g : ℝ → ℝ} (hg : StrictMono g) {β u v : ℝ} (hβ : 0 < β)
    (huv : u ≤ v) : imit g β u ≤ imit g β v := by
  have h1 : g (β * u) ≤ g (β * v) := hg.monotone (by nlinarith)
  have h2 : g (β * -v) ≤ g (β * -u) := hg.monotone (by nlinarith)
  simp only [imit]
  linarith

private theorem imit_neg_arg (g : ℝ → ℝ) (β u : ℝ) : imit g β (-u) = -imit g β u := by
  simp only [imit, neg_neg]; ring

private theorem imit_eq_zero_iff {g : ℝ → ℝ} (hg : StrictMono g) {β u : ℝ} (hβ : 0 < β) :
    imit g β u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [imit, h]⟩
  rcases lt_trichotomy u 0 with hu | hu | hu
  · exact absurd h (imit_neg hg hβ hu).ne
  · exact hu
  · exact absurd h (imit_pos hg hβ hu).ne'

/-! ### Smoothness and the Jacobian -/

theorem contDiff_field {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (β ε θ : ℝ) :
    ContDiff ℝ 1 (G.field g β ε θ) := by
  have h0 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z 0) := contDiff_pi.1 contDiff_id 0
  have h1 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z 1) := contDiff_pi.1 contDiff_id 1
  have hC : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => G.payoffC (z 0) (z 1)) := by
    simp only [payoffC]; fun_prop
  have hD : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => G.payoffD (z 0) (z 1)) := by
    simp only [payoffD]; fun_prop
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · change ContDiff ℝ 1 (fun z => G.field g β ε θ z 0)
    simp only [field_apply_zero]
    exact (h0.mul (contDiff_const.sub h0)).mul ((hg.comp (contDiff_const.mul (hC.sub hD))).sub
      (hg.comp (contDiff_const.mul (hD.sub hC))))
  · change ContDiff ℝ 1 (fun z => G.field g β ε θ z 1)
    simp only [field_apply_one]
    exact ((contDiff_const.mul h1).mul (contDiff_const.sub h1)).mul
      (contDiff_const.add (contDiff_const.mul h0))

/- The Jacobian matrix of `field` at `y`. -/
private noncomputable def jacobian (g : ℝ → ℝ) (β ε θ : ℝ) (y : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 - 2 * y 0) * imit g β (G.gap (y 0) (y 1)) + y 0 * (1 - y 0) *
      (β * deriv g (β * G.gap (y 0) (y 1)) + β * deriv g (β * -G.gap (y 0) (y 1))) * G.gapX (y 1),
    y 0 * (1 - y 0) *
      (β * deriv g (β * G.gap (y 0) (y 1)) + β * deriv g (β * -G.gap (y 0) (y 1))) * G.gapN (y 0);
    ε * y 1 * (1 - y 1) * (1 + θ), ε * (1 - 2 * y 1) * (-1 + (1 + θ) * y 0)]

private theorem hasFDerivAt_gap (y : Fin 2 → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ => G.gap (z 0) (z 1))
      (G.gapX (y 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
        G.gapN (y 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) y := by
  have hX := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y
  have hY := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y
  have h := ((((hY.const_sub 1).const_mul G.R₀).fun_add (hY.const_mul G.R₁)).fun_mul hX).fun_add
    ((((hY.const_sub 1).const_mul G.S₀).fun_add (hY.const_mul G.S₁)).fun_mul (hX.const_sub 1))
    |>.fun_sub
    (((((hY.const_sub 1).const_mul G.T₀).fun_add (hY.const_mul G.T₁)).fun_mul hX).fun_add
    ((((hY.const_sub 1).const_mul G.P₀).fun_add (hY.const_mul G.P₁)).fun_mul (hX.const_sub 1)))
  convert h using 1
  · funext z
    simp only [gap, payoffC, payoffD]
    ring
  · ext v
    simp [gapX, gapN]
    ring

private theorem hasFDerivAt_field {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (β ε θ : ℝ)
    (y : Fin 2 → ℝ) :
    HasFDerivAt (G.field g β ε θ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (G.jacobian g β ε θ y))) y := by
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hX := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y
  have hY := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y
  have hgap := G.hasFDerivAt_gap y
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun z => G.field g β ε θ z 0) _ _
    have hfun : (fun z => G.field g β ε θ z 0) = fun z => z 0 * (1 - z 0) *
        (g (β * G.gap (z 0) (z 1)) - g (β * -G.gap (z 0) (z 1))) := by
      funext z
      rw [field_zero_eq]
      rfl
    rw [hfun]
    have h1 : HasFDerivAt (fun z : Fin 2 → ℝ => g (β * G.gap (z 0) (z 1))) _ y :=
      (hgd _).hasDerivAt.comp_hasFDerivAt y (hgap.const_mul β)
    have h2 : HasFDerivAt (fun z : Fin 2 → ℝ => g (β * -G.gap (z 0) (z 1))) _ y :=
      (hgd _).hasDerivAt.comp_hasFDerivAt y (hgap.neg.const_mul β)
    convert (hX.fun_mul (hX.const_sub 1)).fun_mul (h1.fun_sub h2) using 1
    ext v
    simp [jacobian, imit, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring
  · change HasFDerivAt (fun z => G.field g β ε θ z 1) _ _
    simp only [field_apply_one]
    convert ((hY.const_mul ε).fun_mul (hY.const_sub 1)).fun_mul
      ((hX.const_mul (1 + θ)).const_add (-1)) using 1
    ext v
    simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring

/-! ### The equilibria -/

private theorem eq_vec_iff {y : Fin 2 → ℝ} {a b : ℝ} : y = ![a, b] ↔ y 0 = a ∧ y 1 = b := by
  refine ⟨fun h => by simp [h], fun ⟨h0, h1⟩ => ?_⟩
  ext i
  fin_cases i <;> simp [h0, h1]

/- The payoff gap at `x* = 1 / (1 + θ)`, times `1 + θ`, is affine in `n`. -/
private theorem gap_interior_x {θ : ℝ} (hθ : 0 < θ) (n : ℝ) :
    (1 + θ) * G.gap (1 / (1 + θ)) n =
      (1 - n) * ((G.R₀ - G.T₀) + θ * (G.S₀ - G.P₀)) + n * ((G.R₁ - G.T₁) + θ * (G.S₁ - G.P₁)) := by
  have h : (1 + θ) ≠ 0 := by linarith
  simp only [gap, payoffC, payoffD]
  field_simp
  ring

private theorem gap_n_zero (x : ℝ) :
    G.gap x 0 = x * (G.R₀ - G.T₀) + (1 - x) * (G.S₀ - G.P₀) := by
  simp only [gap, payoffC, payoffD]; ring

private theorem gap_n_one (x : ℝ) :
    G.gap x 1 = x * (G.R₁ - G.T₁) + (1 - x) * (G.S₁ - G.P₁) := by
  simp only [gap, payoffC, payoffD]; ring

/- The interior equilibrium lies in the open square, and the payoff gap vanishes there. -/
private theorem interiorEquilibrium_spec (hG : G.IsDominanceReversal) {θ : ℝ} (hθ : 0 < θ) :
    G.interiorEquilibrium θ 0 = 1 / (1 + θ) ∧ 0 < G.interiorEquilibrium θ 0 ∧
      G.interiorEquilibrium θ 0 < 1 ∧ 0 < G.interiorEquilibrium θ 1 ∧
      G.interiorEquilibrium θ 1 < 1 ∧
      G.gap (G.interiorEquilibrium θ 0) (G.interiorEquilibrium θ 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := hG
  set a := (G.R₀ - G.T₀) + θ * (G.S₀ - G.P₀) with ha
  set b := (G.R₁ - G.T₁) + θ * (G.S₁ - G.P₁) with hb
  have ha0 : 0 < a := by have := mul_pos hθ (sub_pos.2 h1); linarith
  have hb0 : b < 0 := by have := mul_pos hθ (sub_pos.2 h3); linarith
  have hn : G.interiorEquilibrium θ 1 = a / (a - b) := by
    simp only [interiorEquilibrium, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (G.T₀ - G.R₀) + θ * (G.P₀ - G.S₀) = -a by rw [ha]; ring,
      show (G.R₁ - G.T₁ + G.T₀ - G.R₀) + θ * (G.S₁ - G.P₁ + G.P₀ - G.S₀) = -(a - b) by
        rw [ha, hb]; ring, neg_div_neg_eq]
  have hab : 0 < a - b := by linarith
  have hx : G.interiorEquilibrium θ 0 = 1 / (1 + θ) := by simp [interiorEquilibrium]
  refine ⟨hx, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx]; positivity
  · rw [hx, div_lt_one (by linarith)]; linarith
  · rw [hn]; exact div_pos ha0 hab
  · rw [hn, div_lt_one hab]; linarith
  · rw [hx, hn]
    have h := G.gap_interior_x hθ (a / (a - b))
    have hz : (1 - a / (a - b)) * a + a / (a - b) * b = 0 := by field_simp; ring
    rw [← ha, ← hb, hz] at h
    have h1θ : (1 + θ) ≠ 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_left h1θ

/- The equilibria in the square: if cooperation dominates in the depleted environment and
defection in the replete one, `g` is strictly increasing and `β, ε, θ > 0`, then the zeros of
the field in `[0, 1]²` are exactly the four corners and the interior equilibrium. -/
theorem field_eq_zero_iff (hG : G.IsDominanceReversal) {g : ℝ → ℝ} (hg : StrictMono g)
    {β ε θ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hθ : 0 < θ) {y : Fin 2 → ℝ} (hy : y ∈ Icc 0 1) :
    G.field g β ε θ y = 0 ↔ y = ![0, 0] ∨ y = ![1, 0] ∨ y = ![0, 1] ∨ y = ![1, 1] ∨
      y = G.interiorEquilibrium θ := by
  obtain ⟨hR0, hS0, hR1, hS1⟩ := hG
  obtain ⟨hx, -, -, -, -, hgapP⟩ := G.interiorEquilibrium_spec ⟨hR0, hS0, hR1, hS1⟩ hθ
  have hy0 : 0 ≤ y 0 := hy.1 0
  have hy1 : 0 ≤ y 1 := hy.1 1
  have hy0' : y 0 ≤ 1 := hy.2 0
  have hy1' : y 1 ≤ 1 := hy.2 1
  have hfield : G.field g β ε θ y = 0 ↔ y 0 * (1 - y 0) * imit g β (G.gap (y 0) (y 1)) = 0 ∧
      ε * y 1 * (1 - y 1) * (-1 + (1 + θ) * y 0) = 0 := by
    constructor
    · intro h
      exact ⟨by rw [← field_zero_eq, h]; rfl, by rw [← field_apply_one, h]; rfl⟩
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · change G.field g β ε θ y 0 = 0
        rw [field_zero_eq]
        exact h0
      · change G.field g β ε θ y 1 = 0
        rw [field_apply_one]
        exact h1
  rw [hfield, eq_vec_iff, eq_vec_iff, eq_vec_iff, eq_vec_iff]
  constructor
  · rintro ⟨e0, e1⟩
    have e1' : y 1 = 0 ∨ y 1 = 1 ∨ y 0 = 1 / (1 + θ) := by
      have hε0 : ε ≠ 0 := hε.ne'
      rcases mul_eq_zero.1 e1 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h hε0
          · exact Or.inl h
        · exact Or.inr (Or.inl (by linarith))
      · right; right
        field_simp
        linarith
    rcases eq_or_lt_of_le hy0 with h0 | h0
    · -- `x = 0`
      rcases e1' with h | h | h
      · exact Or.inl ⟨h0.symm, h⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h0.symm, h⟩))
      · exfalso
        rw [← h0] at h
        have : 0 < 1 / (1 + θ) := by positivity
        linarith
    rcases eq_or_lt_of_le hy0' with h0' | h0'
    · -- `x = 1`
      rcases e1' with h | h | h
      · exact Or.inr (Or.inl ⟨h0', h⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0', h⟩)))
      · exfalso
        rw [h0'] at h
        have : 1 / (1 + θ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
    · -- `0 < x < 1`: the payoff gap vanishes
      have hgap0 : G.gap (y 0) (y 1) = 0 := by
        have hne : y 0 * (1 - y 0) ≠ 0 := by
          have := mul_pos h0 (sub_pos.2 h0'); exact this.ne'
        exact (imit_eq_zero_iff hg hβ).1 ((mul_eq_zero.1 e0).resolve_left hne)
      rcases e1' with h | h | h
      · exfalso
        rw [h, gap_n_zero] at hgap0
        have := mul_pos h0 (sub_pos.2 hR0)
        have := mul_nonneg (sub_nonneg.2 hy0') (sub_pos.2 hS0).le
        linarith
      · exfalso
        rw [h, gap_n_one] at hgap0
        have := mul_pos h0 (sub_pos.2 hR1)
        have := mul_nonneg (sub_nonneg.2 hy0') (sub_pos.2 hS1).le
        linarith
      · right; right; right; right
        suffices h1 : y 1 = G.interiorEquilibrium θ 1 by
          ext i
          fin_cases i
          · change y 0 = G.interiorEquilibrium θ 0
            rw [hx, h]
          · exact h1
        -- `n` solves the affine equation `(1 - n) a + n b = 0`, as `n*` does
        obtain ⟨-, -, -, -, -, hP⟩ := G.interiorEquilibrium_spec ⟨hR0, hS0, hR1, hS1⟩ hθ
        rw [hx] at hP
        rw [h] at hgap0
        have e₁ := G.gap_interior_x hθ (y 1)
        have e₂ := G.gap_interior_x hθ (G.interiorEquilibrium θ 1)
        rw [hgap0, mul_zero] at e₁
        rw [hP, mul_zero] at e₂
        have hab : 0 < ((G.R₀ - G.T₀) + θ * (G.S₀ - G.P₀)) -
            ((G.R₁ - G.T₁) + θ * (G.S₁ - G.P₁)) := by
          nlinarith [mul_pos hθ (sub_pos.2 hS0), mul_pos hθ (sub_pos.2 hS1)]
        nlinarith
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | hP)
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h0, h1]
    · rw [hP, hgapP]
      refine ⟨by simp [imit], ?_⟩
      rw [hx]
      have : (1 + θ) * (1 / (1 + θ)) = 1 := by field_simp
      rw [this]; ring

/- The Jacobian at the four corners: `diag(Δ(S₀ - P₀), -ε)` at `(0, 0)`,
`diag(-Δ(R₀ - T₀), θ ε)` at `(1, 0)`, `diag(Δ(S₁ - P₁), ε)` at `(0, 1)` and
`diag(-Δ(R₁ - T₁), -θ ε)` at `(1, 1)`, with `Δ(u) = g(β u) - g(β (-u))`. -/
private theorem jacobian_corner_00 (g : ℝ → ℝ) (β ε θ : ℝ) :
    G.jacobian g β ε θ ![0, 0] =
      !![g (β * (G.S₀ - G.P₀)) - g (β * (G.P₀ - G.S₀)), 0; 0, -ε] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobian, imit, gap, payoffC, payoffD]

private theorem jacobian_corner_10 (g : ℝ → ℝ) (β ε θ : ℝ) :
    G.jacobian g β ε θ ![1, 0] =
      !![-(g (β * (G.R₀ - G.T₀)) - g (β * (G.T₀ - G.R₀))), 0; 0, θ * ε] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobian, imit, gap, payoffC, payoffD] <;> ring

private theorem jacobian_corner_01 (g : ℝ → ℝ) (β ε θ : ℝ) :
    G.jacobian g β ε θ ![0, 1] =
      !![g (β * (G.S₁ - G.P₁)) - g (β * (G.P₁ - G.S₁)), 0; 0, ε] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobian, imit, gap, payoffC, payoffD]
  ring

private theorem jacobian_corner_11 (g : ℝ → ℝ) (β ε θ : ℝ) :
    G.jacobian g β ε θ ![1, 1] =
      !![-(g (β * (G.R₁ - G.T₁)) - g (β * (G.T₁ - G.R₁))), 0; 0, -(θ * ε)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobian, imit, gap, payoffC, payoffD] <;> ring

/-! ### Forward solutions in the square -/

private theorem zero_le_one_fin : (0 : Fin 2 → ℝ) ≤ 1 := fun _ => zero_le_one

private theorem field_inward (g : ℝ → ℝ) (β ε θ : ℝ) :
    ∀ y ∈ Icc (0 : Fin 2 → ℝ) 1, ∀ i, (y i = (0 : Fin 2 → ℝ) i → 0 ≤ G.field g β ε θ y i) ∧
      (y i = (1 : Fin 2 → ℝ) i → G.field g β ε θ y i ≤ 0) := by
  intro y _ i
  fin_cases i
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · change y 0 = 0 at h
      change 0 ≤ G.field g β ε θ y 0
      rw [field_apply_zero, h]; simp
    · change y 0 = 1 at h
      change G.field g β ε θ y 0 ≤ 0
      rw [field_apply_zero, h]; simp
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · change y 1 = 0 at h
      change 0 ≤ G.field g β ε θ y 1
      rw [field_apply_one, h]; simp
    · change y 1 = 1 at h
      change G.field g β ε θ y 1 ≤ 0
      rw [field_apply_one, h]; simp

/- From every state of the square there is a forward solution that stays in it. -/
private theorem exists_forward_solution {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (β ε θ : ℝ)
    {y₀ : Fin 2 → ℝ} (hy₀ : y₀ ∈ Icc (0 : Fin 2 → ℝ) 1) :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = y₀ ∧ IsForwardSolution (G.field g β ε θ) x ∧
      ∀ t, 0 ≤ t → x t ∈ Icc (0 : Fin 2 → ℝ) 1 := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (0 : Fin 2 → ℝ) 1))
    (G.contDiff_field hg β ε θ).locallyLipschitz.locallyLipschitzOn
  obtain ⟨x, hx0, hbox, hder⟩ :=
    exists_forward_solution_in_Icc zero_le_one_fin hK (G.field_inward g β ε θ) 0 hy₀
  exact ⟨x, hx0, fun t ht => hder t ht, fun t ht => hbox t ht⟩

/-! ### Instability of the corners -/

/- Instability from a coordinate that moves away from `xs i` at a positive rate, in the
direction of the sign `σ`. -/
private theorem not_isLyapunovStable_of_signed_growth {f : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {xs : Fin 2 → ℝ} {i : Fin 2} {σ ρ c : ℝ} (hσ : |σ| = 1) (hρ : 0 < ρ) (hc : 0 < c)
    (hgrow : ∀ y, ‖y - xs‖ < ρ → 0 < σ * (y i - xs i) → c * (σ * (y i - xs i)) ≤ σ * f y i)
    (hsol : ∀ r > 0, ∃ x : ℝ → Fin 2 → ℝ, IsForwardSolution f x ∧ ‖x 0 - xs‖ < r ∧
      0 < σ * (x 0 i - xs i)) :
    ¬ IsLyapunovStable f xs := by
  refine not_isLyapunovStable_of_escape hρ fun r hr => ?_
  obtain ⟨x, hx, hx0, hpos⟩ := hsol r hr
  refine ⟨x, hx, hx0, ?_⟩
  by_contra! hstay
  have hbound (t : ℝ) (ht : 0 ≤ t) : σ * (x t i - xs i) < ρ := by
    have h1 := norm_le_pi_norm (x t - xs) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    calc σ * (x t i - xs i) ≤ |σ * (x t i - xs i)| := le_abs_self _
      _ = |x t i - xs i| := by rw [abs_mul, hσ, one_mul]
      _ ≤ ‖x t - xs‖ := h1
      _ < ρ := hstay t ht
  have hlim : Tendsto (fun T => σ * (x 0 i - xs i) * Real.exp (c * T)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).const_mul_atTop hpos
  obtain ⟨T, hT0, hT⟩ := ((eventually_ge_atTop 0).and (hlim.eventually_ge_atTop ρ)).exists
  have hgrowth := mul_exp_le_of_hasDerivAt (u := fun s => σ * (x s i - xs i))
    (u' := fun s => σ * f (x s) i)
    (fun t ht => ((hasDerivAt_pi.1 (hx t ht) i).sub_const (xs i)).const_mul σ) hpos
    (fun t ht hp => hgrow (x t) (hstay t ht) hp) hT0
  linarith [hbound T hT0]

private theorem continuous_gap :
    Continuous fun y : Fin 2 → ℝ => G.gap (y 0) (y 1) := by
  simp only [gap, payoffC, payoffD]; fun_prop

/- Near a corner `c`, the payoff gap stays on one side of a level `m` it exceeds (or falls
below) at `c`. -/
private theorem exists_ball_gap_gt {c : Fin 2 → ℝ} {m : ℝ} (hm : m < G.gap (c 0) (c 1)) :
    ∃ ρ > 0, ∀ y, ‖y - c‖ < ρ → m < G.gap (y 0) (y 1) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (G.continuous_gap.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hm))
  exact ⟨ρ, hρ, fun y hy => hball (by rwa [Metric.mem_ball, dist_eq_norm])⟩

private theorem exists_ball_gap_lt {c : Fin 2 → ℝ} {m : ℝ} (hm : G.gap (c 0) (c 1) < m) :
    ∃ ρ > 0, ∀ y, ‖y - c‖ < ρ → G.gap (y 0) (y 1) < m := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (G.continuous_gap.continuousAt.preimage_mem_nhds (Iio_mem_nhds hm))
  exact ⟨ρ, hρ, fun y hy => hball (by rwa [Metric.mem_ball, dist_eq_norm])⟩

private theorem abs_sub_lt_of_norm {y c : Fin 2 → ℝ} {ρ : ℝ} (h : ‖y - c‖ < ρ) (i : Fin 2) :
    |y i - c i| < ρ := by
  have h1 := norm_le_pi_norm (y - c) i
  rw [Pi.sub_apply, Real.norm_eq_abs] at h1
  linarith

private theorem norm_sub_vec_lt {a b a' b' r : ℝ} (hr : 0 < r) (ha : |a - a'| < r)
    (hb : |b - b'| < r) : ‖(![a, b] : Fin 2 → ℝ) - ![a', b']‖ < r := by
  refine (pi_norm_lt_iff hr).2 fun i => ?_
  fin_cases i <;> simpa [Real.norm_eq_abs]

private theorem not_isLyapunovStable_00 (hG : G.IsDominanceReversal) {g : ℝ → ℝ}
    (hg : StrictMono g) (hgC : ContDiff ℝ 1 g) {β ε θ : ℝ} (hβ : 0 < β) :
    ¬ IsLyapunovStable (G.field g β ε θ) ![0, 0] := by
  obtain ⟨-, hS0, -, -⟩ := hG
  set m := (G.S₀ - G.P₀) / 2 with hm_def
  have hm : 0 < m := by rw [hm_def]; linarith
  obtain ⟨ρ₁, hρ₁, hgap⟩ := G.exists_ball_gap_gt (c := ![0, 0]) (m := m) (by
    simp only [gap, payoffC, payoffD, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hm_def]; linarith)
  have hρ : 0 < min ρ₁ (1 / 2) := lt_min hρ₁ (by norm_num)
  refine not_isLyapunovStable_of_signed_growth (i := 0) (σ := 1) (by simp) hρ
    (half_pos (imit_pos hg hβ hm)) (fun y hy hpos => ?_) (fun r hr => ?_)
  · simp only [Matrix.cons_val_zero, sub_zero, one_mul] at hpos ⊢
    have hy0 := abs_sub_lt_of_norm hy 0
    simp only [Matrix.cons_val_zero, sub_zero] at hy0
    have hy0' : y 0 < 1 / 2 := lt_of_le_of_lt (le_abs_self _) (hy0.trans_le (min_le_right _ _))
    have himit := imit_mono hg hβ (hgap y (hy.trans_le (min_le_left _ _))).le
    have hpos' := imit_pos hg hβ hm
    rw [field_zero_eq]
    have e1 := mul_le_mul_of_nonneg_left himit
      (mul_nonneg hpos.le (by linarith : (0 : ℝ) ≤ 1 - y 0))
    have e2 : imit g β m / 2 * y 0 ≤ y 0 * (1 - y 0) * imit g β m := by
      nlinarith [mul_pos hpos hpos']
    linarith
  · set δ := min (r / 2) (1 / 2) with hδ
    have hδ0 : 0 < δ := lt_min (half_pos hr) (by norm_num)
    have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
    have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    obtain ⟨x, hx0, hx, -⟩ := G.exists_forward_solution hgC β ε θ (y₀ := ![δ, 0])
      ⟨fun i => by fin_cases i <;> simp [hδ0.le], fun i => by fin_cases i <;> simp; linarith⟩
    refine ⟨x, hx, ?_, ?_⟩
    · rw [hx0]
      exact norm_sub_vec_lt hr (by simpa [abs_of_pos hδ0] using hδr) (by simpa using hr)
    · simp [hx0, hδ0]

private theorem not_isLyapunovStable_11 (hG : G.IsDominanceReversal) {g : ℝ → ℝ}
    (hg : StrictMono g) (hgC : ContDiff ℝ 1 g) {β ε θ : ℝ} (hβ : 0 < β) :
    ¬ IsLyapunovStable (G.field g β ε θ) ![1, 1] := by
  obtain ⟨-, -, hR1, -⟩ := hG
  set m := (G.R₁ - G.T₁) / 2 with hm_def
  have hm : m < 0 := by rw [hm_def]; linarith
  obtain ⟨ρ₁, hρ₁, hgap⟩ := G.exists_ball_gap_lt (c := ![1, 1]) (m := m) (by
    simp only [gap, payoffC, payoffD, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hm_def]; linarith)
  have hρ : 0 < min ρ₁ (1 / 2) := lt_min hρ₁ (by norm_num)
  have hpos' : 0 < imit g β (-m) := imit_pos hg hβ (by linarith)
  refine not_isLyapunovStable_of_signed_growth (i := 0) (σ := -1) (by simp) hρ
    (half_pos hpos') (fun y hy hpos => ?_) (fun r hr => ?_)
  · simp only [Matrix.cons_val_zero, neg_mul, one_mul, neg_sub] at hpos ⊢
    have hy0 := abs_sub_lt_of_norm hy 0
    simp only [Matrix.cons_val_zero] at hy0
    have hy0' : 1 / 2 < y 0 := by
      have := neg_abs_le (y 0 - 1); linarith [hy0.trans_le (min_le_right _ _)]
    have himit := imit_mono hg hβ (neg_le_neg (hgap y (hy.trans_le (min_le_left _ _))).le)
    rw [field_zero_eq]
    have e1 := mul_le_mul_of_nonneg_left himit
      (mul_nonneg (by linarith : (0 : ℝ) ≤ y 0) hpos.le)
    rw [imit_neg_arg g β (G.gap (y 0) (y 1))] at e1
    have e2 : imit g β (-m) / 2 * (1 - y 0) ≤ y 0 * (1 - y 0) * imit g β (-m) := by
      nlinarith [mul_pos hpos hpos']
    linarith
  · set δ := min (r / 2) (1 / 2) with hδ
    have hδ0 : 0 < δ := lt_min (half_pos hr) (by norm_num)
    have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
    have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    obtain ⟨x, hx0, hx, -⟩ := G.exists_forward_solution hgC β ε θ (y₀ := ![1 - δ, 1])
      ⟨fun i => by fin_cases i <;> simp; linarith, fun i => by fin_cases i <;> simp [hδ0.le]⟩
    refine ⟨x, hx, ?_, ?_⟩
    · rw [hx0]
      exact norm_sub_vec_lt hr (by simpa [abs_of_pos hδ0] using hδr) (by simpa using hr)
    · simp [hx0, hδ0]

private theorem not_isLyapunovStable_10 {g : ℝ → ℝ} (hgC : ContDiff ℝ 1 g) {β ε θ : ℝ}
    (hε : 0 < ε) (hθ : 0 < θ) :
    ¬ IsLyapunovStable (G.field g β ε θ) ![1, 0] := by
  set ρ := min (1 / 2) (θ / (2 * (1 + θ))) with hρ_def
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  refine not_isLyapunovStable_of_signed_growth (i := 1) (σ := 1) (by simp) hρ
    (c := ε * θ / 4) (by positivity) (fun y hy hpos => ?_) (fun r hr => ?_)
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, one_mul] at hpos ⊢
    have hy0 := abs_sub_lt_of_norm hy 0
    have hy1 := abs_sub_lt_of_norm hy 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hy0 hy1
    have hy1' : y 1 < 1 / 2 := lt_of_le_of_lt (le_abs_self _) (hy1.trans_le (min_le_left _ _))
    have hy0' : 1 - θ / (2 * (1 + θ)) < y 0 := by
      have := neg_abs_le (y 0 - 1); linarith [hy0.trans_le (min_le_right _ _)]
    have hrate : θ / 2 ≤ -1 + (1 + θ) * y 0 := by
      have h1 : (1 + θ) * (1 - θ / (2 * (1 + θ))) = 1 + θ / 2 := by field_simp; ring
      nlinarith
    rw [field_apply_one]
    have h1 : 0 ≤ ε * y 1 := mul_nonneg hε.le hpos.le
    nlinarith [mul_le_mul_of_nonneg_left hrate (mul_nonneg h1 (by linarith : (0 : ℝ) ≤ 1 - y 1)),
      mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤ 1 - y 1) (mul_nonneg h1 hθ.le)]
  · set δ := min (r / 2) (1 / 2) with hδ
    have hδ0 : 0 < δ := lt_min (half_pos hr) (by norm_num)
    have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
    have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    obtain ⟨x, hx0, hx, -⟩ := G.exists_forward_solution hgC β ε θ (y₀ := ![1, δ])
      ⟨fun i => by fin_cases i <;> simp [hδ0.le], fun i => by fin_cases i <;> simp; linarith⟩
    refine ⟨x, hx, ?_, ?_⟩
    · rw [hx0]
      exact norm_sub_vec_lt hr (by simpa using hr) (by simpa [abs_of_pos hδ0] using hδr)
    · simp [hx0, hδ0]

private theorem not_isLyapunovStable_01 {g : ℝ → ℝ} (hgC : ContDiff ℝ 1 g) {β ε θ : ℝ}
    (hε : 0 < ε) (hθ : 0 < θ) :
    ¬ IsLyapunovStable (G.field g β ε θ) ![0, 1] := by
  set ρ := min (1 / 2) (1 / (2 * (1 + θ))) with hρ_def
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  refine not_isLyapunovStable_of_signed_growth (i := 1) (σ := -1) (by simp) hρ
    (c := ε / 4) (by positivity) (fun y hy hpos => ?_) (fun r hr => ?_)
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hpos ⊢
    have hy0 := abs_sub_lt_of_norm hy 0
    have hy1 := abs_sub_lt_of_norm hy 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hy0 hy1
    have hy1' : 1 / 2 < y 1 := by
      have := neg_abs_le (y 1 - 1); linarith [hy1.trans_le (min_le_left _ _)]
    have hy0' : y 0 < 1 / (2 * (1 + θ)) :=
      lt_of_le_of_lt (le_abs_self _) (hy0.trans_le (min_le_right _ _))
    have hrate : 1 / 2 ≤ 1 - (1 + θ) * y 0 := by
      have h1 : (1 + θ) * (1 / (2 * (1 + θ))) = 1 / 2 := by field_simp
      nlinarith
    rw [field_apply_one]
    have h1y : 0 < 1 - y 1 := by linarith
    have h1 : 0 ≤ ε * (1 - y 1) := mul_nonneg hε.le h1y.le
    nlinarith [mul_le_mul_of_nonneg_left hrate (mul_nonneg h1 (by linarith : (0 : ℝ) ≤ y 1)),
      mul_le_mul_of_nonneg_left hy1'.le (mul_nonneg h1 (by norm_num : (0 : ℝ) ≤ 1 / 2))]
  · set δ := min (r / 2) (1 / 2) with hδ
    have hδ0 : 0 < δ := lt_min (half_pos hr) (by norm_num)
    have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
    have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    obtain ⟨x, hx0, hx, -⟩ := G.exists_forward_solution hgC β ε θ (y₀ := ![0, 1 - δ])
      ⟨fun i => by fin_cases i <;> simp; linarith, fun i => by fin_cases i <;> simp [hδ0.le]⟩
    refine ⟨x, hx, ?_, ?_⟩
    · rw [hx0]
      exact norm_sub_vec_lt hr (by simpa using hr) (by simpa [abs_of_pos hδ0] using hδr)
    · simp [hx0, hδ0]

/-! ### The interior equilibrium -/

/- Escaping solution segments from points near `xs`, inside the square, make `xs` unstable:
each segment agrees with the forward solution in the square from its initial point. -/
private theorem not_isLyapunovStable_of_segments {g : ℝ → ℝ} (hgC : ContDiff ℝ 1 g)
    {β ε θ : ℝ} {xs : Fin 2 → ℝ}
    (hxs : ∃ η > 0, ∀ y, ‖y - xs‖ < η → y ∈ Icc (0 : Fin 2 → ℝ) 1)
    (h : ∃ ε' > 0, ∀ δ > 0, ∃ x₀ : Fin 2 → ℝ, ‖x₀ - xs‖ < δ ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
        (∀ t ∈ Icc 0 T, HasDerivAt x (G.field g β ε θ (x t)) t) ∧ ε' ≤ ‖x T - xs‖) :
    ¬ IsLyapunovStable (G.field g β ε θ) xs := by
  obtain ⟨ε', hε', hseg⟩ := h
  obtain ⟨η, hη, hsq⟩ := hxs
  refine not_isLyapunovStable_of_escape hε' fun r hr => ?_
  obtain ⟨x₀, hx₀, T, hT, x, hx0, hx, hesc⟩ := hseg (min r η) (lt_min hr hη)
  obtain ⟨z, hz0, hz, hzsq⟩ :=
    G.exists_forward_solution hgC β ε θ (hsq x₀ (hx₀.trans_le (min_le_right _ _)))
  refine ⟨z, hz, by rw [hz0]; exact hx₀.trans_le (min_le_left _ _), T, hT, ?_⟩
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hzc : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht.1).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  set R := max C 1 with hR
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Fin 2 → ℝ) R)
    (G.contDiff_field hgC β ε θ).locallyLipschitz.locallyLipschitzOn
  have hzR (t : ℝ) (ht : 0 ≤ t) : z t ∈ Metric.closedBall (0 : Fin 2 → ℝ) R := by
    rw [mem_closedBall_zero_iff]
    refine ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_).trans (le_max_right _ _)
    have h0 : 0 ≤ z t i := (hzsq t ht).1 i
    have h1 : z t i ≤ 1 := (hzsq t ht).2 i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, h1⟩
  have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => G.field g β ε θ)
    (s := fun _ => Metric.closedBall (0 : Fin 2 → ℝ) R) (K := K) (fun _ _ => hK) hxc
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => by
      rw [mem_closedBall_zero_iff]; exact (hC t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
    hzc (fun t ht => (hz t ht.1).hasDerivWithinAt) (fun t ht => hzR t ht.1)
    (by rw [hx0, hz0])
  rw [← heq ⟨hT, le_rfl⟩]
  exact hesc

/- The trace and the determinant of the Jacobian at the interior equilibrium. -/
private theorem jacobian_interior (hG : G.IsDominanceReversal) (g : ℝ → ℝ) {β ε θ : ℝ}
    (hθ : 0 < θ) :
    (G.jacobian g β ε θ (G.interiorEquilibrium θ)).trace =
        G.interiorEquilibrium θ 0 * (1 - G.interiorEquilibrium θ 0) * (2 * β * deriv g 0) *
          G.gapX (G.interiorEquilibrium θ 1) ∧
      (G.jacobian g β ε θ (G.interiorEquilibrium θ)).det =
        -(G.interiorEquilibrium θ 0 * (1 - G.interiorEquilibrium θ 0) * (2 * β * deriv g 0) *
          G.gapN (G.interiorEquilibrium θ 0)) *
          (ε * G.interiorEquilibrium θ 1 * (1 - G.interiorEquilibrium θ 1) * (1 + θ)) := by
  obtain ⟨hx, -, -, -, -, hgap⟩ := G.interiorEquilibrium_spec hG hθ
  have hd : -1 + (1 + θ) * G.interiorEquilibrium θ 0 = 0 := by
    rw [hx]; field_simp; ring
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [jacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, hgap, hd, imit, mul_zero,
    neg_zero, sub_self]
  constructor <;> ring

/- Signs at the interior equilibrium: `∂(π_C - π_D)/∂n < 0`, and `∂(π_C - π_D)/∂x` has the sign
of `(R₁ - T₁) (S₀ - P₀) - (R₀ - T₀) (S₁ - P₁)`. -/
private theorem gapN_neg (hG : G.IsDominanceReversal) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    G.gapN x < 0 := by
  obtain ⟨hR0, hS0, hR1, hS1⟩ := hG
  simp only [gapN]
  nlinarith [mul_pos hx0 (by linarith : (0 : ℝ) < (G.R₀ - G.T₀) - (G.R₁ - G.T₁)),
    mul_pos (by linarith : (0 : ℝ) < 1 - x) (by linarith : (0 : ℝ) < (G.S₀ - G.P₀) - (G.S₁ - G.P₁))]

private theorem gapX_interior (hG : G.IsDominanceReversal) {θ : ℝ} (hθ : 0 < θ) :
    G.gapX (G.interiorEquilibrium θ 1) *
        (((G.R₀ - G.T₀) + θ * (G.S₀ - G.P₀)) - ((G.R₁ - G.T₁) + θ * (G.S₁ - G.P₁))) =
      (1 + θ) * ((G.R₁ - G.T₁) * (G.S₀ - G.P₀) - (G.R₀ - G.T₀) * (G.S₁ - G.P₁)) := by
  obtain ⟨hR0, hS0, hR1, hS1⟩ := hG
  have hab : ((G.R₀ - G.T₀) + θ * (G.S₀ - G.P₀)) - ((G.R₁ - G.T₁) + θ * (G.S₁ - G.P₁)) ≠ 0 := by
    nlinarith [mul_pos hθ (sub_pos.2 hS0), mul_pos hθ (sub_pos.2 hS1)]
  have hden : (G.R₁ - G.T₁ + G.T₀ - G.R₀) + θ * (G.S₁ - G.P₁ + G.P₀ - G.S₀) ≠ 0 := by
    intro h; apply hab; linear_combination -h
  simp only [interiorEquilibrium, Matrix.cons_val_one, Matrix.cons_val_zero, gapX]
  field_simp
  ring

/- The stability condition is the sign of `∂(π_C - π_D)/∂x` at the interior equilibrium. -/
private theorem ratio_lt_iff (hG : G.IsDominanceReversal) :
    (G.P₁ - G.S₁) / (G.T₁ - G.R₁) < (G.S₀ - G.P₀) / (G.R₀ - G.T₀) ↔
      (G.R₁ - G.T₁) * (G.S₀ - G.P₀) - (G.R₀ - G.T₀) * (G.S₁ - G.P₁) < 0 := by
  obtain ⟨hR0, hS0, hR1, hS1⟩ := hG
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

private theorem ratio_gt_iff (hG : G.IsDominanceReversal) :
    (G.S₀ - G.P₀) / (G.R₀ - G.T₀) < (G.P₁ - G.S₁) / (G.T₁ - G.R₁) ↔
      0 < (G.R₁ - G.T₁) * (G.S₀ - G.P₀) - (G.R₀ - G.T₀) * (G.S₁ - G.P₁) := by
  obtain ⟨hR0, hS0, hR1, hS1⟩ := hG
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-! ### Local stability -/

/-- **Local stability in imitation–environment coevolutionary dynamics.** Let `G` be a game in
which cooperation dominates in the depleted environment and defection in the replete one,
`R₀ > T₀`, `S₀ > P₀`, `R₁ < T₁` and `S₁ < P₁`; let the imitation function `g : ℝ → ℝ` be strictly
increasing and continuously differentiable, and let `β, ε, θ > 0`. Consider the dynamics
`field G g β ε θ` on states `(x, n) ∈ ℝ²`.

1. In `[0, 1]²` the equilibria are exactly the four corners and the interior equilibrium
   `(x*, n*)` (`interiorEquilibrium`), which lies in `(0, 1)²`.
2. The four corners are saddles and unstable. At `(0, 0)`, `(1, 0)`, `(0, 1)` and `(1, 1)` the
   field has the diagonal Jacobian matrices `diag(g(β (S₀ - P₀)) - g(β (P₀ - S₀)), -ε)`,
   `diag(-(g(β (R₀ - T₀)) - g(β (T₀ - R₀))), θ ε)`, `diag(g(β (S₁ - P₁)) - g(β (P₁ - S₁)), ε)`
   and `diag(-(g(β (R₁ - T₁)) - g(β (T₁ - R₁))), -θ ε)`, whose two eigenvalues have opposite
   signs, and none of the corners is Lyapunov stable.
3. If moreover `g'(0) > 0`, the interior equilibrium is locally exponentially stable when
   `(P₁ - S₁) / (T₁ - R₁) < (S₀ - P₀) / (R₀ - T₀)`, and it is not Lyapunov stable when the
   reverse strict inequality holds.

Stability and instability are relative to forward solutions on `[0, ∞)`
(`MathlibExt.Analysis.ODE.IsLyapunovStable`,
`MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable`).

Liu, Cao and Wu's version (Section 3.1 and Theorem 1): for an imitation function `g` with values in
`[0, 1]`, positive, strictly increasing and continuously differentiable, `β ≥ 0` and `ε, θ > 0`,
the system has the five fixed points above; the four boundary fixed points are unstable, and the
interior fixed point is stable if `(P₁ - S₁)/(T₁ - R₁) < (S₀ - P₀)/(R₀ - T₀)` and unstable if the
reverse inequality holds.

Source: Y. Liu, L. Cao and B. Wu, "General non-linear imitation leads to limit cycles in
eco-evolutionary dynamics", Chaos, Solitons & Fractals 165 (2022), 112817, numbering of
arXiv:2210.10552v1 (the version read): Section 3.1, the fixed points (i)–(v), Theorem 1 and
Eqs. (5)–(6), and Appendix A. -/
theorem local_stability (hG : G.IsDominanceReversal) {g : ℝ → ℝ} (hg : StrictMono g)
    (hgC : ContDiff ℝ 1 g) {β ε θ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hθ : 0 < θ) :
    (∀ y ∈ Icc (0 : Fin 2 → ℝ) 1, G.field g β ε θ y = 0 ↔ y = ![0, 0] ∨ y = ![1, 0] ∨
        y = ![0, 1] ∨ y = ![1, 1] ∨ y = G.interiorEquilibrium θ) ∧
      (0 < G.interiorEquilibrium θ 0 ∧ G.interiorEquilibrium θ 0 < 1 ∧
        0 < G.interiorEquilibrium θ 1 ∧ G.interiorEquilibrium θ 1 < 1) ∧
      (HasFDerivAt (G.field g β ε θ) (LinearMap.toContinuousLinearMap (Matrix.toLin'
          !![g (β * (G.S₀ - G.P₀)) - g (β * (G.P₀ - G.S₀)), 0; 0, -ε])) ![0, 0] ∧
        (g (β * (G.S₀ - G.P₀)) - g (β * (G.P₀ - G.S₀))) * -ε < 0 ∧
        ¬ IsLyapunovStable (G.field g β ε θ) ![0, 0]) ∧
      (HasFDerivAt (G.field g β ε θ) (LinearMap.toContinuousLinearMap (Matrix.toLin'
          !![-(g (β * (G.R₀ - G.T₀)) - g (β * (G.T₀ - G.R₀))), 0; 0, θ * ε])) ![1, 0] ∧
        -(g (β * (G.R₀ - G.T₀)) - g (β * (G.T₀ - G.R₀))) * (θ * ε) < 0 ∧
        ¬ IsLyapunovStable (G.field g β ε θ) ![1, 0]) ∧
      (HasFDerivAt (G.field g β ε θ) (LinearMap.toContinuousLinearMap (Matrix.toLin'
          !![g (β * (G.S₁ - G.P₁)) - g (β * (G.P₁ - G.S₁)), 0; 0, ε])) ![0, 1] ∧
        (g (β * (G.S₁ - G.P₁)) - g (β * (G.P₁ - G.S₁))) * ε < 0 ∧
        ¬ IsLyapunovStable (G.field g β ε θ) ![0, 1]) ∧
      (HasFDerivAt (G.field g β ε θ) (LinearMap.toContinuousLinearMap (Matrix.toLin'
          !![-(g (β * (G.R₁ - G.T₁)) - g (β * (G.T₁ - G.R₁))), 0; 0, -(θ * ε)])) ![1, 1] ∧
        -(g (β * (G.R₁ - G.T₁)) - g (β * (G.T₁ - G.R₁))) * -(θ * ε) < 0 ∧
        ¬ IsLyapunovStable (G.field g β ε θ) ![1, 1]) ∧
      (0 < deriv g 0 →
        ((G.P₁ - G.S₁) / (G.T₁ - G.R₁) < (G.S₀ - G.P₀) / (G.R₀ - G.T₀) →
          IsLocallyExponentiallyStable (G.field g β ε θ) (G.interiorEquilibrium θ)) ∧
        ((G.S₀ - G.P₀) / (G.R₀ - G.T₀) < (G.P₁ - G.S₁) / (G.T₁ - G.R₁) →
          ¬ IsLyapunovStable (G.field g β ε θ) (G.interiorEquilibrium θ))) := by
  obtain ⟨hR0, hS0, hR1, hS1⟩ := hG
  have hG' : G.IsDominanceReversal := ⟨hR0, hS0, hR1, hS1⟩
  obtain ⟨-, hx0, hx1, hn0, hn1, -⟩ := G.interiorEquilibrium_spec hG' hθ
  have hJ (y : Fin 2 → ℝ) := G.hasFDerivAt_field hgC β ε θ y
  have hd (u v : ℝ) (huv : u < v) : g (β * u) < g (β * v) := hg (by nlinarith)
  refine ⟨fun y hy => G.field_eq_zero_iff hG' hg hβ hε hθ hy, ⟨hx0, hx1, hn0, hn1⟩,
    ⟨?_, ?_, G.not_isLyapunovStable_00 hG' hg hgC hβ⟩,
    ⟨?_, ?_, G.not_isLyapunovStable_10 hgC hε hθ⟩,
    ⟨?_, ?_, G.not_isLyapunovStable_01 hgC hε hθ⟩,
    ⟨?_, ?_, G.not_isLyapunovStable_11 hG' hg hgC hβ⟩, fun hg0 => ?_⟩
  · rw [← G.jacobian_corner_00]; exact hJ _
  · exact mul_neg_of_pos_of_neg (sub_pos.2 (hd _ _ (by linarith))) (neg_neg_of_pos hε)
  · rw [← G.jacobian_corner_10]; exact hJ _
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.2 (hd _ _ (by linarith))))
      (mul_pos hθ hε)
  · rw [← G.jacobian_corner_01]; exact hJ _
  · exact mul_neg_of_neg_of_pos (sub_neg.2 (hd _ _ (by linarith))) hε
  · rw [← G.jacobian_corner_11]; exact hJ _
  · exact mul_neg_of_pos_of_neg (neg_pos.2 (sub_neg.2 (hd _ _ (by linarith))))
      (neg_neg_of_pos (mul_pos hθ hε))
  -- the interior equilibrium
  set P := G.interiorEquilibrium θ with hP
  have hPsq : P ∈ Icc (0 : Fin 2 → ℝ) 1 := by
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    exacts [hx0.le, hn0.le, hx1.le, hn1.le]
  have hfP : G.field g β ε θ P = 0 :=
    (G.field_eq_zero_iff hG' hg hβ hε hθ hPsq).2 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  obtain ⟨htr, hdet⟩ := G.jacobian_interior hG' g (β := β) (ε := ε) hθ
  have hk : 0 < P 0 * (1 - P 0) * (2 * β * deriv g 0) :=
    mul_pos (mul_pos hx0 (sub_pos.2 hx1)) (by positivity)
  have hc : 0 < ε * P 1 * (1 - P 1) * (1 + θ) :=
    mul_pos (mul_pos (mul_pos hε hn0) (sub_pos.2 hn1)) (by linarith)
  have hdet_pos : 0 < (G.jacobian g β ε θ P).det := by
    rw [hdet]
    exact mul_pos (neg_pos.2 (mul_neg_of_pos_of_neg hk (G.gapN_neg hG' hx0 hx1))) hc
  have hab : 0 < ((G.R₀ - G.T₀) + θ * (G.S₀ - G.P₀)) - ((G.R₁ - G.T₁) + θ * (G.S₁ - G.P₁)) := by
    nlinarith [mul_pos hθ (sub_pos.2 hS0), mul_pos hθ (sub_pos.2 hS1)]
  have hX := G.gapX_interior hG' hθ
  refine ⟨fun hlt => ?_, fun hgt => ?_⟩
  · -- the Jacobian is Hurwitz
    have hQ := (G.ratio_lt_iff hG').1 hlt
    have hgX : G.gapX (P 1) < 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg h hab.le]
    refine LinearizedStability.globalSolution_decay_of_hasFDerivAt hfP (hJ P) ?_
    rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos]
    exact ⟨by rw [htr]; exact mul_neg_of_pos_of_neg hk hgX, hdet_pos⟩
  · -- the Jacobian has an eigenvalue with positive real part
    have hQ := (G.ratio_gt_iff hG').1 hgt
    have hgX : 0 < G.gapX (P 1) := by
      by_contra h
      push Not at h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h hab.le]
    have hA := (MathlibExt.Biology.Dynamics.PlanarStability.exists_spectrum_re_pos_iff _).2
      (Or.inl (by rw [htr]; exact mul_pos hk hgX))
    refine G.not_isLyapunovStable_of_segments hgC ?_
      (LinearizedInstability.exists_unstable_of_hasFDerivAt hfP (G.contDiff_field hgC β ε θ)
        (hJ P) hA)
    refine ⟨min (min (P 0) (1 - P 0)) (min (P 1) (1 - P 1)),
      lt_min (lt_min hx0 (sub_pos.2 hx1)) (lt_min hn0 (sub_pos.2 hn1)), fun y hy => ?_⟩
    have h0 := abs_sub_lt_of_norm hy 0
    have h1 := abs_sub_lt_of_norm hy 1
    rw [abs_lt] at h0 h1
    have m1 := min_le_left (min (P 0) (1 - P 0)) (min (P 1) (1 - P 1))
    have m2 := min_le_right (min (P 0) (1 - P 0)) (min (P 1) (1 - P 1))
    have m3 := min_le_left (P 0) (1 - P 0)
    have m4 := min_le_right (P 0) (1 - P 0)
    have m5 := min_le_left (P 1) (1 - P 1)
    have m6 := min_le_right (P 1) (1 - P 1)
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    · change 0 ≤ y 0; linarith
    · change 0 ≤ y 1; linarith
    · change y 0 ≤ 1; linarith
    · change y 1 ≤ 1; linarith

end Game

end Domains.Biology.Ecology.ImitationEnvironmentDynamics
