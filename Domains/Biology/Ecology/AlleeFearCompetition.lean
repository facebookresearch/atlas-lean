/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Domains.Biology.Dynamics.PlanarStability
public import Domains.Biology.Dynamics.Logistic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ThresholdBarrier
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import Domains.Biology.Dynamics.LogisticComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Equilibria and bifurcations of the Allee–fear Lotka–Volterra competition model

Work in progress.
-/

@[expose] public noncomputable section

open Set Filter Topology Matrix
open MathlibExt.Biology.Dynamics.PlanarStability

namespace Domains.Biology.Ecology.AlleeFearCompetition

/-- **Allee–fear competition model: growth of the Allee species.** For all real `a`, `p`, `q`,
`x`, `y`, `xDot a p q x y = x ((1 - x) (x - p) / (1 + q y) - a y)`, with the convention that
division by `0` gives `0`. -/
def xDot (a p q x y : ℝ) : ℝ := x * ((1 - x) * (x - p) / (1 + q * y) - a * y)

/-- **Allee–fear competition model: growth of the logistic competitor.** For all real `b`, `c`,
`x`, `y`, `yDot b c x y = b y (1 - y - c x)`. -/
def yDot (b c x y : ℝ) : ℝ := b * y * (1 - y - c * x)

/-- **Allee–fear competition model: planar vector field.** For all real `a`, `b`, `c`, `p`, `q`
and `z : Fin 2 → ℝ`, `field a b c p q z = (xDot a p q (z 0) (z 1), yDot b c (z 0) (z 1))`. -/
def field (a b c p q : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![xDot a p q (z 0) (z 1), yDot b c (z 0) (z 1)]

/-- **Allee–fear competition model: Jacobian matrix.** For all real `a`, `b`, `c`, `p`, `q`, `x`,
`y`, with `d = 1 + q y`, `jacobian a b c p q x y` is the matrix with rows
`((1 - x) (x - p) / d - a y + x (1 + p - 2 x) / d, x (-(1 - x) (x - p) q / d² - a))` and
`(-b c y, b (1 - y - c x) - b y)`, with the convention that division by `0` gives `0`. -/
def jacobian (a b c p q x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 - x) * (x - p) / (1 + q * y) - a * y + x * ((1 + p - 2 * x) / (1 + q * y)),
    x * (-((1 - x) * (x - p) * q / (1 + q * y) ^ 2) - a);
    -(b * c * y), b * (1 - y - c * x) - b * y]

/-- **Allee–fear competition model: coefficient `A₁`.** For all real `a`, `c`, `q`,
`quadA a c q = a c² q + 1`. -/
def quadA (a c q : ℝ) : ℝ := a * c ^ 2 * q + 1

/-- **Allee–fear competition model: coefficient `A₂`.** For all real `a`, `c`, `p`, `q`,
`quadB a c p q = -(2 a c q + a c + p + 1)`. -/
def quadB (a c p q : ℝ) : ℝ := -(2 * a * c * q + a * c + p + 1)

/-- **Allee–fear competition model: coefficient `A₃`.** For all real `a`, `p`, `q`,
`quadC a p q = a + a q + p`. -/
def quadC (a p q : ℝ) : ℝ := a + a * q + p

/-- **Allee–fear competition model: discriminant `Δ`.** For all real `a`, `c`, `p`, `q`,
`disc a c p q = A₂² - 4 A₁ A₃` with `A₁ = quadA a c q`, `A₂ = quadB a c p q`, `A₃ = quadC a p q`
(Mathlib's `discrim`). -/
def disc (a c p q : ℝ) : ℝ := discrim (quadA a c q) (quadB a c p q) (quadC a p q)

/-- **Allee–fear competition model: smaller root.** For all real `a`, `c`, `p`, `q`,
`rootLow a c p q = (-A₂ - √Δ) / (2 A₁)` with `A₁ = quadA a c q`, `A₂ = quadB a c p q`,
`Δ = disc a c p q`, where `√Δ = 0` for `Δ < 0` and division by `0` gives `0`. -/
def rootLow (a c p q : ℝ) : ℝ := (-quadB a c p q - √(disc a c p q)) / (2 * quadA a c q)

/-- **Allee–fear competition model: larger root.** For all real `a`, `c`, `p`, `q`,
`rootHigh a c p q = (-A₂ + √Δ) / (2 A₁)` with `A₁ = quadA a c q`, `A₂ = quadB a c p q`,
`Δ = disc a c p q`, where `√Δ = 0` for `Δ < 0` and division by `0` gives `0`. -/
def rootHigh (a c p q : ℝ) : ℝ := (-quadB a c p q + √(disc a c p q)) / (2 * quadA a c q)

/-- **Allee–fear competition model: saddle-node value of the fear coefficient.** For all real
`a`, `c`, `p`, `qStar a c p = (a² c² + 2 a c p + 2 a c + p² - 4 a - 2 p + 1) /
(4 a (c² p - c p - c + 1))`, with the convention that division by `0` gives `0`. -/
def qStar (a c p : ℝ) : ℝ :=
  (a ^ 2 * c ^ 2 + 2 * a * c * p + 2 * a * c + p ^ 2 - 4 * a - 2 * p + 1) /
    (4 * a * (c ^ 2 * p - c * p - c + 1))

/-- **Allee–fear competition model: interior equilibria.** For all real `a`, `b`, `c`, `p`, `q`,
the set of points `(x, y)` with `0 < x`, `0 < y`, `xDot a p q x y = 0` and `yDot b c x y = 0`. -/
def interiorEquilibria (a b c p q : ℝ) : Set (ℝ × ℝ) :=
  {e | 0 < e.1 ∧ 0 < e.2 ∧ xDot a p q e.1 e.2 = 0 ∧ yDot b c e.1 e.2 = 0}

/-- **Allee–fear competition model: forward solutions.** For all real `a`, `b`, `c`, `p`, `q` and
`x y : ℝ → ℝ`, `IsForwardSolution a b c p q x y` says that at every `t ≥ 0` the function `x` has
derivative `xDot a p q (x t) (y t)` and `y` has derivative `yDot b c (x t) (y t)`, both within
`[0, ∞)` (one-sided at `t = 0`). -/
def IsForwardSolution (a b c p q : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt x (xDot a p q (x t) (y t)) (Ici 0) t ∧
    HasDerivWithinAt y (yDot b c (x t) (y t)) (Ici 0) t

/-! ### Algebra of the equilibria -/

section Algebra

variable {a b c p q : ℝ}

-- The quadratic of the interior equilibria, as the source's isocline condition along `y = 1 - c x`.
private theorem quad_eq (a c p q x : ℝ) :
    quadA a c q * x ^ 2 + quadB a c p q * x + quadC a p q =
      a * (1 - c * x) * (1 + q * (1 - c * x)) - (1 - x) * (x - p) := by
  unfold quadA quadB quadC; ring

-- Along the `y`-nullcline `y = 1 - c x`, `xDot` is `-x` times the quadratic over `1 + q y`.
private theorem xDot_nullcline (a c p q x : ℝ) (hd : 1 + q * (1 - c * x) ≠ 0) :
    xDot a p q x (1 - c * x) =
      -x * (quadA a c q * x ^ 2 + quadB a c p q * x + quadC a p q) / (1 + q * (1 - c * x)) := by
  rw [quad_eq, eq_div_iff hd]
  have h := div_mul_cancel₀ ((1 - x) * (x - p)) hd
  unfold xDot
  linear_combination x * h

private theorem quadA_pos (ha : 0 < a) (hq : 0 < q) (c : ℝ) : 0 < quadA a c q := by
  unfold quadA; positivity

-- Mathlib's quadratic formula, in the form of `rootLow` and `rootHigh`.
private theorem quad_eq_zero_iff (ha : 0 < a) (hq : 0 < q) (hΔ : 0 ≤ disc a c p q) (x : ℝ) :
    quadA a c q * x ^ 2 + quadB a c p q * x + quadC a p q = 0 ↔
      x = rootLow a c p q ∨ x = rootHigh a c p q := by
  have hA := (quadA_pos ha hq c).ne'
  have hs : discrim (quadA a c q) (quadB a c p q) (quadC a p q) =
      √(disc a c p q) * √(disc a c p q) := by
    rw [Real.mul_self_sqrt hΔ]; rfl
  rw [show quadA a c q * x ^ 2 = quadA a c q * (x * x) by ring,
    quadratic_eq_zero_iff hA hs x, or_comm]
  unfold rootLow rootHigh
  ring_nf

-- The factorization through the two roots.
private theorem quad_eq_mul (ha : 0 < a) (hq : 0 < q) (hΔ : 0 ≤ disc a c p q) (x : ℝ) :
    quadA a c q * x ^ 2 + quadB a c p q * x + quadC a p q =
      quadA a c q * (x - rootLow a c p q) * (x - rootHigh a c p q) := by
  have hA := (quadA_pos ha hq c).ne'
  have hs : √(disc a c p q) * √(disc a c p q) =
      quadB a c p q ^ 2 - 4 * quadA a c q * quadC a p q := Real.mul_self_sqrt hΔ
  unfold rootLow rootHigh
  field_simp
  linear_combination hs

private theorem two_mul_rootLow (ha : 0 < a) (hq : 0 < q) :
    2 * quadA a c q * rootLow a c p q + quadB a c p q = -√(disc a c p q) := by
  have hA := (quadA_pos ha hq c).ne'
  unfold rootLow; field_simp; ring

private theorem two_mul_rootHigh (ha : 0 < a) (hq : 0 < q) :
    2 * quadA a c q * rootHigh a c p q + quadB a c p q = √(disc a c p q) := by
  have hA := (quadA_pos ha hq c).ne'
  unfold rootHigh; field_simp; ring

private theorem rootLow_le_rootHigh (ha : 0 < a) (hq : 0 < q) :
    rootLow a c p q ≤ rootHigh a c p q := by
  have hA := quadA_pos ha hq c
  have h1 := two_mul_rootLow (c := c) (p := p) ha hq
  have h2 := two_mul_rootHigh (c := c) (p := p) ha hq
  have := Real.sqrt_nonneg (disc a c p q)
  nlinarith

private theorem rootLow_lt_rootHigh (ha : 0 < a) (hq : 0 < q) (hΔ : 0 < disc a c p q) :
    rootLow a c p q < rootHigh a c p q := by
  have hA := quadA_pos ha hq c
  have h1 := two_mul_rootLow (c := c) (p := p) ha hq
  have h2 := two_mul_rootHigh (c := c) (p := p) ha hq
  have := Real.sqrt_pos.2 hΔ
  nlinarith

-- A negative value of the quadratic forces a positive discriminant (`4 A₁ h = (2 A₁ x + A₂)² - Δ`).
private theorem disc_pos_of_quad_neg (ha : 0 < a) (hq : 0 < q) {x : ℝ}
    (hx : quadA a c q * x ^ 2 + quadB a c p q * x + quadC a p q < 0) : 0 < disc a c p q := by
  have hA := quadA_pos ha hq c
  have : 4 * quadA a c q * (quadA a c q * x ^ 2 + quadB a c p q * x + quadC a p q) =
      (2 * quadA a c q * x + quadB a c p q) ^ 2 - disc a c p q := by
    unfold disc discrim; ring
  nlinarith [sq_nonneg (2 * quadA a c q * x + quadB a c p q)]

-- With `Δ = 0` both roots are the vertex `-A₂ / (2 A₁)`.
private theorem rootLow_eq_of_disc_eq_zero (hΔ : disc a c p q = 0) :
    rootLow a c p q = -quadB a c p q / (2 * quadA a c q) := by
  unfold rootLow; rw [hΔ, Real.sqrt_zero, sub_zero]

private theorem rootHigh_eq_of_disc_eq_zero (hΔ : disc a c p q = 0) :
    rootHigh a c p q = -quadB a c p q / (2 * quadA a c q) := by
  unfold rootHigh; rw [hΔ, Real.sqrt_zero, add_zero]

-- `Δ` is affine in `q`, vanishing at `q⋆`.
private theorem disc_eq_qStar (ha : 0 < a) (hden : c ^ 2 * p - c * p - c + 1 ≠ 0) (q : ℝ) :
    disc a c p q = 4 * a * (c ^ 2 * p - c * p - c + 1) * (qStar a c p - q) := by
  have h4 : 4 * a * (c ^ 2 * p - c * p - c + 1) ≠ 0 := mul_ne_zero (by positivity) hden
  unfold qStar
  rw [mul_sub, mul_div_cancel₀ _ h4]
  unfold disc discrim quadA quadB quadC
  ring

/-- Interior equilibria are the points `(x, 1 - c x)` with `x` a root of the quadratic. -/
private theorem mem_interiorEquilibria_iff (hb : 0 < b) (hq : 0 < q) (x y : ℝ) :
    (x, y) ∈ interiorEquilibria a b c p q ↔
      0 < x ∧ 0 < 1 - c * x ∧ y = 1 - c * x ∧
        quadA a c q * x ^ 2 + quadB a c p q * x + quadC a p q = 0 := by
  change (0 < x ∧ 0 < y ∧ xDot a p q x y = 0 ∧ yDot b c x y = 0) ↔ _
  constructor
  · rintro ⟨hx, hy, hf, hg⟩
    have hy' : y = 1 - c * x := by
      unfold yDot at hg
      have : 1 - y - c * x = 0 := by
        rcases mul_eq_zero.1 hg with h | h
        · exact absurd h (mul_pos hb hy).ne'
        · exact h
      linarith
    subst hy'
    refine ⟨hx, hy, rfl, ?_⟩
    have hd : 1 + q * (1 - c * x) ≠ 0 := by positivity
    rw [xDot_nullcline a c p q x hd] at hf
    rcases div_eq_zero_iff.1 hf with h | h
    · rcases mul_eq_zero.1 h with h | h
      · linarith
      · exact h
    · exact absurd h hd
  · rintro ⟨hx, hy, rfl, hquad⟩
    refine ⟨hx, hy, ?_, ?_⟩
    · have hd : 1 + q * (1 - c * x) ≠ 0 := by positivity
      rw [xDot_nullcline a c p q x hd, hquad]; ring
    · unfold yDot; ring


-- Values of the quadratic at `x = 1`, `x = p` and `x = 1 / c`.
private theorem quad_one (a c p q : ℝ) :
    quadA a c q * 1 ^ 2 + quadB a c p q * 1 + quadC a p q = a * (1 - c) * (1 + q * (1 - c)) := by
  rw [quad_eq]; ring

private theorem quad_p (a c p q : ℝ) :
    quadA a c q * p ^ 2 + quadB a c p q * p + quadC a p q =
      a * (1 - c * p) * (1 + q * (1 - c * p)) := by
  rw [quad_eq]; ring

private theorem quad_inv (a c p q : ℝ) (hc : c ≠ 0) :
    quadA a c q * (1 / c) ^ 2 + quadB a c p q * (1 / c) + quadC a p q =
      -((1 - 1 / c) * (1 / c - p)) := by
  rw [quad_eq, mul_one_div_cancel hc]; ring

-- Sum of the roots: `A₁ (x₁ + x₂) = -A₂`.
private theorem rootLow_add_rootHigh (ha : 0 < a) (hq : 0 < q) :
    quadA a c q * (rootLow a c p q + rootHigh a c p q) = -quadB a c p q := by
  have h1 := two_mul_rootLow (c := c) (p := p) ha hq
  have h2 := two_mul_rootHigh (c := c) (p := p) ha hq
  linarith

-- For `c p < 1` the vertex `-A₂ / (2 A₁)` of the quadratic lies to the right of `p`.
private theorem two_mul_p_lt (ha : 0 < a) (hc : 0 < c) (hq : 0 < q) (hp1 : p < 1)
    (hcp : c * p < 1) : 2 * quadA a c q * p < -quadB a c p q := by
  unfold quadA quadB
  have h1 : 0 < a * c * (2 * q * (1 - c * p) + 1) := by
    have : 0 < 2 * q * (1 - c * p) + 1 := by nlinarith
    positivity
  nlinarith

/-- Two interior equilibria for `0 < c < 1`, `Δ > 0`, `2 A₁ + A₂ > 0`. -/
private theorem interiorEquilibria_eq_pair (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p)
    (hp1 : p < 1) (hq : 0 < q) (hc1 : c < 1) (hΔ : 0 < disc a c p q)
    (hv : 0 < 2 * quadA a c q + quadB a c p q) :
    p < rootLow a c p q ∧ rootLow a c p q < rootHigh a c p q ∧ rootHigh a c p q < 1 ∧
      interiorEquilibria a b c p q =
        {(rootLow a c p q, 1 - c * rootLow a c p q), (rootHigh a c p q, 1 - c * rootHigh a c p q)} := by
  have hA := quadA_pos ha hq c
  have hlt := rootLow_lt_rootHigh (p := p) ha hq hΔ
  have hsum := rootLow_add_rootHigh (c := c) (p := p) ha hq
  have hcp : c * p < 1 := by nlinarith
  have hvp := two_mul_p_lt ha hc hq hp1 hcp
  have h1 := quad_one a c p q
  have hp' := quad_p a c p q
  rw [quad_eq_mul ha hq hΔ.le] at h1 hp'
  have h1pos : 0 < a * (1 - c) * (1 + q * (1 - c)) := by
    have : 0 < 1 - c := by linarith
    positivity
  have hppos : 0 < a * (1 - c * p) * (1 + q * (1 - c * p)) := by
    have : 0 < 1 - c * p := by linarith
    positivity
  have hH : rootHigh a c p q < 1 := by
    by_contra hcon
    push Not at hcon
    have hprod : 0 < (1 - rootLow a c p q) * (1 - rootHigh a c p q) := by
      have := h1 ▸ h1pos
      have h' : 0 < quadA a c q * ((1 - rootLow a c p q) * (1 - rootHigh a c p q)) := by
        linarith [this, show quadA a c q * (1 - rootLow a c p q) * (1 - rootHigh a c p q) =
          quadA a c q * ((1 - rootLow a c p q) * (1 - rootHigh a c p q)) by ring]
      exact pos_of_mul_pos_right h' hA.le
    have : 1 < rootLow a c p q := by nlinarith
    nlinarith
  have hL : p < rootLow a c p q := by
    by_contra hcon
    push Not at hcon
    have hprod : 0 < (p - rootLow a c p q) * (p - rootHigh a c p q) := by
      have h' : 0 < quadA a c q * ((p - rootLow a c p q) * (p - rootHigh a c p q)) := by
        linarith [hp' ▸ hppos, show quadA a c q * (p - rootLow a c p q) * (p - rootHigh a c p q) =
          quadA a c q * ((p - rootLow a c p q) * (p - rootHigh a c p q)) by ring]
      exact pos_of_mul_pos_right h' hA.le
    have : rootHigh a c p q < p := by nlinarith
    nlinarith
  refine ⟨hL, hlt, hH, ?_⟩
  ext ⟨x, y⟩
  rw [mem_interiorEquilibria_iff hb hq, quad_eq_zero_iff ha hq hΔ.le]
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨-, -, rfl, rfl | rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by linarith, ?_, rfl, Or.inl rfl⟩
      nlinarith
    · refine ⟨by linarith, ?_, rfl, Or.inr rfl⟩
      nlinarith

/-- One interior equilibrium (the double root) for `0 < c < 1`, `Δ = 0`, `2 A₁ + A₂ > 0`. -/
private theorem interiorEquilibria_eq_double (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p)
    (hp1 : p < 1) (hq : 0 < q) (hc1 : c < 1) (hΔ : disc a c p q = 0)
    (hv : 0 < 2 * quadA a c q + quadB a c p q) :
    rootLow a c p q = rootHigh a c p q ∧ p < rootLow a c p q ∧ rootLow a c p q < 1 ∧
      interiorEquilibria a b c p q = {(rootLow a c p q, 1 - c * rootLow a c p q)} := by
  have hA := quadA_pos ha hq c
  have hcp : c * p < 1 := by nlinarith
  have hvp := two_mul_p_lt ha hc hq hp1 hcp
  have hL := rootLow_eq_of_disc_eq_zero hΔ
  have hH := rootHigh_eq_of_disc_eq_zero hΔ
  have hpL : p < rootLow a c p q := by
    rw [hL, lt_div_iff₀ (by positivity)]; linarith
  have hL1 : rootLow a c p q < 1 := by
    rw [hL, div_lt_iff₀ (by positivity)]; linarith
  refine ⟨hL.trans hH.symm, hpL, hL1, ?_⟩
  ext ⟨x, y⟩
  rw [mem_interiorEquilibria_iff hb hq, quad_eq_zero_iff ha hq hΔ.ge, ← hL.trans hH.symm,
    or_self]
  simp only [mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨-, -, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by linarith, by nlinarith, rfl, rfl⟩

-- At `c = 1` the quadratic factors as `(x - 1) ((a q + 1) x - (a + a q + p))`.
private theorem quad_c_one (a p q x : ℝ) :
    quadA a 1 q * x ^ 2 + quadB a 1 p q * x + quadC a p q =
      (x - 1) * ((a * q + 1) * x - (a + a * q + p)) := by
  unfold quadA quadB quadC; ring

private theorem disc_c_one (a p q : ℝ) : disc a 1 p q = (1 - a - p) ^ 2 := by
  unfold disc discrim quadA quadB quadC; ring

private theorem two_quadA_add_quadB_c_one (a p q : ℝ) :
    2 * quadA a 1 q + quadB a 1 p q = 1 - a - p := by
  unfold quadA quadB; ring

/-- At `c = 1`: the roots are `1` and `(a + a q + p) / (a q + 1)`; for `a + p < 1` there is one
interior equilibrium, the smaller root; for `a + p ≥ 1` there is none. -/
private theorem interiorEquilibria_c_one (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) :
    (∀ x, quadA a 1 q * x ^ 2 + quadB a 1 p q * x + quadC a p q = 0 ↔
      x = 1 ∨ x = (a + a * q + p) / (a * q + 1)) ∧
    (a + p < 1 ↔ 0 < disc a 1 p q ∧ 0 < 2 * quadA a 1 q + quadB a 1 p q) ∧
    (a + p < 1 → rootLow a 1 p q = (a + a * q + p) / (a * q + 1) ∧
      interiorEquilibria a b 1 p q = {(rootLow a 1 p q, 1 - 1 * rootLow a 1 p q)}) ∧
    (1 ≤ a + p → interiorEquilibria a b 1 p q = ∅) := by
  have hden : 0 < a * q + 1 := by positivity
  have hroots : ∀ x, quadA a 1 q * x ^ 2 + quadB a 1 p q * x + quadC a p q = 0 ↔
      x = 1 ∨ x = (a + a * q + p) / (a * q + 1) := by
    intro x
    rw [quad_c_one, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_div_iff hden.ne', mul_comm]
  refine ⟨hroots, ?_, ?_, ?_⟩
  · rw [disc_c_one, two_quadA_add_quadB_c_one]
    constructor
    · intro h; exact ⟨by nlinarith, by linarith⟩
    · rintro ⟨-, h⟩; linarith
  · intro h
    have hL : rootLow a 1 p q = (a + a * q + p) / (a * q + 1) := by
      unfold rootLow
      rw [disc_c_one, Real.sqrt_sq (by linarith)]
      unfold quadA quadB
      field_simp
      ring
    refine ⟨hL, ?_⟩
    ext ⟨x, y⟩
    rw [mem_interiorEquilibria_iff hb hq, hroots]
    simp only [mem_singleton_iff, Prod.mk.injEq, hL]
    constructor
    · rintro ⟨-, h1, rfl, rfl | rfl⟩
      · simp at h1
      · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨by positivity, ?_, rfl, Or.inr rfl⟩
      rw [one_mul, sub_pos, div_lt_one hden]; linarith
  · intro h
    ext ⟨x, y⟩
    rw [mem_interiorEquilibria_iff hb hq, hroots]
    simp only [mem_empty_iff_false, iff_false, not_and]
    rintro hx h1 - (rfl | rfl)
    · simp at h1
    · rw [one_mul, sub_pos, div_lt_one hden] at h1; linarith

/-- For `c > 1` and `p < 1 / c` the smaller root gives the only interior equilibrium. -/
private theorem interiorEquilibria_eq_low (ha : 0 < a) (hb : 0 < b) (hc : 1 < c) (hp : 0 < p)
    (hq : 0 < q) (hpc : p < 1 / c) :
    0 < disc a c p q ∧ p < rootLow a c p q ∧ rootLow a c p q < 1 / c ∧ 1 / c < rootHigh a c p q ∧
      interiorEquilibria a b c p q = {(rootLow a c p q, 1 - c * rootLow a c p q)} := by
  have hc0 : 0 < c := by linarith
  have hA := quadA_pos ha hq c
  have hcp : c * p < 1 := by rwa [lt_div_iff₀ hc0, mul_comm] at hpc
  have hinv := quad_inv a c p q hc0.ne'
  have hinvneg : -((1 - 1 / c) * (1 / c - p)) < 0 := by
    have : 0 < 1 - 1 / c := by rw [sub_pos, div_lt_one hc0]; exact hc
    have : 0 < 1 / c - p := by linarith
    nlinarith
  have hΔ : 0 < disc a c p q := disc_pos_of_quad_neg ha hq (hinv ▸ hinvneg)
  have hp' := quad_p a c p q
  have hppos : 0 < a * (1 - c * p) * (1 + q * (1 - c * p)) := by
    have : 0 < 1 - c * p := by linarith
    positivity
  rw [quad_eq_mul ha hq hΔ.le] at hinv hp'
  have hlt := rootLow_lt_rootHigh (p := p) ha hq hΔ
  have hmid : rootLow a c p q < 1 / c ∧ 1 / c < rootHigh a c p q := by
    have h' : quadA a c q * ((1 / c - rootLow a c p q) * (1 / c - rootHigh a c p q)) < 0 := by
      linarith [hinv ▸ hinvneg, show quadA a c q * (1 / c - rootLow a c p q) *
        (1 / c - rootHigh a c p q) = quadA a c q * ((1 / c - rootLow a c p q) *
          (1 / c - rootHigh a c p q)) by ring]
    have hneg : (1 / c - rootLow a c p q) * (1 / c - rootHigh a c p q) < 0 :=
      neg_of_mul_neg_right h' hA.le
    constructor <;> nlinarith
  have hL : p < rootLow a c p q := by
    have h' : 0 < quadA a c q * ((p - rootLow a c p q) * (p - rootHigh a c p q)) := by
      linarith [hp' ▸ hppos, show quadA a c q * (p - rootLow a c p q) * (p - rootHigh a c p q) =
        quadA a c q * ((p - rootLow a c p q) * (p - rootHigh a c p q)) by ring]
    have hprod : 0 < (p - rootLow a c p q) * (p - rootHigh a c p q) :=
      pos_of_mul_pos_right h' hA.le
    nlinarith [hmid.2]
  refine ⟨hΔ, hL, hmid.1, hmid.2, ?_⟩
  ext ⟨x, y⟩
  rw [mem_interiorEquilibria_iff hb hq, quad_eq_zero_iff ha hq hΔ.le]
  simp only [mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨-, h1, rfl, rfl | rfl⟩
    · exact ⟨rfl, rfl⟩
    · have : c * (1 / c) < c * rootHigh a c p q := mul_lt_mul_of_pos_left hmid.2 hc0
      rw [mul_one_div_cancel hc0.ne'] at this
      linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨by linarith, ?_, rfl, Or.inl rfl⟩
    have : c * rootLow a c p q < c * (1 / c) := mul_lt_mul_of_pos_left hmid.1 hc0
    rw [mul_one_div_cancel hc0.ne'] at this
    linarith

end Algebra

/-! ### Linearization -/

section Linearization

variable {a b c p q : ℝ}

-- `field` has Fréchet derivative `jacobian` wherever `1 + q y ≠ 0`.
private theorem hasFDerivAt_field (a b c p q x y : ℝ) (hd : 1 + q * y ≠ 0) :
    HasFDerivAt (field a b c p q)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian a b c p q x y))) ![x, y] := by
  have hX := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (![x, y] : Fin 2 → ℝ)
  have hY := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (![x, y] : Fin 2 → ℝ)
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun z : Fin 2 → ℝ => xDot a p q (z 0) (z 1)) _ _
    simp only [xDot, div_eq_mul_inv]
    have hden : HasFDerivAt (fun z : Fin 2 → ℝ => 1 + q * z 1) _ (![x, y] : Fin 2 → ℝ) :=
      (hY.const_mul q).const_add 1
    have hinv : HasFDerivAt (fun z : Fin 2 → ℝ => (1 + q * z 1)⁻¹) _ (![x, y] : Fin 2 → ℝ) :=
      (hasDerivAt_inv (x := 1 + q * y) hd).comp_hasFDerivAt (![x, y] : Fin 2 → ℝ) hden
    refine (hX.fun_mul ((((hX.const_sub 1).fun_mul (hX.sub_const p)).fun_mul hinv).fun_sub
      (hY.const_mul a))).congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, jacobian]
    field_simp
    ring
  · change HasFDerivAt (fun z : Fin 2 → ℝ => yDot b c (z 0) (z 1)) _ _
    simp only [yDot]
    refine ((hY.const_mul b).fun_mul ((hY.const_sub 1).fun_sub (hX.const_mul c))).congr_fderiv ?_
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, jacobian]
    ring

private theorem jacobian_one_zero (a b c p q : ℝ) :
    jacobian a b c p q 1 0 = !![p - 1, -a; 0, b * (1 - c)] := by
  ext i j; fin_cases i <;> fin_cases j
  · change (1 - 1) * (1 - p) / (1 + q * 0) - a * 0 + 1 * ((1 + p - 2 * 1) / (1 + q * 0)) = p - 1
    simp only [sub_self, zero_mul, zero_div, mul_zero, add_zero, sub_zero, div_one, one_mul,
      zero_add]
    ring
  · change 1 * (-((1 - 1) * (1 - p) * q / (1 + q * 0) ^ 2) - a) = -a
    simp only [sub_self, zero_mul, zero_div, neg_zero, zero_sub, one_mul]
  · change -(b * c * 0) = 0
    simp only [mul_zero, neg_zero]
  · change b * (1 - 0 - c * 1) - b * 0 = b * (1 - c)
    simp only [sub_zero, mul_one, mul_zero]

private theorem jacobian_p_zero (a b c p q : ℝ) :
    jacobian a b c p q p 0 = !![p * (1 - p), -(p * a); 0, b * (1 - c * p)] := by
  ext i j; fin_cases i <;> fin_cases j
  · change (1 - p) * (p - p) / (1 + q * 0) - a * 0 + p * ((1 + p - 2 * p) / (1 + q * 0)) =
      p * (1 - p)
    simp only [sub_self, mul_zero, zero_div, add_zero, sub_zero, div_one, zero_add]
    ring
  · change p * (-((1 - p) * (p - p) * q / (1 + q * 0) ^ 2) - a) = -(p * a)
    simp only [sub_self, mul_zero, zero_mul, zero_div, neg_zero, zero_sub, mul_neg]
  · change -(b * c * 0) = 0
    simp only [mul_zero, neg_zero]
  · change b * (1 - 0 - c * p) - b * 0 = b * (1 - c * p)
    simp only [sub_zero, mul_zero]

-- The complex spectrum of an upper triangular real `2 × 2` matrix is its diagonal.
private theorem mem_spectrum_triangular (α β γ : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((!![α, β; 0, γ] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) ↔
      z = α ∨ z = γ := by
  rw [mem_spectrum_iff_isCharRoot, IsCharRoot, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  push_cast
  constructor
  · intro h
    have : (z - α) * (z - γ) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · left; linear_combination h
    · right; linear_combination h
  · rintro (rfl | rfl) <;> ring

-- The trace–determinant type of an upper triangular matrix with real diagonal `α`, `γ`.
private theorem linearType_triangular (α β γ : ℝ) :
    (α < 0 → γ < 0 → linearType (!![α, β; 0, γ] : Matrix (Fin 2) (Fin 2) ℝ).trace
      (!![α, β; 0, γ] : Matrix (Fin 2) (Fin 2) ℝ).det = .stableNode) ∧
    (0 < α → 0 < γ → linearType (!![α, β; 0, γ] : Matrix (Fin 2) (Fin 2) ℝ).trace
      (!![α, β; 0, γ] : Matrix (Fin 2) (Fin 2) ℝ).det = .unstableNode) ∧
    (α * γ < 0 → linearType (!![α, β; 0, γ] : Matrix (Fin 2) (Fin 2) ℝ).trace
      (!![α, β; 0, γ] : Matrix (Fin 2) (Fin 2) ℝ).det = .saddle) ∧
    (γ = 0 → linearType (!![α, β; 0, γ] : Matrix (Fin 2) (Fin 2) ℝ).trace
      (!![α, β; 0, γ] : Matrix (Fin 2) (Fin 2) ℝ).det = .degenerate) := by
  simp only [Matrix.trace_fin_two_of, Matrix.det_fin_two_of, mul_zero, sub_zero]
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_, fun h => ?_⟩
  · rw [linearType_eq_stableNode_iff]
    exact ⟨mul_pos_of_neg_of_neg h1 h2, by linarith, by nlinarith [sq_nonneg (α - γ)]⟩
  · rw [linearType_eq_unstableNode_iff]
    exact ⟨mul_pos h1 h2, by linarith, by nlinarith [sq_nonneg (α - γ)]⟩
  · rwa [linearType_eq_saddle_iff]
  · rw [linearType_eq_degenerate_iff, h, mul_zero]

-- At an interior equilibrium the off-diagonal product is positive, the `(1, 1)` entry is
-- negative, and the determinant is `b x y (2 A₁ x + A₂) / (1 + q y)`.
private theorem interior_jacobian (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hq : 0 < q) {x : ℝ}
    (hmem : (x, 1 - c * x) ∈ interiorEquilibria a b c p q) :
    0 < jacobian a b c p q x (1 - c * x) 0 1 * jacobian a b c p q x (1 - c * x) 1 0 ∧
      jacobian a b c p q x (1 - c * x) 1 1 < 0 ∧
      (jacobian a b c p q x (1 - c * x)).det =
        b * x * (1 - c * x) * (2 * quadA a c q * x + quadB a c p q) / (1 + q * (1 - c * x)) := by
  obtain ⟨hx, hy, -, hquad⟩ := (mem_interiorEquilibria_iff hb hq x _).1 hmem
  set y := 1 - c * x with hy_def
  have hd : 0 < 1 + q * y := by positivity
  have hrel : (1 - x) * (x - p) = a * y * (1 + q * y) := by
    rw [quad_eq] at hquad; linarith
  have h01 : jacobian a b c p q x y 0 1 =
      x * (-(a * y * (1 + q * y) * q / (1 + q * y) ^ 2) - a) := by
    change x * (-((1 - x) * (x - p) * q / (1 + q * y) ^ 2) - a) = _
    rw [hrel]
  have h10 : jacobian a b c p q x y 1 0 = -(b * c * y) := rfl
  have h11 : jacobian a b c p q x y 1 1 = -(b * y) := by
    change b * (1 - y - c * x) - b * y = _
    rw [hy_def]; ring
  have h00 : jacobian a b c p q x y 0 0 = x * ((1 + p - 2 * x) / (1 + q * y)) := by
    change (1 - x) * (x - p) / (1 + q * y) - a * y + x * ((1 + p - 2 * x) / (1 + q * y)) = _
    rw [hrel]
    field_simp
    ring
  have hneg01 : jacobian a b c p q x y 0 1 < 0 := by
    rw [h01]
    have : 0 < a * y * (1 + q * y) * q / (1 + q * y) ^ 2 := by positivity
    nlinarith
  have hneg10 : jacobian a b c p q x y 1 0 < 0 := by rw [h10]; nlinarith [mul_pos hb hc]
  refine ⟨mul_pos_of_neg_of_neg hneg01 hneg10, by rw [h11]; nlinarith, ?_⟩
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  unfold quadA quadB
  field_simp
  rw [hy_def]
  ring

-- Classification from a positive off-diagonal product and a negative `(1, 1)` entry.
private theorem linearType_of_offDiag (M : Matrix (Fin 2) (Fin 2) ℝ) (h01 : 0 < M 0 1 * M 1 0)
    (h11 : M 1 1 < 0) :
    (M.det < 0 → linearType M.trace M.det = .saddle) ∧
    (0 < M.det → linearType M.trace M.det = .stableNode) ∧
    (M.det = 0 → linearType M.trace M.det = .degenerate ∧ M.trace < 0) := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  refine ⟨fun h => (linearType_eq_saddle_iff).2 h, fun h => ?_, fun h => ?_⟩
  · have h00 : M 0 0 < 0 := by nlinarith
    exact (linearType_eq_stableNode_iff).2
      ⟨h, by linarith, by nlinarith [sq_nonneg (M 0 0 - M 1 1)]⟩
  · have h00 : M 0 0 < 0 := by nlinarith
    exact ⟨(linearType_eq_degenerate_iff).2 h, by linarith⟩

end Linearization

section Stability

variable {a b c p q : ℝ}

-- The linear type of the interior equilibria: `E₁*` saddle, `E₂*` stable node, `E₃*` degenerate.
private theorem interior_stability (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hq : 0 < q) {x : ℝ}
    (hmem : (x, 1 - c * x) ∈ interiorEquilibria a b c p q) :
    (x = rootLow a c p q → 0 < disc a c p q →
      linearType (jacobian a b c p q x (1 - c * x)).trace
        (jacobian a b c p q x (1 - c * x)).det = .saddle) ∧
    (x = rootHigh a c p q → 0 < disc a c p q →
      linearType (jacobian a b c p q x (1 - c * x)).trace
        (jacobian a b c p q x (1 - c * x)).det = .stableNode) ∧
    (disc a c p q = 0 →
      linearType (jacobian a b c p q x (1 - c * x)).trace
        (jacobian a b c p q x (1 - c * x)).det = .degenerate ∧
      (jacobian a b c p q x (1 - c * x)).trace < 0) := by
  obtain ⟨h01, h11, hdet⟩ := interior_jacobian ha hb hc hq hmem
  obtain ⟨hs, hn, hdg⟩ := linearType_of_offDiag _ h01 h11
  obtain ⟨hx, hy, -, hquad⟩ := (mem_interiorEquilibria_iff hb hq x _).1 hmem
  have hd : 0 < 1 + q * (1 - c * x) := by positivity
  have hbxy : 0 < b * x * (1 - c * x) := by positivity
  refine ⟨fun hL hΔ => hs ?_, fun hH hΔ => hn ?_, fun hΔ => hdg ?_⟩
  · have h2 : 2 * quadA a c q * x + quadB a c p q = -√(disc a c p q) := by
      rw [hL]; exact two_mul_rootLow ha hq
    rw [hdet, h2]
    have := Real.sqrt_pos.2 hΔ
    exact div_neg_of_neg_of_pos (by nlinarith) hd
  · have h2 : 2 * quadA a c q * x + quadB a c p q = √(disc a c p q) := by
      rw [hH]; exact two_mul_rootHigh ha hq
    rw [hdet, h2]
    have := Real.sqrt_pos.2 hΔ
    exact div_pos (by positivity) hd
  · have h0 : 2 * quadA a c q * x + quadB a c p q = 0 := by
      rcases (quad_eq_zero_iff ha hq hΔ.ge x).1 hquad with rfl | rfl
      · rw [two_mul_rootLow ha hq, hΔ, Real.sqrt_zero, neg_zero]
      · rw [two_mul_rootHigh ha hq, hΔ, Real.sqrt_zero]
    rw [hdet, h0, mul_zero, zero_div]

/-! ### The saddle-node bifurcation in the fear coefficient -/

-- For `0 < c < 1` and `0 < p < 1`, the denominator of `q⋆` is positive.
private theorem qStar_den_pos (hc : 0 < c) (hc1 : c < 1) (hp : 0 < p) (hp1 : p < 1) :
    0 < c ^ 2 * p - c * p - c + 1 := by
  have : c ^ 2 * p - c * p - c + 1 = (1 - c) * (1 - c * p) := by ring
  rw [this]
  have : 0 < 1 - c * p := by nlinarith
  have : 0 < 1 - c := by linarith
  positivity

-- No interior equilibrium when the discriminant is negative.
private theorem interiorEquilibria_eq_empty (hb : 0 < b) (hq : 0 < q) (hΔ : disc a c p q < 0) :
    interiorEquilibria a b c p q = ∅ := by
  ext ⟨x, y⟩
  simp only [mem_empty_iff_false, iff_false]
  intro hmem
  obtain ⟨-, -, -, hquad⟩ := (mem_interiorEquilibria_iff hb hq x y).1 hmem
  have := discrim_eq_sq_of_quadratic_eq_zero (x := x)
    (show quadA a c q * (x * x) + quadB a c p q * x + quadC a p q = 0 by linear_combination hquad)
  have h2 : 0 ≤ disc a c p q := by
    rw [disc, this]; positivity
  linarith

-- Continuity of the two roots in `q` where `A₁ ≠ 0`.
private theorem continuousAt_rootLow_q (a c p q₀ : ℝ) (hA : quadA a c q₀ ≠ 0) :
    ContinuousAt (rootLow a c p) q₀ := by
  have h1 : ContinuousAt (fun q => -quadB a c p q - √(disc a c p q)) q₀ := by
    simp only [quadB, disc, discrim, quadA, quadC]; fun_prop
  have h2 : ContinuousAt (fun q => 2 * quadA a c q) q₀ := by unfold quadA; fun_prop
  exact h1.div h2 (mul_ne_zero two_ne_zero hA)

private theorem continuousAt_rootHigh_q (a c p q₀ : ℝ) (hA : quadA a c q₀ ≠ 0) :
    ContinuousAt (rootHigh a c p) q₀ := by
  have h1 : ContinuousAt (fun q => -quadB a c p q + √(disc a c p q)) q₀ := by
    simp only [quadB, disc, discrim, quadA, quadC]; fun_prop
  have h2 : ContinuousAt (fun q => 2 * quadA a c q) q₀ := by unfold quadA; fun_prop
  exact h1.div h2 (mul_ne_zero two_ne_zero hA)

/-- The saddle-node bifurcation at `q = q⋆` for `0 < c < 1`. -/
private theorem saddleNode (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1) (hp : 0 < p)
    (hp1 : p < 1) :
    (∀ q, disc a c p q = 0 ↔ q = qStar a c p) ∧
    (∀ q, 0 < disc a c p q ↔ q < qStar a c p) ∧
    (∀ q, 0 < q → q < qStar a c p → 0 < 2 * quadA a c q + quadB a c p q →
      (interiorEquilibria a b c p q).ncard = 2) ∧
    (∀ q, 0 < q → q = qStar a c p → 0 < 2 * quadA a c q + quadB a c p q →
      (interiorEquilibria a b c p q).ncard = 1) ∧
    (∀ q, 0 < q → qStar a c p < q → interiorEquilibria a b c p q = ∅) ∧
    (0 < qStar a c p → rootLow a c p (qStar a c p) = rootHigh a c p (qStar a c p) ∧
      ContinuousAt (rootLow a c p) (qStar a c p) ∧ ContinuousAt (rootHigh a c p) (qStar a c p)) := by
  have hK := qStar_den_pos hc hc1 hp hp1
  have hdisc := disc_eq_qStar (c := c) (p := p) ha hK.ne'
  have h4 : 0 < 4 * a * (c ^ 2 * p - c * p - c + 1) := by positivity
  have hzero : ∀ q, disc a c p q = 0 ↔ q = qStar a c p := by
    intro q
    rw [hdisc, mul_eq_zero, sub_eq_zero, or_iff_right h4.ne']
    exact eq_comm
  have hpos : ∀ q, 0 < disc a c p q ↔ q < qStar a c p := by
    intro q
    rw [hdisc]
    constructor
    · intro h; by_contra hcon; push Not at hcon; nlinarith
    · intro h; exact mul_pos h4 (by linarith)
  refine ⟨hzero, hpos, fun q hq hlt hv => ?_, fun q hq heq hv => ?_, fun q hq hlt => ?_,
    fun hqs => ?_⟩
  · obtain ⟨-, hne, -, hset⟩ := interiorEquilibria_eq_pair ha hb hc hp hp1 hq hc1
      ((hpos q).2 hlt) hv
    rw [hset, Set.ncard_pair]
    intro h
    exact hne.ne (Prod.mk.inj h).1
  · obtain ⟨-, -, -, hset⟩ := interiorEquilibria_eq_double ha hb hc hp hp1 hq hc1
      ((hzero q).2 heq) hv
    rw [hset, Set.ncard_singleton]
  · apply interiorEquilibria_eq_empty hb hq
    rw [hdisc]
    nlinarith
  · have hA := (quadA_pos ha hqs c).ne'
    have hΔ := (hzero (qStar a c p)).2 rfl
    exact ⟨(rootLow_eq_of_disc_eq_zero hΔ).trans (rootHigh_eq_of_disc_eq_zero hΔ).symm,
      continuousAt_rootLow_q a c p _ hA, continuousAt_rootHigh_q a c p _ hA⟩


end Stability

/-! ### Basic properties of forward solutions -/

section Dynamics

open MathlibExt.Analysis.ODE.BarrierDissipation MathlibExt.Analysis.ODE.ThresholdBarrier
open MathlibExt.Biology.Dynamics.Logistic

variable {a b c p q : ℝ} {x y : ℝ → ℝ}

private theorem IsForwardSolution.continuousOn_x (h : IsForwardSolution a b c p q x y) :
    ContinuousOn x (Ici 0) := fun t ht => (h t ht).1.continuousWithinAt

private theorem IsForwardSolution.continuousOn_y (h : IsForwardSolution a b c p q x y) :
    ContinuousOn y (Ici 0) := fun t ht => (h t ht).2.continuousWithinAt

private theorem IsForwardSolution.hasDerivAt_x (h : IsForwardSolution a b c p q x y) {t : ℝ}
    (ht : 0 < t) : HasDerivAt x (xDot a p q (x t) (y t)) t :=
  (h t ht.le).1.hasDerivAt (Ici_mem_nhds ht)

private theorem IsForwardSolution.hasDerivAt_y (h : IsForwardSolution a b c p q x y) {t : ℝ}
    (ht : 0 < t) : HasDerivAt y (yDot b c (x t) (y t)) t :=
  (h t ht.le).2.hasDerivAt (Ici_mem_nhds ht)

-- The linear continuations to negative times have two-sided derivatives on `[0, ∞)`.
private theorem IsForwardSolution.hasDerivAt_extend_x (h : IsForwardSolution a b c p q x y)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => if 0 ≤ s then x s else x 0 + s • xDot a p q (x 0) (y 0))
      (xDot a p q (x t) (y t)) t :=
  hasDerivAt_extend (X := x) (F := fun s => xDot a p q (x s) (y s)) (fun s hs => (h s hs).1) ht

private theorem IsForwardSolution.hasDerivAt_extend_y (h : IsForwardSolution a b c p q x y)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => if 0 ≤ s then y s else y 0 + s • yDot b c (x 0) (y 0))
      (yDot b c (x t) (y t)) t :=
  hasDerivAt_extend (X := y) (F := fun s => yDot b c (x s) (y s)) (fun s hs => (h s hs).2) ht

private theorem IsForwardSolution.continuousOn_rate_y (h : IsForwardSolution a b c p q x y) :
    ContinuousOn (fun s => b * (1 - y s - c * x s)) (Ici 0) :=
  continuousOn_const.mul ((continuousOn_const.sub h.continuousOn_y).sub
    (continuousOn_const.mul h.continuousOn_x))

-- Positivity of `y`.
private theorem y_pos_of_pos (h : IsForwardSolution a b c p q x y) (hy0 : 0 < y 0) :
    ∀ t, 0 ≤ t → 0 < y t := fun t ht =>
  pos_of_hasDerivWithinAt_eq_mul (g := fun s => b * (1 - y s - c * x s)) h.continuousOn_rate_y
    (fun s hs => (h s hs).2.congr_deriv (by unfold yDot; ring)) hy0 ht

-- The axis `y = 0` is invariant.
private theorem y_eq_zero_of_eq_zero (h : IsForwardSolution a b c p q x y) (hy0 : y 0 = 0) :
    ∀ t, 0 ≤ t → y t = 0 := by
  have hext := fun t (ht : 0 ≤ t) => h.hasDerivAt_extend_y ht
  set Y := fun s => if 0 ≤ s then y s else y 0 + s • yDot b c (x 0) (y 0) with hY
  have hYeq : ∀ t, 0 ≤ t → Y t = y t := fun t ht => if_pos ht
  have hz := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul (I := Ici 0) isPreconnected_Ici
    (g := fun s => b * (1 - y s - c * x s)) (d := Y) h.continuousOn_rate_y
    (fun s hs => (hext s hs).congr_deriv (by rw [hYeq s hs]; unfold yDot; ring))
    (t₀ := 0) self_mem_Ici (by rw [hYeq 0 le_rfl, hy0])
  intro t ht
  rw [← hYeq t ht]
  exact hz t ht

-- Positivity of `x` while `y ≥ 0`.
private theorem x_pos_of_pos (hq : 0 ≤ q) (h : IsForwardSolution a b c p q x y) (hx0 : 0 < x 0)
    (hy : ∀ t, 0 ≤ t → 0 ≤ y t) : ∀ t, 0 ≤ t → 0 < x t := fun t ht =>
  pos_of_hasDerivWithinAt_eq_mul (g := fun s => (1 - x s) * (x s - p) / (1 + q * y s) - a * y s)
    (by
      apply ContinuousOn.sub
      · apply ContinuousOn.div
        · exact (continuousOn_const.sub h.continuousOn_x).mul
            (h.continuousOn_x.sub continuousOn_const)
        · exact continuousOn_const.add (continuousOn_const.mul h.continuousOn_y)
        · intro s hs
          have := hy s hs
          positivity
      · exact continuousOn_const.mul h.continuousOn_y)
    (fun s hs => (h s hs).1.congr_deriv (by unfold xDot; ring)) hx0 ht

-- `x(t) ≤ max (x 0) 1` while `y ≥ 0`.
private theorem x_le_max (ha : 0 ≤ a) (hp1 : p < 1) (hq : 0 ≤ q)
    (h : IsForwardSolution a b c p q x y) (hy : ∀ t, 0 ≤ t → 0 ≤ y t) :
    ∀ t, 0 ≤ t → x t ≤ max (x 0) 1 := by
  have key := le_of_deriv_le_mul_sub_Ici
    (f := fun s => if 0 ≤ s then x s else x 0 + s • xDot a p q (x 0) (y 0))
    (f' := fun s => xDot a p q (x s) (y s)) (c := max (x 0) 1) (L := 0)
    (fun t ht => h.hasDerivAt_extend_x ht) (by simp)
    (fun t ht hlt _ => by
      simp only [ht, if_true] at hlt
      have hx1 : 1 < x t := lt_of_le_of_lt (le_max_right _ _) hlt
      have hd : 0 < 1 + q * y t := by have := hy t ht; positivity
      have h1 : (1 - x t) * (x t - p) / (1 + q * y t) < 0 :=
        div_neg_of_neg_of_pos (by nlinarith) hd
      have h2 : 0 ≤ a * y t := mul_nonneg ha (hy t ht)
      unfold xDot
      nlinarith)
  intro t ht
  simpa [ht] using key t ht

-- `y(t) ≤ max (y 0) 1` while `x, y ≥ 0`.
private theorem y_le_max (hb : 0 ≤ b) (hc : 0 ≤ c) (h : IsForwardSolution a b c p q x y)
    (hx : ∀ t, 0 ≤ t → 0 ≤ x t) (hy : ∀ t, 0 ≤ t → 0 ≤ y t) :
    ∀ t, 0 ≤ t → y t ≤ max (y 0) 1 := by
  have key := le_of_deriv_le_mul_sub_Ici
    (f := fun s => if 0 ≤ s then y s else y 0 + s • yDot b c (x 0) (y 0))
    (f' := fun s => yDot b c (x s) (y s)) (c := max (y 0) 1) (L := 0)
    (fun t ht => h.hasDerivAt_extend_y ht) (by simp)
    (fun t ht hlt _ => by
      simp only [ht, if_true] at hlt
      have hy1 : 1 < y t := lt_of_le_of_lt (le_max_right _ _) hlt
      have hcx : 0 ≤ c * x t := mul_nonneg hc (hx t ht)
      have : 0 ≤ b * y t := mul_nonneg hb (hy t ht)
      unfold yDot
      nlinarith)
  intro t ht
  simpa [ht] using key t ht

-- Comparison with the logistic solution, while `x, y ≥ 0`.
private theorem y_le_logistic (hb : 0 ≤ b) (hc : 0 ≤ c) (h : IsForwardSolution a b c p q x y)
    (hy0 : 0 < y 0) (hx : ∀ t, 0 ≤ t → 0 ≤ x t) (hy : ∀ t, 0 ≤ t → 0 ≤ y t) :
    ∀ t, 0 ≤ t → y t ≤ logistic b 1 (y 0) t :=
  le_logistic_of_hasDerivWithinAt hb one_pos hy0 (fun t ht => (h t ht).2)
    (fun t ht => by
      have := mul_nonneg (mul_nonneg hb (hy t ht)) (mul_nonneg hc (hx t ht))
      unfold yDot
      rw [div_one]
      nlinarith) rfl

-- `lim sup y ≤ 1`, in the form `y ≤ 1 + ε` eventually.
private theorem eventually_y_le (hb : 0 < b) (hy0 : 0 < y 0)
    (hle : ∀ t, 0 ≤ t → y t ≤ logistic b 1 (y 0) t) :
    ∀ ε > 0, ∀ᶠ t in atTop, y t ≤ 1 + ε := by
  intro ε hε
  have hT := tendsto_logistic_atTop (K := 1) hb hy0
  have h1 : ∀ᶠ t in atTop, logistic b 1 (y 0) t < 1 + ε :=
    hT.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [h1, eventually_ge_atTop 0] with t ht ht0
  linarith [hle t ht0]

-- Below the Allee threshold `x` tends to `0`.
private theorem tendsto_x_zero (ha : 0 < a) (hp1 : p < 1) (hq : 0 ≤ q)
    (h : IsForwardSolution a b c p q x y) (hx0 : 0 < x 0) (hxp : x 0 ≤ p)
    (hy : ∀ t, 0 ≤ t → 0 ≤ y t) {Y : ℝ} (hY : ∀ t, 0 ≤ t → y t ≤ Y)
    (hstart : x 0 < p ∨ 0 < y 0) : Tendsto x atTop (𝓝 0) := by
  have hxpos := x_pos_of_pos hq h hx0 hy
  -- `x ≤ p` throughout
  have hle_p : ∀ t, 0 ≤ t → x t ≤ p := by
    have key := le_of_deriv_le_mul_sub_Ici
      (f := fun s => if 0 ≤ s then x s else x 0 + s • xDot a p q (x 0) (y 0))
      (f' := fun s => xDot a p q (x s) (y s)) (c := p) (L := 1)
      (fun t ht => h.hasDerivAt_extend_x ht) (by simpa using hxp)
      (fun t ht hlt _ => by
        simp only [ht, if_true] at hlt ⊢
        have hd : 1 ≤ 1 + q * y t := by have := hy t ht; nlinarith
        have h2 : 0 ≤ a * y t := mul_nonneg ha.le (hy t ht)
        have h3 : x t * ((1 - x t) * (x t - p) / (1 + q * y t)) ≤ x t - p := by
          rcases le_or_gt (x t) 1 with hx1 | hx1
          · have hnum : 0 ≤ x t * ((1 - x t) * (x t - p)) := by
              have := hxpos t ht
              have : 0 ≤ 1 - x t := by linarith
              have : 0 ≤ x t - p := by linarith
              positivity
            have : x t * ((1 - x t) * (x t - p) / (1 + q * y t)) ≤
                x t * ((1 - x t) * (x t - p)) := by
              rw [← mul_div_assoc]
              exact div_le_self hnum hd
            nlinarith [sq_nonneg (x t - 1 / 2)]
          · have : (1 - x t) * (x t - p) / (1 + q * y t) < 0 :=
              div_neg_of_neg_of_pos (by nlinarith) (by linarith)
            nlinarith [hxpos t ht]
        unfold xDot
        nlinarith [hxpos t ht])
    intro t ht
    simpa [ht] using key t ht
  -- the rate is nonpositive below `p`, so `x` is antitone
  have hrate : ∀ t, 0 ≤ t → xDot a p q (x t) (y t) ≤ 0 := by
    intro t ht
    have hd : 0 < 1 + q * y t := by have := hy t ht; positivity
    have h1 : (1 - x t) * (x t - p) / (1 + q * y t) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [hle_p t ht, hxpos t ht]) hd.le
    have h2 : 0 ≤ a * y t := mul_nonneg ha.le (hy t ht)
    unfold xDot
    nlinarith [hxpos t ht]
  have hanti : AntitoneOn x (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) h.continuousOn_x
      (f' := fun s => xDot a p q (x s) (y s))
    · intro t ht
      rw [interior_Ici] at ht ⊢
      exact (h.hasDerivAt_x ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact hrate t (le_of_lt ht)
  -- some time with `x < p`
  obtain ⟨t₁, ht₁, hxt₁⟩ : ∃ t₁, 0 ≤ t₁ ∧ x t₁ < p := by
    rcases hstart with hlt | hy0
    · exact ⟨0, le_rfl, hlt⟩
    · by_contra hcon
      push Not at hcon
      have hconst : ∀ t, 0 ≤ t → x t = p := fun t ht => le_antisymm (hle_p t ht) (hcon t ht)
      have h0 : HasDerivWithinAt x 0 (Ici 0) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Ici 0) p).congr (fun t ht => hconst t ht)
          (hconst 0 le_rfl)
      have heq := (uniqueDiffWithinAt_Ici 0).eq_deriv _ (h 0 le_rfl).1 h0
      rw [hconst 0 le_rfl] at heq
      unfold xDot at heq
      simp only [sub_self, mul_zero, zero_div, zero_sub, mul_neg] at heq
      have : 0 < p * (a * y 0) := by
        have := hxpos 0 le_rfl
        rw [hconst 0 le_rfl] at this
        positivity
      linarith
  -- exponential decay of `x` after `t₁`
  set m := x t₁ with hm_def
  have hm : 0 < m := hxpos t₁ ht₁
  have hxm : ∀ t, t₁ ≤ t → x t ≤ m := fun t ht =>
    hanti (mem_Ici.2 ht₁) (mem_Ici.2 (ht₁.trans ht)) ht
  have hY0 : 0 ≤ Y := (hy 0 le_rfl).trans (hY 0 le_rfl)
  have hδ : 0 < (1 - m) * (p - m) / (1 + q * Y) := by
    have : 0 < 1 - m := by linarith
    have : 0 < p - m := by linarith
    positivity
  have hlog : ∀ L, ∀ᶠ t in atTop, Real.log (x t) ≤ L := by
    intro L
    refine eventually_le_of_deriv_le (f := fun t => Real.log (x t))
      (f' := fun t => xDot a p q (x t) (y t) / x t) (t₀ := t₁) (L := L) hδ ?_ ?_
    · intro t ht
      exact (h.hasDerivAt_x (by linarith)).log (hxpos t (by linarith)).ne'
    · intro t ht _
      have ht0 : 0 ≤ t := by linarith
      have hxt := hxpos t ht0
      have hxt' := hxm t ht.le
      have hyt := hy t ht0
      have hd : 0 < 1 + q * y t := by positivity
      have hdY : 1 + q * y t ≤ 1 + q * Y := by nlinarith [hY t ht0]
      have hnum : (1 - m) * (p - m) ≤ (1 - x t) * (p - x t) := by nlinarith
      have hq1 : (1 - m) * (p - m) / (1 + q * Y) ≤ (1 - x t) * (p - x t) / (1 + q * y t) := by
        rw [div_le_div_iff₀ (by positivity) hd]
        have : 0 ≤ (1 - m) * (p - m) := by
          have : 0 < 1 - m := by linarith
          have : 0 < p - m := by linarith
          positivity
        nlinarith
      have hrw : xDot a p q (x t) (y t) / x t =
          -((1 - x t) * (p - x t) / (1 + q * y t)) - a * y t := by
        unfold xDot
        field_simp
        ring
      rw [hrw]
      nlinarith [mul_nonneg ha.le hyt]
  have hbot : Tendsto (fun t => Real.log (x t)) atTop atBot := tendsto_atBot.2 hlog
  refine (Real.tendsto_exp_atBot.comp hbot).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp [Real.exp_log (hxpos t ht)]

-- With `x → 0` and `lim sup y ≤ 1`, a positive `y` tends to `1`.
private theorem tendsto_y_one (hb : 0 < b) (h : IsForwardSolution a b c p q x y)
    (hypos : ∀ t, 0 ≤ t → 0 < y t) (hx0 : Tendsto x atTop (𝓝 0))
    (hupper : ∀ ε > 0, ∀ᶠ t in atTop, y t ≤ 1 + ε) : Tendsto y atTop (𝓝 1) := by
  have hlower : ∀ ε, 0 < ε → ε < 1 → ∀ᶠ t in atTop, 1 - ε ≤ y t := by
    intro ε hε hε1
    have hcx : ∀ᶠ t in atTop, |c * x t| < ε / 2 := by
      have := (hx0.const_mul c).abs
      rw [mul_zero, abs_zero] at this
      exact this.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hcx
    have hev := eventually_ge_of_deriv_ge (f := fun t => Real.log (y t))
      (f' := fun t => b * (1 - y t - c * x t)) (t₀ := max t₀ 0) (L := Real.log (1 - ε))
      (c := b * (ε / 2)) (by positivity)
      (fun t ht => by
        have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
        exact ((h.hasDerivAt_y ht0).log (hypos t ht0.le).ne').congr_deriv
          (by unfold yDot; field_simp [(hypos t ht0.le).ne']))
      (fun t ht hle => by
        have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
        have hyle : y t ≤ 1 - ε :=
          (Real.log_le_log_iff (hypos t ht0.le) (by linarith)).1 hle
        have h1 := ht₀ t (le_of_lt (lt_of_le_of_lt (le_max_left _ _) ht))
        have h2 := le_abs_self (c * x t)
        have := mul_pos hb (show 0 < 1 - y t - c * x t - ε / 2 by linarith)
        nlinarith)
    filter_upwards [hev, eventually_ge_atTop 0] with t ht ht0
    exact (Real.log_le_log_iff (by linarith) (hypos t ht0)).1 ht
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((1 - a') / 2) (1 / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    filter_upwards [hlower ε hε0 hε1] with t ht
    have : ε ≤ (1 - a') / 2 := min_le_left _ _
    linarith
  · intro a' ha'
    filter_upwards [hupper ((a' - 1) / 2) (by linarith)] with t ht
    linarith

end Dynamics

end Domains.Biology.Ecology.AlleeFearCompetition
