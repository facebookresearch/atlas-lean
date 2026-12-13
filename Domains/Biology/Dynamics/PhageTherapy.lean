/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.ODE.IntegralEquationComparison

/-!
# Positive invariance for phage therapy with resistance and innate immunity

The phage therapy model of Li, Leung, Wardi et al. (2020) follows antibiotic-sensitive and
resistant bacteria, the two phage populations that target them and the innate immune response,
with phage injection rates as controls. This file proves that every measurable control with
values in the dosing simplex `U` keeps every integral solution that starts in the region
`omegaSet` inside it on its whole time interval.

## Main definitions

* `Params.field`: the scaled vector field of the model.
* `Params.omegaSet`: the region of nonnegative states with total bacterial density at most
  `kCD`, phage densities at most `phageBound` and normalized immune response at most `1`.
* `Params.IsSolution`: integral solutions, which allow measurable controls.

## Main results

* `omegaSet_posInvariant`: positive invariance of `omegaSet`.

## Implementation notes

Changing the control on a null set so that it lies in `U` everywhere leaves every integral
solution unchanged. Near a time at which a solution lies in `omegaSet`, the nine affine
constraint values cutting out `omegaSet` solve integral equations whose integrands are bounded
below, wherever a constraint fails, by a multiple of the total violation. On a short window,
`MathlibExt.Analysis.ODE.nonneg_of_integral_eq` then keeps the constraint values nonnegative,
and continuous induction (`IsClosed.Icc_subset_of_forall_mem_nhdsWithin`) covers `[0, T]`.

## References

* G. Li, C. Y. Leung, Y. Wardi et al., "Optimizing the timing and composition of therapeutic
  phage cocktails: a control-theoretic approach", Bulletin of Mathematical Biology 82 (2020),
  article 75, https://doi.org/10.1007/s11538-020-00751-w, §2.1, equations (1)–(13), and §3.1,
  Proposition 1.
-/

@[expose] public section

namespace WantedExt.Biology.PhageTherapyWanted

open MeasureTheory Set

/-- Dimensionless coordinates `(S/K_D, R/K_D, P_S/P_C, I/K_I, P_R/P_C)`. -/
abbrev State := Fin 5 → ℝ

/-- Normalized injection rates `(ρ_S/ρ_max, ρ_R/ρ_max)`. -/
abbrev Control := Fin 2 → ℝ

/-- The fourteen real parameters `r`, `r_R`, `μ`, `φ`, `β`, `ω`, `ε`, `α`, `K_C`, `K_D`, `P_C`,
`K_I`, `K_N` and `ρ_max` of the phage therapy model. -/
structure Params where
  r : ℝ
  rRes : ℝ
  mu : ℝ
  phi : ℝ
  beta : ℝ
  omega : ℝ
  epsilon : ℝ
  alpha : ℝ
  KC : ℝ
  KD : ℝ
  PC : ℝ
  KI : ℝ
  KN : ℝ
  rhoMax : ℝ

/-- The parameter conditions `r, r_R, φ, β, ε, α ≥ 0`, `0 ≤ μ ≤ 1`, and
`ω, K_C, K_D, P_C, K_I, K_N, ρ_max > 0`. -/
def Params.IsValid (p : Params) : Prop :=
  0 ≤ p.r ∧ 0 ≤ p.rRes ∧ p.mu ∈ Icc 0 1 ∧ 0 ≤ p.phi ∧ 0 ≤ p.beta ∧
    0 < p.omega ∧ 0 ≤ p.epsilon ∧ 0 ≤ p.alpha ∧ 0 < p.KC ∧ 0 < p.KD ∧
    0 < p.PC ∧ 0 < p.KI ∧ 0 < p.KN ∧ 0 < p.rhoMax

/-- Bacterial carrying capacity in units of `K_D`. -/
noncomputable def Params.kCD (p : Params) : ℝ := p.KC / p.KD

/-- Scaled adsorption coefficient `ψ = φ K_D`. -/
noncomputable def Params.psi (p : Params) : ℝ := p.phi * p.KD

/-- Maximal injection rate in units of `P_C`. -/
noncomputable def Params.q (p : Params) : ℝ := p.rhoMax / p.PC

/-- Scaled infection rate `ℐ(z) = ψ z / (1 + z)`. -/
noncomputable def Params.infectionRate (p : Params) (z : ℝ) : ℝ :=
  p.psi * z / (1 + z)

/-- The five scaled equations, in the coordinate order of `State`, with unscaled time. With
`b = x₀ + x₁`, `g = 1 - b / k_CD` and `m = ε K_I x₃ / (1 + b)`:
`x₀' = r x₀ g (1 - μ) - x₀ φ P_C x₂ / (1 + x₂) - m x₀`,
`x₁' = r_R x₁ g + μ r x₀ g - x₁ φ P_C x₄ / (1 + x₄) - m x₁`,
`x₂' = β x₀ ℐ(x₂) - ψ x₀ x₂ - ω x₂ + q u₀`,
`x₃' = α x₃ (1 - x₃) b / (b + K_N / K_D)`, and
`x₄' = β x₁ ℐ(x₄) - ψ x₁ x₄ - ω x₄ + q u₁`. -/
noncomputable def Params.field (p : Params) (u : Control) (x : State) : State :=
  let b := x 0 + x 1
  let g := 1 - b / p.kCD
  let immune := p.epsilon * p.KI * x 3 / (1 + b)
  ![p.r * x 0 * g * (1 - p.mu) - x 0 * (p.phi * p.PC * x 2 / (1 + x 2))
      - immune * x 0,
    p.rRes * x 1 * g + p.mu * p.r * x 0 * g
      - x 1 * (p.phi * p.PC * x 4 / (1 + x 4)) - immune * x 1,
    p.beta * x 0 * p.infectionRate (x 2) - p.psi * x 0 * x 2 - p.omega * x 2 + p.q * u 0,
    p.alpha * x 3 * (1 - x 3) * b / (b + p.KN / p.KD),
    p.beta * x 1 * p.infectionRate (x 4) - p.psi * x 1 * x 4 - p.omega * x 4 + p.q * u 1]

/-- The nonnegative control simplex: the combined injection rate is at most `ρ_max`. -/
def U : Set Control := {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1}

/-- The number `B = (q + β ψ k_CD) / ω`. -/
noncomputable def Params.phageBound (p : Params) : ℝ :=
  (p.q + p.beta * p.psi * p.kCD) / p.omega

/-- The set `Ω` of states `x` with every `xᵢ ≥ 0`, `x₀ + x₁ ≤ k_CD`, `x₂ ≤ B`, `x₃ ≤ 1` and
`x₄ ≤ B`, where `B = phageBound`. -/
def Params.omegaSet (p : Params) : Set State :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 ≤ p.kCD ∧ x 2 ≤ p.phageBound ∧
    x 3 ≤ 1 ∧ x 4 ≤ p.phageBound}

/-- Integral solution on `[0, T]`: `s ↦ F(u(s), x(s))` is integrable on `[0, T]`, and
`x(t) = x(0) + ∫₀ᵗ F(u(s), x(s)) ds` for all `t ∈ [0, T]`, where `F = field`. -/
def Params.IsSolution (p : Params) (u : ℝ → Control) (x : ℝ → State) (T : ℝ) : Prop :=
  IntervalIntegrable (fun s => p.field (u s) (x s)) volume 0 T ∧
    ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in 0..t, p.field (u s) (x s)

/-! ### Proof of positive invariance -/

open Filter Topology
open scoped Interval

private theorem field_zero (p : Params) (u : Control) (x : State) :
    p.field u x 0 = p.r * x 0 * (1 - (x 0 + x 1) / p.kCD) * (1 - p.mu) -
      x 0 * (p.phi * p.PC * x 2 / (1 + x 2)) -
      p.epsilon * p.KI * x 3 / (1 + (x 0 + x 1)) * x 0 := rfl

private theorem field_one (p : Params) (u : Control) (x : State) :
    p.field u x 1 = p.rRes * x 1 * (1 - (x 0 + x 1) / p.kCD) +
      p.mu * p.r * x 0 * (1 - (x 0 + x 1) / p.kCD) -
      x 1 * (p.phi * p.PC * x 4 / (1 + x 4)) -
      p.epsilon * p.KI * x 3 / (1 + (x 0 + x 1)) * x 1 := rfl

private theorem field_two (p : Params) (u : Control) (x : State) :
    p.field u x 2 = p.beta * x 0 * p.infectionRate (x 2) - p.psi * x 0 * x 2 -
      p.omega * x 2 + p.q * u 0 := rfl

private theorem field_three (p : Params) (u : Control) (x : State) :
    p.field u x 3 = p.alpha * x 3 * (1 - x 3) * (x 0 + x 1) / (x 0 + x 1 + p.KN / p.KD) := rfl

private theorem field_four (p : Params) (u : Control) (x : State) :
    p.field u x 4 = p.beta * x 1 * p.infectionRate (x 4) - p.psi * x 1 * x 4 -
      p.omega * x 4 + p.q * u 1 := rfl

private theorem neg_le_mul {a b A B : ℝ} (hA : |a| ≤ A) (hB : |b| ≤ B) :
    -(B * max (-a) 0 + A * max (-b) 0) ≤ a * b := by
  have hA0 : 0 ≤ A := (abs_nonneg a).trans hA
  have hB0 : 0 ≤ B := (abs_nonneg b).trans hB
  have h1 : 0 ≤ B * max (-a) 0 := mul_nonneg hB0 (le_max_right _ _)
  have h2 : 0 ≤ A * max (-b) 0 := mul_nonneg hA0 (le_max_right _ _)
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · nlinarith [mul_nonneg ha hb]
  · rw [max_eq_left (neg_nonneg.2 hb)]
    have : a ≤ A := (le_abs_self a).trans hA
    nlinarith
  · rw [max_eq_left (neg_nonneg.2 ha)]
    have : b ≤ B := (le_abs_self b).trans hB
    nlinarith
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos ha hb]

private theorem abs_div_le {a d A d₀ : ℝ} (ha : |a| ≤ A) (hd₀ : 0 < d₀) (hd : d₀ ≤ d) :
    |a / d| ≤ A / d₀ := by
  have hd0 : 0 < d := hd₀.trans_le hd
  rw [abs_div, abs_of_pos hd0]
  calc |a| / d ≤ A / d := div_le_div_of_nonneg_right ha hd0.le
    _ ≤ A / d₀ := div_le_div_of_nonneg_left ((abs_nonneg a).trans ha) hd₀ hd

/-- `x / (1 + x)` has negative part at most twice that of `x` once `1 + x ≥ 3/4`. -/
private theorem negPart_div_le {y : ℝ} (hy : 3 / 4 ≤ 1 + y) :
    max (-(y / (1 + y))) 0 ≤ 2 * max (-y) 0 := by
  have hd : 0 < 1 + y := by linarith
  rcases le_total 0 y with h | h
  · have : 0 ≤ y / (1 + y) := div_nonneg h hd.le
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    norm_num
  · have h' : y / (1 + y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hd.le
    rw [max_eq_left (by linarith), max_eq_left (by linarith), ← neg_div, div_le_iff₀ hd]
    nlinarith

/-- Common window bounds. -/
private structure Win (p : Params) (M η : ℝ) (x : State) : Prop where
  hM : 1 ≤ M
  hη0 : 0 ≤ η
  hη : η ≤ 1 / 4
  hηN : η ≤ p.KN / p.KD / 4
  lo : ∀ i, -η ≤ x i
  hi : ∀ i, x i ≤ M

private theorem Win.abs_coord {p : Params} {M η : ℝ} {x : State} (w : Win p M η x) (i : Fin 5) :
    |x i| ≤ M :=
  _root_.abs_le.2 ⟨by linarith [w.lo i, w.hη, w.hM], w.hi i⟩

private theorem Win.den2 {p : Params} {M η : ℝ} {x : State} (w : Win p M η x) :
    3 / 4 ≤ 1 + x 2 := by
  linarith [w.lo 2, w.hη]

private theorem Win.den4 {p : Params} {M η : ℝ} {x : State} (w : Win p M η x) :
    3 / 4 ≤ 1 + x 4 := by
  linarith [w.lo 4, w.hη]

private theorem Win.denB {p : Params} {M η : ℝ} {x : State} (w : Win p M η x) :
    1 / 2 ≤ 1 + (x 0 + x 1) := by
  linarith [w.lo 0, w.lo 1, w.hη]

private theorem Win.denN {p : Params} {M η : ℝ} {x : State} (w : Win p M η x) :
    p.KN / p.KD / 2 ≤ x 0 + x 1 + p.KN / p.KD := by
  linarith [w.lo 0, w.lo 1, w.hηN]

private theorem Win.abs_s2 {p : Params} {M η : ℝ} {x : State} (w : Win p M η x) :
    |x 2 / (1 + x 2)| ≤ 2 * M := by
  have := abs_div_le (w.abs_coord 2) (by norm_num : (0 : ℝ) < 3 / 4) w.den2
  linarith [show M / (3 / 4) ≤ 2 * M by have := w.hM; rw [div_le_iff₀ (by norm_num)]; nlinarith]

private theorem Win.abs_s4 {p : Params} {M η : ℝ} {x : State} (w : Win p M η x) :
    |x 4 / (1 + x 4)| ≤ 2 * M := by
  have := abs_div_le (w.abs_coord 4) (by norm_num : (0 : ℝ) < 3 / 4) w.den4
  linarith [show M / (3 / 4) ≤ 2 * M by have := w.hM; rw [div_le_iff₀ (by norm_num)]; nlinarith]

private theorem Win.abs_imm {p : Params} {M η : ℝ} {x : State} (w : Win p M η x) :
    |x 3 / (1 + (x 0 + x 1))| ≤ 2 * M := by
  have := abs_div_le (w.abs_coord 3) (by norm_num : (0 : ℝ) < 1 / 2) w.denB
  linarith [show M / (1 / 2) = 2 * M by ring]

private theorem Win.abs_g {p : Params} (hp : p.IsValid) {M η : ℝ} {x : State} (w : Win p M η x) :
    |1 - (x 0 + x 1) / p.kCD| ≤ 1 + 2 * M / p.kCD := by
  have hk : 0 < p.kCD := div_pos hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1
  have hb : |x 0 + x 1| ≤ 2 * M :=
    (abs_add_le _ _).trans (by linarith [w.abs_coord 0, w.abs_coord 1])
  have : |(x 0 + x 1) / p.kCD| ≤ 2 * M / p.kCD := by
    rw [abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right hb hk.le
  calc |1 - (x 0 + x 1) / p.kCD| ≤ |(1 : ℝ)| + |(x 0 + x 1) / p.kCD| := abs_sub _ _
    _ ≤ 1 + 2 * M / p.kCD := by rw [abs_one]; linarith

/-- Upper bound for the per-capita rate of sensitive bacteria. -/
private theorem inw0 {p : Params} (hp : p.IsValid) {M η : ℝ} {x : State}
    (w : Win p M η x) (u : Control)
    (hx : x 0 < 0) :
    -((p.r * (1 + 2 * M / p.kCD) + p.phi * p.PC * (2 * M) + p.epsilon * p.KI * (2 * M)) *
      max (-x 0) 0) ≤ p.field u x 0 := by
  obtain ⟨hr, hrR, ⟨hmu0, hmu1⟩, hphi, hbeta, homega, heps, halpha, hKC, hKD, hPC, hKI, hKN,
    hrho⟩ := hp
  rw [field_zero, max_eq_left (by linarith)]
  set g := 1 - (x 0 + x 1) / p.kCD
  set s := x 2 / (1 + x 2)
  set t := x 3 / (1 + (x 0 + x 1))
  have hg := w.abs_g ⟨hr, hrR, ⟨hmu0, hmu1⟩, hphi, hbeta, homega, heps, halpha, hKC, hKD, hPC,
    hKI, hKN, hrho⟩
  have hs := w.abs_s2
  have ht := w.abs_imm
  have e1 : p.phi * p.PC * x 2 / (1 + x 2) = p.phi * p.PC * s := by simp only [s, mul_div_assoc]
  have e2 : p.epsilon * p.KI * x 3 / (1 + (x 0 + x 1)) = p.epsilon * p.KI * t := by
    simp only [t, mul_div_assoc]
  rw [e1, e2]
  have hφP : 0 ≤ p.phi * p.PC := mul_nonneg hphi hPC.le
  have heK : 0 ≤ p.epsilon * p.KI := mul_nonneg heps hKI.le
  have h0 : p.r * g * (1 - p.mu) - p.phi * p.PC * s - p.epsilon * p.KI * t ≤
      p.r * (1 + 2 * M / p.kCD) + p.phi * p.PC * (2 * M) + p.epsilon * p.KI * (2 * M) := by
    have a1 : g * (1 - p.mu) ≤ 1 + 2 * M / p.kCD := by
      have : g * (1 - p.mu) ≤ |g| := by
        calc g * (1 - p.mu) ≤ |g| * (1 - p.mu) :=
              mul_le_mul_of_nonneg_right (le_abs_self g) (by linarith)
          _ ≤ |g| := mul_le_of_le_one_right (abs_nonneg g) (by linarith)
      linarith
    have a2 : -s ≤ 2 * M := by linarith [neg_abs_le s, neg_le_abs s]
    have a3 : -t ≤ 2 * M := by linarith [neg_le_abs t]
    have b1 : p.r * (g * (1 - p.mu)) ≤ p.r * (1 + 2 * M / p.kCD) :=
      mul_le_mul_of_nonneg_left a1 hr
    have b2 : p.phi * p.PC * -s ≤ p.phi * p.PC * (2 * M) := mul_le_mul_of_nonneg_left a2 hφP
    have b3 : p.epsilon * p.KI * -t ≤ p.epsilon * p.KI * (2 * M) :=
      mul_le_mul_of_nonneg_left a3 heK
    rw [mul_neg] at b2 b3
    have e : p.r * g * (1 - p.mu) = p.r * (g * (1 - p.mu)) := by ring
    linarith
  have : p.r * x 0 * g * (1 - p.mu) - x 0 * (p.phi * p.PC * s) - p.epsilon * p.KI * t * x 0 =
      x 0 * (p.r * g * (1 - p.mu) - p.phi * p.PC * s - p.epsilon * p.KI * t) := by ring
  rw [this]
  have h1 := mul_le_mul_of_nonpos_left h0 hx.le
  have e2 : -((p.r * (1 + 2 * M / p.kCD) + p.phi * p.PC * (2 * M) +
      p.epsilon * p.KI * (2 * M)) * -x 0) = x 0 * (p.r * (1 + 2 * M / p.kCD) +
      p.phi * p.PC * (2 * M) + p.epsilon * p.KI * (2 * M)) := by ring
  rw [e2]
  exact h1

/-- `x₀ g` against the negative parts, for the sensitive-to-resistant source term. -/
private theorem negPart_g_le {p : Params} (hp : p.IsValid) (x : State) :
    max (-(1 - (x 0 + x 1) / p.kCD)) 0 ≤ max (-(p.kCD - (x 0 + x 1))) 0 / p.kCD := by
  have hk : 0 < p.kCD := div_pos hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1
  have e : -(1 - (x 0 + x 1) / p.kCD) = -(p.kCD - (x 0 + x 1)) / p.kCD := by
    field_simp
  rw [e]
  rcases le_total 0 (-(p.kCD - (x 0 + x 1))) with h | h
  · rw [max_eq_left (div_nonneg h hk.le), max_eq_left h]
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hk.le), max_eq_right h, zero_div]

private theorem inw1 {p : Params} (hp : p.IsValid) {M η : ℝ} {x : State}
    (w : Win p M η x) (u : Control)
    (hx : x 1 < 0) :
    -((p.rRes * (1 + 2 * M / p.kCD) + p.phi * p.PC * (2 * M) + p.epsilon * p.KI * (2 * M) +
        p.mu * p.r * (1 + 2 * M / p.kCD) + p.mu * p.r * M / p.kCD) *
      (max (-x 0) 0 + max (-x 1) 0 + max (-(p.kCD - (x 0 + x 1))) 0)) ≤ p.field u x 1 := by
  have hp' := hp
  obtain ⟨hr, hrR, ⟨hmu0, hmu1⟩, hphi, hbeta, homega, heps, halpha, hKC, hKD, hPC, hKI, hKN,
    hrho⟩ := hp
  have hk : 0 < p.kCD := div_pos hKC hKD
  rw [field_one]
  set g := 1 - (x 0 + x 1) / p.kCD
  set s := x 4 / (1 + x 4)
  set t := x 3 / (1 + (x 0 + x 1))
  set n0 := max (-x 0) 0
  set n1 := max (-x 1) 0
  set n5 := max (-(p.kCD - (x 0 + x 1))) 0
  have hn0 : 0 ≤ n0 := le_max_right _ _
  have hn1 : n1 = -x 1 := max_eq_left (by linarith)
  have hn5 : 0 ≤ n5 := le_max_right _ _
  have hg := w.abs_g hp'
  have hs := w.abs_s4
  have ht := w.abs_imm
  have e1 : p.phi * p.PC * x 4 / (1 + x 4) = p.phi * p.PC * s := by simp only [s, mul_div_assoc]
  have e2 : p.epsilon * p.KI * x 3 / (1 + (x 0 + x 1)) = p.epsilon * p.KI * t := by
    simp only [t, mul_div_assoc]
  rw [e1, e2]
  have hφP : 0 ≤ p.phi * p.PC := mul_nonneg hphi hPC.le
  have heK : 0 ≤ p.epsilon * p.KI := mul_nonneg heps hKI.le
  have hμr : 0 ≤ p.mu * p.r := mul_nonneg hmu0 hr
  -- the per-capita part
  have h1 : p.rRes * g - p.phi * p.PC * s - p.epsilon * p.KI * t ≤
      p.rRes * (1 + 2 * M / p.kCD) + p.phi * p.PC * (2 * M) + p.epsilon * p.KI * (2 * M) := by
    have a1 : g ≤ 1 + 2 * M / p.kCD := (le_abs_self g).trans hg
    have a2 : -s ≤ 2 * M := by linarith [neg_le_abs s]
    have a3 : -t ≤ 2 * M := by linarith [neg_le_abs t]
    have b1 : p.rRes * g ≤ p.rRes * (1 + 2 * M / p.kCD) := mul_le_mul_of_nonneg_left a1 hrR
    have b2 : p.phi * p.PC * -s ≤ p.phi * p.PC * (2 * M) := mul_le_mul_of_nonneg_left a2 hφP
    have b3 : p.epsilon * p.KI * -t ≤ p.epsilon * p.KI * (2 * M) :=
      mul_le_mul_of_nonneg_left a3 heK
    rw [mul_neg] at b2 b3
    linarith
  -- the source term
  have h2 : -((1 + 2 * M / p.kCD) * n0 + M * (n5 / p.kCD)) ≤ x 0 * g := by
    have := neg_le_mul (w.abs_coord 0) hg
    have hng := negPart_g_le hp' x
    have : M * max (-g) 0 ≤ M * (n5 / p.kCD) := mul_le_mul_of_nonneg_left hng (by linarith [w.hM])
    linarith
  have h3 : p.mu * p.r * (-((1 + 2 * M / p.kCD) * n0 + M * (n5 / p.kCD))) ≤
      p.mu * p.r * (x 0 * g) := mul_le_mul_of_nonneg_left h2 hμr
  have e3 : p.rRes * x 1 * g + p.mu * p.r * x 0 * g - x 1 * (p.phi * p.PC * s) -
      p.epsilon * p.KI * t * x 1 =
      x 1 * (p.rRes * g - p.phi * p.PC * s - p.epsilon * p.KI * t) + p.mu * p.r * (x 0 * g) := by
    ring
  rw [e3]
  have h4 : x 1 * (p.rRes * (1 + 2 * M / p.kCD) + p.phi * p.PC * (2 * M) +
      p.epsilon * p.KI * (2 * M)) ≤ x 1 * (p.rRes * g - p.phi * p.PC * s - p.epsilon * p.KI * t) :=
    mul_le_mul_of_nonpos_left h1 hx.le
  set K0 := p.rRes * (1 + 2 * M / p.kCD) + p.phi * p.PC * (2 * M) +
    p.epsilon * p.KI * (2 * M) with hK0def
  have hK0 : 0 ≤ K0 := by
    have : 0 ≤ 1 + 2 * M / p.kCD := by have := w.hM; positivity
    have : 0 ≤ M := by linarith [w.hM]
    positivity
  have hc1 : 0 ≤ p.mu * p.r * (1 + 2 * M / p.kCD) := by
    have : 0 ≤ 1 + 2 * M / p.kCD := by have := w.hM; positivity
    positivity
  have hc2 : 0 ≤ p.mu * p.r * M / p.kCD := by
    have : 0 ≤ M := by linarith [w.hM]
    positivity
  have hn1' : 0 ≤ -x 1 := by linarith
  have q1 : p.mu * p.r * (-((1 + 2 * M / p.kCD) * n0 + M * (n5 / p.kCD))) =
      -(p.mu * p.r * (1 + 2 * M / p.kCD) * n0 + p.mu * p.r * M / p.kCD * n5) := by ring
  rw [q1] at h3
  rw [hn1]
  have key : (K0 + p.mu * p.r * (1 + 2 * M / p.kCD) + p.mu * p.r * M / p.kCD) *
      (n0 + -x 1 + n5) =
      K0 * -x 1 + (p.mu * p.r * (1 + 2 * M / p.kCD) * n0 + p.mu * p.r * M / p.kCD * n5) +
      (K0 * (n0 + n5) + p.mu * p.r * (1 + 2 * M / p.kCD) * (-x 1 + n5) +
        p.mu * p.r * M / p.kCD * (n0 + -x 1)) := by ring
  have hD : 0 ≤ K0 * (n0 + n5) + p.mu * p.r * (1 + 2 * M / p.kCD) * (-x 1 + n5) +
      p.mu * p.r * M / p.kCD * (n0 + -x 1) :=
    add_nonneg (add_nonneg (mul_nonneg hK0 (add_nonneg hn0 hn5))
      (mul_nonneg hc1 (add_nonneg hn1' hn5))) (mul_nonneg hc2 (add_nonneg hn0 hn1'))
  have h5 : K0 * -x 1 = -(x 1 * K0) := by ring
  rw [key]
  linarith

private theorem psi_nonneg {p : Params} (hp : p.IsValid) : 0 ≤ p.psi :=
  mul_nonneg hp.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1.le

private theorem q_pos {p : Params} (hp : p.IsValid) : 0 < p.q :=
  div_pos hp.2.2.2.2.2.2.2.2.2.2.2.2.2 hp.2.2.2.2.2.2.2.2.2.2.1

private theorem kCD_pos {p : Params} (hp : p.IsValid) : 0 < p.kCD :=
  div_pos hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1

/-- Phage dynamics at a negative phage density: shared by both phage coordinates. -/
private theorem inw_phage {β ψ ω q M a y v : ℝ} (hβ : 0 ≤ β) (hψ : 0 ≤ ψ) (hω : 0 < ω) (hq : 0 ≤ q)
    (hv : 0 ≤ v) (ha : |a| ≤ M) (hM : 1 ≤ M) (hy3 : 3 / 4 ≤ 1 + y) (hy : y < 0) :
    -((2 * β * ψ * M + ψ * M) * (max (-a) 0 + max (-y) 0)) ≤
      β * a * (ψ * y / (1 + y)) - ψ * a * y - ω * y + q * v := by
  have hd : 0 < 1 + y := by linarith
  have hsy : |y / (1 + y)| ≤ 2 * M := by
    have := abs_div_le (show |y| ≤ M by
      rw [abs_of_neg hy]; linarith) (by norm_num : (0 : ℝ) < 3 / 4) hy3
    linarith [show M / (3 / 4) ≤ 2 * M by rw [div_le_iff₀ (by norm_num)]; nlinarith]
  have h1 := neg_le_mul ha hsy
  have h2 := negPart_div_le hy3
  set na := max (-a) 0
  set ny := max (-y) 0
  have hna : 0 ≤ na := le_max_right _ _
  have hny : ny = -y := max_eq_left (by linarith)
  have hβψ : 0 ≤ β * ψ := mul_nonneg hβ hψ
  have hM0 : 0 ≤ M := by linarith
  -- β a ψ s ≥ -βψ (2M na + 2M ny)
  have e1 : β * a * (ψ * y / (1 + y)) = β * ψ * (a * (y / (1 + y))) := by ring
  have h3 : a * (y / (1 + y)) ≥ -(2 * M * na + M * (2 * ny)) := by
    have : M * max (-(y / (1 + y))) 0 ≤ M * (2 * ny) := mul_le_mul_of_nonneg_left h2 hM0
    linarith
  have h4 : β * ψ * (a * (y / (1 + y))) ≥ β * ψ * (-(2 * M * na + M * (2 * ny))) :=
    mul_le_mul_of_nonneg_left h3 hβψ
  -- -ψ a y = ψ a ny ≥ -ψ M ny
  have h5 : -(ψ * M * ny) ≤ -(ψ * a * y) := by
    rw [hny]
    have : -M ≤ a := (abs_le.1 ha).1
    have : -M * -y ≤ a * -y := mul_le_mul_of_nonneg_right this (by linarith)
    nlinarith
  have h6 : 0 ≤ -(ω * y) := by nlinarith
  have h7 : 0 ≤ q * v := mul_nonneg hq hv
  rw [e1]
  nlinarith [mul_nonneg hβψ hna, mul_nonneg hβψ (show 0 ≤ ny by rw [hny]; linarith),
    mul_nonneg (mul_nonneg hψ hM0) hna, mul_nonneg (mul_nonneg hψ hM0) (show 0 ≤ ny by
      rw [hny]; linarith)]

private theorem inw2 {p : Params} (hp : p.IsValid) {M η : ℝ} {x : State}
    (w : Win p M η x) {u : Control}
    (hu : u ∈ U) (hx : x 2 < 0) :
    -((2 * p.beta * p.psi * M + p.psi * M) * (max (-x 0) 0 + max (-x 2) 0)) ≤ p.field u x 2 := by
  rw [field_two]
  exact inw_phage hp.2.2.2.2.1 (psi_nonneg hp) hp.2.2.2.2.2.1 (q_pos hp).le hu.1
    (w.abs_coord 0) w.hM w.den2 hx

private theorem inw4 {p : Params} (hp : p.IsValid) {M η : ℝ} {x : State}
    (w : Win p M η x) {u : Control}
    (hu : u ∈ U) (hx : x 4 < 0) :
    -((2 * p.beta * p.psi * M + p.psi * M) * (max (-x 1) 0 + max (-x 4) 0)) ≤ p.field u x 4 := by
  rw [field_four]
  exact inw_phage hp.2.2.2.2.1 (psi_nonneg hp) hp.2.2.2.2.2.1 (q_pos hp).le hu.2.1
    (w.abs_coord 1) w.hM w.den4 hx

/-- `|b / (b + K_N/K_D)| ≤ 4M / (K_N/K_D)` on the window. -/
private theorem Win.abs_hill {p : Params} (hp : p.IsValid) {M η : ℝ} {x : State} (w : Win p M η x) :
    |(x 0 + x 1) / (x 0 + x 1 + p.KN / p.KD)| ≤ 4 * M / (p.KN / p.KD) := by
  have hc : 0 < p.KN / p.KD := div_pos hp.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1
  have hb : |x 0 + x 1| ≤ 2 * M :=
    (abs_add_le _ _).trans (by linarith [w.abs_coord 0, w.abs_coord 1])
  have := abs_div_le hb (half_pos hc) w.denN
  calc |(x 0 + x 1) / (x 0 + x 1 + p.KN / p.KD)| ≤ 2 * M / (p.KN / p.KD / 2) := this
    _ = 4 * M / (p.KN / p.KD) := by field_simp; ring

private theorem inw3 {p : Params} (hp : p.IsValid) {M η : ℝ} {x : State}
    (w : Win p M η x) (u : Control)
    (hx : x 3 < 0) :
    -(p.alpha * (1 + M) * (4 * M / (p.KN / p.KD)) * max (-x 3) 0) ≤ p.field u x 3 := by
  rw [field_three, max_eq_left (by linarith)]
  have hα : 0 ≤ p.alpha := hp.2.2.2.2.2.2.2.1
  set h := (x 0 + x 1) / (x 0 + x 1 + p.KN / p.KD)
  have hh := w.abs_hill hp
  have h1 : |1 - x 3| ≤ 1 + M := by
    calc |1 - x 3| ≤ |(1 : ℝ)| + |x 3| := abs_sub _ _
      _ ≤ 1 + M := by rw [abs_one]; linarith [w.abs_coord 3]
  have e : p.alpha * x 3 * (1 - x 3) * (x 0 + x 1) / (x 0 + x 1 + p.KN / p.KD) =
      x 3 * (p.alpha * (1 - x 3) * h) := by simp only [h]; ring
  rw [e]
  have hb : p.alpha * (1 - x 3) * h ≤ p.alpha * (1 + M) * (4 * M / (p.KN / p.KD)) := by
    have : (1 - x 3) * h ≤ (1 + M) * (4 * M / (p.KN / p.KD)) := by
      calc (1 - x 3) * h ≤ |(1 - x 3) * h| := le_abs_self _
        _ = |1 - x 3| * |h| := abs_mul _ _
        _ ≤ (1 + M) * (4 * M / (p.KN / p.KD)) :=
          mul_le_mul h1 hh (abs_nonneg _) (by linarith [w.hM])
    have := mul_le_mul_of_nonneg_left this hα
    linarith [show p.alpha * (1 - x 3) * h = p.alpha * ((1 - x 3) * h) by ring,
      show p.alpha * (1 + M) * (4 * M / (p.KN / p.KD)) =
        p.alpha * ((1 + M) * (4 * M / (p.KN / p.KD))) by ring]
  nlinarith

/-- Phage dynamics above the phage bound: shared by both phage coordinates. -/
private theorem inw_phage_upper {β ψ ω q k M a y v n : ℝ} (hβ : 0 ≤ β) (hψ : 0 ≤ ψ) (hω : 0 < ω)
    (hq : 0 ≤ q) (hk : 0 ≤ k) (hy : (q + β * ψ * k) / ω < y) (hyM : y ≤ M) (hv : v ≤ 1) (hn : 0 ≤ n)
    (han : a ≤ k + n) :
    -((β * ψ + ψ * M) * (max (-a) 0 + n)) ≤
      -(β * a * (ψ * y / (1 + y)) - ψ * a * y - ω * y + q * v) := by
  have hB : q + β * ψ * k < ω * y := by
    rw [div_lt_iff₀ hω] at hy
    linarith
  have hβψ : 0 ≤ β * ψ := mul_nonneg hβ hψ
  have hy0 : 0 < y := by
    by_contra h
    have h' : y ≤ 0 := le_of_not_gt h
    nlinarith [mul_nonneg hβψ hk, mul_nonpos_of_nonneg_of_nonpos hω.le h']
  set s := y / (1 + y) with hsdef
  have hs0 : 0 ≤ s := div_nonneg hy0.le (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hrw : ψ * y / (1 + y) = ψ * s := by rw [hsdef, mul_div_assoc]
  rw [hrw]
  set na := max (-a) 0
  have hna : -a ≤ na := le_max_left _ _
  have hna' : 0 ≤ na := le_max_right _ _
  have hA : -(β * ψ * (k + n)) ≤ -(β * a * (ψ * s)) := by
    rcases le_total 0 a with h | h
    · have e1 : β * a * (ψ * s) ≤ β * ψ * a := by
        have : β * a * (ψ * s) = (β * ψ * a) * s := by ring
        rw [this]
        exact mul_le_of_le_one_right (mul_nonneg hβψ h) hs1
      have e2 : β * ψ * a ≤ β * ψ * (k + n) := mul_le_mul_of_nonneg_left han hβψ
      linarith
    · have e1 : β * a * (ψ * s) ≤ 0 := by
        have : β * a * (ψ * s) = a * (β * ψ * s) := by ring
        rw [this]
        exact mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg hβψ hs0)
      have hk' : 0 ≤ β * ψ * (k + n) := mul_nonneg hβψ (by linarith)
      linarith
  have hC : -(ψ * M * na) ≤ ψ * a * y := by
    have e1 : -(na * y) ≤ a * y := by nlinarith
    have e2 : na * y ≤ na * M := mul_le_mul_of_nonneg_left hyM hna'
    have e3 : ψ * (-(na * y)) ≤ ψ * (a * y) := mul_le_mul_of_nonneg_left e1 hψ
    have e4 : ψ * (na * y) ≤ ψ * (na * M) := mul_le_mul_of_nonneg_left e2 hψ
    nlinarith
  have hD : ω * y - q ≤ ω * y - q * v := by nlinarith
  have hM : 0 ≤ M := hy0.le.trans hyM
  nlinarith [mul_nonneg hβψ hna', mul_nonneg (mul_nonneg hψ hM) hn]

private theorem inw6 {p : Params} (hp : p.IsValid) {M η : ℝ} {x : State}
    (w : Win p M η x) {u : Control}
    (hu : u ∈ U) (hx : p.phageBound - x 2 < 0) :
    -((p.beta * p.psi + p.psi * M) *
      (max (-x 0) 0 + (max (-(p.kCD - (x 0 + x 1))) 0 + max (-x 1) 0))) ≤ -p.field u x 2 := by
  rw [field_two]
  have hu0 : u 0 ≤ 1 := by linarith [hu.2.1, hu.2.2]
  exact inw_phage_upper hp.2.2.2.2.1 (psi_nonneg hp) hp.2.2.2.2.2.1 (q_pos hp).le
    (kCD_pos hp).le (by simpa [Params.phageBound] using (sub_neg.1 hx)) (w.hi 2) hu0
    (add_nonneg (le_max_right _ _) (le_max_right _ _))
    (by linarith [le_max_left (-(p.kCD - (x 0 + x 1))) 0, le_max_left (-x 1) 0])

private theorem inw8 {p : Params} (hp : p.IsValid) {M η : ℝ} {x : State}
    (w : Win p M η x) {u : Control}
    (hu : u ∈ U) (hx : p.phageBound - x 4 < 0) :
    -((p.beta * p.psi + p.psi * M) *
      (max (-x 1) 0 + (max (-(p.kCD - (x 0 + x 1))) 0 + max (-x 0) 0))) ≤ -p.field u x 4 := by
  rw [field_four]
  have hu1 : u 1 ≤ 1 := by linarith [hu.1, hu.2.2]
  exact inw_phage_upper hp.2.2.2.2.1 (psi_nonneg hp) hp.2.2.2.2.2.1 (q_pos hp).le
    (kCD_pos hp).le (by simpa [Params.phageBound] using (sub_neg.1 hx)) (w.hi 4) hu1
    (add_nonneg (le_max_right _ _) (le_max_right _ _))
    (by linarith [le_max_left (-(p.kCD - (x 0 + x 1))) 0, le_max_left (-x 0) 0])

private theorem inw7 {p : Params} (hp : p.IsValid) {M η : ℝ} {x : State}
    (w : Win p M η x) (u : Control)
    (hx : 1 - x 3 < 0) :
    -(p.alpha * M * (4 * M / (p.KN / p.KD)) * max (-(1 - x 3)) 0) ≤ -p.field u x 3 := by
  rw [field_three, max_eq_left (by linarith)]
  have hα : 0 ≤ p.alpha := hp.2.2.2.2.2.2.2.1
  set h := (x 0 + x 1) / (x 0 + x 1 + p.KN / p.KD)
  have hh := w.abs_hill hp
  have hh' : -(4 * M / (p.KN / p.KD)) ≤ h := by linarith [neg_abs_le h]
  have e : -(p.alpha * x 3 * (1 - x 3) * (x 0 + x 1) / (x 0 + x 1 + p.KN / p.KD)) =
      p.alpha * (x 3 * -(1 - x 3)) * h := by simp only [h]; ring
  rw [e]
  have hx3 : 0 < x 3 := by linarith
  have hm : 0 < -(1 - x 3) := by linarith
  have hxm : 0 < x 3 * -(1 - x 3) := mul_pos hx3 hm
  have hxmM : x 3 * -(1 - x 3) ≤ M * -(1 - x 3) := mul_le_mul_of_nonneg_right (w.hi 3) hm.le
  have hc : 0 ≤ 4 * M / (p.KN / p.KD) := by
    have : 0 < p.KN / p.KD := div_pos hp.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1
    have : 0 ≤ M := by linarith [w.hM]
    positivity
  have h1 : (x 3 * -(1 - x 3)) * -(4 * M / (p.KN / p.KD)) ≤ (x 3 * -(1 - x 3)) * h :=
    mul_le_mul_of_nonneg_left hh' hxm.le
  have h2 : (M * -(1 - x 3)) * -(4 * M / (p.KN / p.KD)) ≤
      (x 3 * -(1 - x 3)) * -(4 * M / (p.KN / p.KD)) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hα
  nlinarith

private theorem inw5 {p : Params} (hp : p.IsValid) {M η : ℝ} {x : State}
    (w : Win p M η x) (u : Control)
    (hx : p.kCD - (x 0 + x 1) < 0) :
    -((2 * M / p.kCD * (p.r + p.rRes) + 4 * (p.phi * p.PC) * M + p.epsilon * p.KI) *
      (max (-x 0) 0 + max (-x 1) 0 + max (-x 2) 0 + max (-x 3) 0 + max (-x 4) 0)) ≤
      -(p.field u x 0 + p.field u x 1) := by
  have hp' := hp
  obtain ⟨hr, hrR, ⟨hmu0, hmu1⟩, hphi, hbeta, homega, heps, halpha, hKC, hKD, hPC, hKI, hKN,
    hrho⟩ := hp
  have hk : 0 < p.kCD := div_pos hKC hKD
  have hM0 : 0 ≤ M := by linarith [w.hM]
  rw [field_zero, field_one]
  set b := x 0 + x 1 with hbdef
  set s2 := x 2 / (1 + x 2)
  set s4 := x 4 / (1 + x 4)
  set t := x 3 / (1 + b)
  have e1 : p.phi * p.PC * x 2 / (1 + x 2) = p.phi * p.PC * s2 := by simp only [s2, mul_div_assoc]
  have e2 : p.phi * p.PC * x 4 / (1 + x 4) = p.phi * p.PC * s4 := by simp only [s4, mul_div_assoc]
  have e3 : p.epsilon * p.KI * x 3 / (1 + b) = p.epsilon * p.KI * t := by
    simp only [t, mul_div_assoc]
  rw [e1, e2, e3]
  set n0 := max (-x 0) 0
  set n1 := max (-x 1) 0
  set n2 := max (-x 2) 0
  set n3 := max (-x 3) 0
  set n4 := max (-x 4) 0
  have hn0 : -x 0 ≤ n0 := le_max_left _ _
  have hn1 : -x 1 ≤ n1 := le_max_left _ _
  have hn3 : -x 3 ≤ n3 := le_max_left _ _
  have hn0' : 0 ≤ n0 := le_max_right _ _
  have hn1' : 0 ≤ n1 := le_max_right _ _
  have hn2' : 0 ≤ n2 := le_max_right _ _
  have hn3' : 0 ≤ n3 := le_max_right _ _
  have hn4' : 0 ≤ n4 := le_max_right _ _
  have hφP : 0 ≤ p.phi * p.PC := mul_nonneg hphi hPC.le
  have heK : 0 ≤ p.epsilon * p.KI := mul_nonneg heps hKI.le
  have hbk : p.kCD < b := by linarith
  have hb0 : 0 < b := hk.trans hbk
  have hbM : b ≤ 2 * M := by linarith [w.hi 0, w.hi 1]
  -- the regrouping
  have e4 : -(p.r * x 0 * (1 - b / p.kCD) * (1 - p.mu) - x 0 * (p.phi * p.PC * s2) -
        p.epsilon * p.KI * t * x 0 +
      (p.rRes * x 1 * (1 - b / p.kCD) + p.mu * p.r * x 0 * (1 - b / p.kCD) -
        x 1 * (p.phi * p.PC * s4) - p.epsilon * p.KI * t * x 1)) =
      (b / p.kCD - 1) * (p.r * x 0 + p.rRes * x 1) +
        p.phi * p.PC * (x 0 * s2 + x 1 * s4) + p.epsilon * p.KI * (t * b) := by
    rw [hbdef]; ring
  rw [e4]
  -- first term
  have hg0 : 0 ≤ b / p.kCD - 1 := by rw [sub_nonneg, le_div_iff₀ hk]; linarith
  have hg1 : b / p.kCD - 1 ≤ 2 * M / p.kCD := by
    have : b / p.kCD ≤ 2 * M / p.kCD := div_le_div_of_nonneg_right hbM hk.le
    linarith
  have hS : -(p.r * n0 + p.rRes * n1) ≤ p.r * x 0 + p.rRes * x 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hn0 hr, mul_le_mul_of_nonneg_left hn1 hrR]
  have hT1 : -(2 * M / p.kCD * (p.r * n0 + p.rRes * n1)) ≤
      (b / p.kCD - 1) * (p.r * x 0 + p.rRes * x 1) := by
    have hpos : 0 ≤ p.r * n0 + p.rRes * n1 := by positivity
    have a1 : (b / p.kCD - 1) * -(p.r * n0 + p.rRes * n1) ≤
        (b / p.kCD - 1) * (p.r * x 0 + p.rRes * x 1) := mul_le_mul_of_nonneg_left hS hg0
    have a2 : (b / p.kCD - 1) * (p.r * n0 + p.rRes * n1) ≤
        2 * M / p.kCD * (p.r * n0 + p.rRes * n1) := mul_le_mul_of_nonneg_right hg1 hpos
    nlinarith
  -- second term
  have hs2 := neg_le_mul (w.abs_coord 0) w.abs_s2
  have hs4 := neg_le_mul (w.abs_coord 1) w.abs_s4
  have hd2 := negPart_div_le w.den2
  have hd4 := negPart_div_le w.den4
  have hT2 : -(2 * M * n0 + 2 * M * n2 + (2 * M * n1 + 2 * M * n4)) ≤ x 0 * s2 + x 1 * s4 := by
    have : M * max (-s2) 0 ≤ M * (2 * n2) := mul_le_mul_of_nonneg_left hd2 hM0
    have : M * max (-s4) 0 ≤ M * (2 * n4) := mul_le_mul_of_nonneg_left hd4 hM0
    linarith
  have hT2' := mul_le_mul_of_nonneg_left hT2 hφP
  -- third term
  have hT3 : -n3 ≤ t * b := by
    have e5 : t * b = x 3 * (b / (1 + b)) := by simp only [t]; ring
    rw [e5]
    have hq0 : 0 ≤ b / (1 + b) := div_nonneg hb0.le (by linarith)
    have hq1 : b / (1 + b) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rcases le_total 0 (x 3) with h | h
    · have := mul_nonneg h hq0
      linarith
    · have := mul_le_mul_of_nonpos_left hq1 h
      rw [mul_one] at this
      linarith
  have hT3' := mul_le_mul_of_nonneg_left hT3 heK
  have hkr : 0 ≤ 2 * M / p.kCD := by positivity
  have key : (2 * M / p.kCD * (p.r + p.rRes) + 4 * (p.phi * p.PC) * M + p.epsilon * p.KI) *
      (n0 + n1 + n2 + n3 + n4) =
      (2 * M / p.kCD * (p.r * n0 + p.rRes * n1) +
        p.phi * p.PC * (2 * M * n0 + 2 * M * n2 + (2 * M * n1 + 2 * M * n4)) +
        p.epsilon * p.KI * n3) +
      (2 * M / p.kCD * p.r * (n1 + n2 + n3 + n4) + 2 * M / p.kCD * p.rRes * (n0 + n2 + n3 + n4) +
        2 * (p.phi * p.PC) * M * (n0 + n1 + n2 + n4) + 4 * (p.phi * p.PC) * M * n3 +
        p.epsilon * p.KI * (n0 + n1 + n2 + n4)) := by ring
  have hD : 0 ≤ 2 * M / p.kCD * p.r * (n1 + n2 + n3 + n4) +
      2 * M / p.kCD * p.rRes * (n0 + n2 + n3 + n4) +
      2 * (p.phi * p.PC) * M * (n0 + n1 + n2 + n4) + 4 * (p.phi * p.PC) * M * n3 +
      p.epsilon * p.KI * (n0 + n1 + n2 + n4) := by positivity
  rw [key]
  have e6 : p.epsilon * p.KI * -n3 = -(p.epsilon * p.KI * n3) := by ring
  have e7 : p.phi * p.PC * -(2 * M * n0 + 2 * M * n2 + (2 * M * n1 + 2 * M * n4)) =
      -(p.phi * p.PC * (2 * M * n0 + 2 * M * n2 + (2 * M * n1 + 2 * M * n4))) := by ring
  rw [e6] at hT3'
  rw [e7] at hT2'
  linarith

/-- The nine constraint values of `omegaSet`. -/
private noncomputable def con (p : Params) (x : State) : Fin 9 → ℝ :=
  ![x 0, x 1, x 2, x 3, x 4, p.kCD - (x 0 + x 1), p.phageBound - x 2, 1 - x 3,
    p.phageBound - x 4]

private theorem mem_omegaSet_iff (p : Params) (x : State) :
    x ∈ p.omegaSet ↔ ∀ k, 0 ≤ con p x k := by
  constructor
  · rintro ⟨h, h5, h6, h7, h8⟩ k
    fin_cases k <;> simp [con] <;> linarith [h 0, h 1, h 2, h 3, h 4]
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8
    simp [con] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨fun i => ?_, by linarith, by linarith, by linarith, by linarith⟩
    fin_cases i <;> simpa

/-- The `i`-th coordinate, as a continuous linear functional. -/
private noncomputable def pr (i : Fin 5) : State →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i

/-- The linear parts of the constraint values. -/
private noncomputable def conL : Fin 9 → (State →L[ℝ] ℝ) :=
  ![pr 0, pr 1, pr 2, pr 3, pr 4, -(pr 0 + pr 1), -pr 2, -pr 3, -pr 4]

private theorem con_eq (p : Params) (x : State) (k : Fin 9) :
    con p x k = conL k x + con p 0 k := by
  fin_cases k <;> simp [con, conL, pr] <;> ring

private theorem con_cases (p : Params) (x : State) :
    con p x 0 = x 0 ∧ con p x 1 = x 1 ∧ con p x 2 = x 2 ∧ con p x 3 = x 3 ∧ con p x 4 = x 4 ∧
      con p x 5 = p.kCD - (x 0 + x 1) ∧ con p x 6 = p.phageBound - x 2 ∧ con p x 7 = 1 - x 3 ∧
      con p x 8 = p.phageBound - x 4 := by
  simp [con]

private theorem conL_cases (y : State) :
    conL 0 y = y 0 ∧ conL 1 y = y 1 ∧ conL 2 y = y 2 ∧ conL 3 y = y 3 ∧ conL 4 y = y 4 ∧
      conL 5 y = -(y 0 + y 1) ∧ conL 6 y = -y 2 ∧ conL 7 y = -y 3 ∧ conL 8 y = -y 4 := by
  simp [conL, pr]

private theorem step_bound {K Kk S N c : ℝ} (hKk : 0 ≤ Kk) (hK : Kk ≤ K) (hS : 0 ≤ S) (hSN : S ≤ N)
    (h : -(Kk * S) ≤ c) : -(K * N) ≤ c := by
  have : Kk * S ≤ K * N := mul_le_mul hK hSN hS (hKk.trans hK)
  linarith

/-- All nine constraints point inward on the window, up to the total violation. -/
private theorem inward {p : Params} (hp : p.IsValid) {M η : ℝ} (hM : 1 ≤ M) :
    ∃ K, 0 ≤ K ∧ ∀ (x : State) (u : Control), Win p M η x → u ∈ U → ∀ k, con p x k < 0 →
      -(K * ∑ j, max (-con p x j) 0) ≤ conL k (p.field u x) := by
  obtain ⟨hr, hrR, ⟨hmu0, hmu1⟩, hphi, hbeta, homega, heps, halpha, hKC, hKD, hPC, hKI, hKN,
    hrho⟩ := hp
  have hp : p.IsValid := ⟨hr, hrR, ⟨hmu0, hmu1⟩, hphi, hbeta, homega, heps, halpha, hKC, hKD,
    hPC, hKI, hKN, hrho⟩
  have hk : 0 < p.kCD := kCD_pos hp
  have hψ := psi_nonneg hp
  have hc : 0 < p.KN / p.KD := div_pos hKN hKD
  have hM0 : 0 ≤ M := by linarith
  set K0 := p.r * (1 + 2 * M / p.kCD) + p.phi * p.PC * (2 * M) + p.epsilon * p.KI * (2 * M)
  set K1 := p.rRes * (1 + 2 * M / p.kCD) + p.phi * p.PC * (2 * M) + p.epsilon * p.KI * (2 * M) +
    p.mu * p.r * (1 + 2 * M / p.kCD) + p.mu * p.r * M / p.kCD
  set K2 := 2 * p.beta * p.psi * M + p.psi * M
  set K3 := p.alpha * (1 + M) * (4 * M / (p.KN / p.KD))
  set K5 := 2 * M / p.kCD * (p.r + p.rRes) + 4 * (p.phi * p.PC) * M + p.epsilon * p.KI
  set K6 := p.beta * p.psi + p.psi * M
  set K7 := p.alpha * M * (4 * M / (p.KN / p.KD))
  have hK0 : 0 ≤ K0 := by positivity
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  have hK3 : 0 ≤ K3 := by positivity
  have hK5 : 0 ≤ K5 := by positivity
  have hK6 : 0 ≤ K6 := by positivity
  have hK7 : 0 ≤ K7 := by positivity
  refine ⟨K0 + K1 + K2 + K3 + K5 + K6 + K7, by positivity, ?_⟩
  intro x u w hu k hk
  have hN : ∑ j, max (-con p x j) 0 = max (-x 0) 0 + max (-x 1) 0 + max (-x 2) 0 +
      max (-x 3) 0 + max (-x 4) 0 + max (-(p.kCD - (x 0 + x 1))) 0 +
      max (-(p.phageBound - x 2)) 0 + max (-(1 - x 3)) 0 + max (-(p.phageBound - x 4)) 0 := by
    simp [Fin.sum_univ_succ, con]
    ring
  rw [hN]
  have m0 : 0 ≤ max (-x 0) 0 := le_max_right _ _
  have m1 : 0 ≤ max (-x 1) 0 := le_max_right _ _
  have m2 : 0 ≤ max (-x 2) 0 := le_max_right _ _
  have m3 : 0 ≤ max (-x 3) 0 := le_max_right _ _
  have m4 : 0 ≤ max (-x 4) 0 := le_max_right _ _
  have m5 : 0 ≤ max (-(p.kCD - (x 0 + x 1))) 0 := le_max_right _ _
  have m6 : 0 ≤ max (-(p.phageBound - x 2)) 0 := le_max_right _ _
  have m7 : 0 ≤ max (-(1 - x 3)) 0 := le_max_right _ _
  have m8 : 0 ≤ max (-(p.phageBound - x 4)) 0 := le_max_right _ _
  generalize hNdef : max (-x 0) 0 + max (-x 1) 0 + max (-x 2) 0 +
      max (-x 3) 0 + max (-x 4) 0 + max (-(p.kCD - (x 0 + x 1))) 0 +
      max (-(p.phageBound - x 2)) 0 + max (-(1 - x 3)) 0 + max (-(p.phageBound - x 4)) 0 = N
  have hK : K0 + K1 + K2 + K3 + K5 + K6 + K7 = K0 + K1 + K2 + K3 + K5 + K6 + K7 := rfl
  fin_cases k
  · have hk' : x 0 < 0 := hk
    change -((K0 + K1 + K2 + K3 + K5 + K6 + K7) * N) ≤ p.field u x 0
    exact step_bound hK0 (by linarith) m0 (by linarith) (inw0 hp w u hk')
  · have hk' : x 1 < 0 := hk
    change -((K0 + K1 + K2 + K3 + K5 + K6 + K7) * N) ≤ p.field u x 1
    exact step_bound hK1 (by linarith) (by positivity) (by linarith) (inw1 hp w u hk')
  · have hk' : x 2 < 0 := hk
    change -((K0 + K1 + K2 + K3 + K5 + K6 + K7) * N) ≤ p.field u x 2
    exact step_bound hK2 (by linarith) (by positivity) (by linarith) (inw2 hp w hu hk')
  · have hk' : x 3 < 0 := hk
    change -((K0 + K1 + K2 + K3 + K5 + K6 + K7) * N) ≤ p.field u x 3
    exact step_bound hK3 (by linarith) m3 (by linarith) (inw3 hp w u hk')
  · have hk' : x 4 < 0 := hk
    change -((K0 + K1 + K2 + K3 + K5 + K6 + K7) * N) ≤ p.field u x 4
    exact step_bound hK2 (by linarith) (by positivity) (by linarith) (inw4 hp w hu hk')
  · have hk' : p.kCD - (x 0 + x 1) < 0 := hk
    change -((K0 + K1 + K2 + K3 + K5 + K6 + K7) * N) ≤ -(p.field u x 0 + p.field u x 1)
    exact step_bound hK5 (by linarith) (by positivity) (by linarith) (inw5 hp w u hk')
  · have hk' : p.phageBound - x 2 < 0 := hk
    change -((K0 + K1 + K2 + K3 + K5 + K6 + K7) * N) ≤ -p.field u x 2
    exact step_bound hK6 (by linarith) (by positivity) (by linarith) (inw6 hp w hu hk')
  · have hk' : 1 - x 3 < 0 := hk
    change -((K0 + K1 + K2 + K3 + K5 + K6 + K7) * N) ≤ -p.field u x 3
    exact step_bound hK7 (by linarith) m7 (by linarith) (inw7 hp w u hk')
  · have hk' : p.phageBound - x 4 < 0 := hk
    change -((K0 + K1 + K2 + K3 + K5 + K6 + K7) * N) ≤ -p.field u x 4
    exact step_bound hK6 (by linarith) (by positivity) (by linarith) (inw8 hp w hu hk')

/-- Modify the control on a null set so that it lies in `U` everywhere. -/
private theorem exists_ctrl (u : ℝ → Control)
    (hU : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), u t ∈ U) :
    ∃ v : ℝ → Control, (∀ t, v t ∈ U) ∧ ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), v t = u t := by
  classical
  refine ⟨fun t => if u t ∈ U then u t else 0, fun t => ?_, hU.mono fun t ht => by simp [ht]⟩
  by_cases h : u t ∈ U
  · simp [h]
  · change (if u t ∈ U then u t else 0) ∈ U
    simp only [h, ↓reduceIte]
    simp [U]

private theorem isSolution_congr (p : Params) {u v : ℝ → Control} {x : ℝ → State} {T : ℝ}
    (huv : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), v t = u t) (hx : p.IsSolution u x T)
    (hT : 0 ≤ T) : p.IsSolution v x T := by
  have hae : ∀ b : ℝ, 0 ≤ b → ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) b →
      p.field (u s) (x s) = p.field (v s) (x s) := by
    intro b hb
    have h := (ae_restrict_iff' measurableSet_Ici).1 huv
    filter_upwards [h] with s hs hsI
    have : 0 ≤ s := by
      rw [uIoc_of_le hb] at hsI
      exact hsI.1.le
    rw [hs this]
  refine ⟨?_, fun t ht => ?_⟩
  · exact intervalIntegrable_iff.2 (Integrable.congr (intervalIntegrable_iff.1 hx.1)
      ((ae_restrict_iff' measurableSet_uIoc).2 (hae T hT)))
  · rw [hx.2 t ht, intervalIntegral.integral_congr_ae (hae t ht.1)]

/-- Continuous induction: a closed set that the solution cannot leave locally is invariant. -/
private theorem mem_of_local {x : ℝ → State} {T : ℝ} {Ω : Set State} (hΩ : IsClosed Ω)
    (hx : ContinuousOn x (Icc 0 T)) (h0 : x 0 ∈ Ω)
    (hloc : ∀ t₀ ∈ Ico 0 T, x t₀ ∈ Ω → ∃ δ > 0, ∀ s ∈ Icc t₀ (t₀ + δ), s ≤ T → x s ∈ Ω) :
    ∀ t ∈ Icc 0 T, x t ∈ Ω := by
  have hsub : Icc 0 T ⊆ {t | x t ∈ Ω} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ h0 ?_
    · have := hx.preimage_isClosed_of_isClosed isClosed_Icc hΩ
      rwa [Set.inter_comm] at this
    · rintro t ⟨ht, htI⟩
      obtain ⟨δ, hδ, h⟩ := hloc t htI ht
      have hpos : 0 < min δ (T - t) := lt_min hδ (by linarith [htI.2])
      refine mem_of_superset (Ioo_mem_nhdsGT (show t < t + min δ (T - t) by linarith)) ?_
      intro s hs
      exact h s ⟨hs.1.le, by linarith [hs.2, min_le_left δ (T - t)]⟩
        (by linarith [hs.2, min_le_right δ (T - t)])
  exact fun t ht => hsub ht

/-- Shifting the integral equation to a window `[t₀, t₀ + δ]`, through a linear functional. -/
private theorem shift_eq {x F : ℝ → State} {T t₀ δ : ℝ} (ht₀ : 0 ≤ t₀) (hT : t₀ + δ ≤ T)
    (hF : IntervalIntegrable F volume 0 T)
    (hx : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, F s) (ℓ : State →L[ℝ] ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 δ) :
    ℓ (x (t₀ + s)) = ℓ (x t₀) + ∫ r in (0 : ℝ)..s, ℓ (F (t₀ + r)) := by
  have hT0 : 0 ≤ T := by linarith [hs.1, hs.2]
  have hint : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → IntervalIntegrable F volume a b :=
    fun a b ha hb => hF.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hT0])
      (by rwa [uIcc_of_le hT0]))
  have hm1 : t₀ ∈ Icc 0 T := ⟨ht₀, by linarith [hs.1, hs.2]⟩
  have hm2 : t₀ + s ∈ Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 := hx (t₀ + s) hm2
  have h2 := hx t₀ hm1
  have hsplit : (∫ r in (0 : ℝ)..(t₀ + s), F r) =
      (∫ r in (0 : ℝ)..t₀, F r) + ∫ r in t₀..(t₀ + s), F r :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 t₀ ⟨le_rfl, hT0⟩ hm1)
      (hint t₀ (t₀ + s) hm1 hm2)).symm
  have hshift : (∫ r in t₀..(t₀ + s), F r) = ∫ r in (0 : ℝ)..s, F (t₀ + r) := by
    simp
  have hi : IntervalIntegrable (fun r => F (t₀ + r)) volume 0 s := by
    have := (hint t₀ (t₀ + s) hm1 hm2).comp_add_left t₀
    simpa using this
  have hcomm : ℓ (∫ r in (0 : ℝ)..s, F (t₀ + r)) = ∫ r in (0 : ℝ)..s, ℓ (F (t₀ + r)) :=
    (ℓ.intervalIntegral_comp_comm hi).symm
  rw [h1, h2, hsplit, hshift, map_add, map_add, map_add, hcomm]
  ring

private theorem continuous_con (p : Params) (k : Fin 9) :
    Continuous fun x : State => con p x k := by
  have : (fun x : State => con p x k) = fun x => conL k x + con p 0 k :=
    funext fun x => con_eq p x k
  rw [this]
  exact (conL k).continuous.add continuous_const

private theorem isClosed_omegaSet (p : Params) : IsClosed p.omegaSet := by
  have : p.omegaSet = ⋂ k, {x | 0 ≤ con p x k} := by
    ext x
    simp [mem_omegaSet_iff]
  rw [this]
  exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_con p k)

private theorem continuousOn_of_isSolution {p : Params} {u : ℝ → Control} {x : ℝ → State} {T : ℝ}
    (hx : p.IsSolution u x T) (hT : 0 ≤ T) : ContinuousOn x (Icc 0 T) := by
  have hi : IntegrableOn (fun s => p.field (u s) (x s)) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hx.1
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hT] at hc
  exact (continuousOn_const.add hc).congr fun t ht => hx.2 t ht

private theorem local_step {p : Params} (hp : p.IsValid) {v : ℝ → Control} (hvU : ∀ t, v t ∈ U)
    {x : ℝ → State} {T : ℝ} (hx : p.IsSolution v x T) (hc : ContinuousOn x (Icc 0 T))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T) (hxt₀ : x t₀ ∈ p.omegaSet) :
    ∃ δ > 0, ∀ s ∈ Icc t₀ (t₀ + δ), s ≤ T → x s ∈ p.omegaSet := by
  have hcN : 0 < p.KN / p.KD := div_pos hp.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1
  set η : ℝ := min (1 / 4) (p.KN / p.KD / 4) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  set M : ℝ := ‖x t₀‖ + 1 with hMdef
  have hM : 1 ≤ M := by have := norm_nonneg (x t₀); linarith
  obtain ⟨K, hK0, hK⟩ := inward hp (η := η) hM
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousWithinAt_iff.1 (hc t₀ ⟨ht₀.1, ht₀.2.le⟩) η hη
  set δ := min (δ₁ / 2) (T - t₀) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (by linarith [ht₀.2])
  have hδ1 : δ ≤ δ₁ / 2 := min_le_left _ _
  have hδ2 : δ ≤ T - t₀ := min_le_right _ _
  have hxt₀' := (mem_omegaSet_iff p (x t₀)).1 hxt₀
  have hmem : ∀ r ∈ Icc 0 δ, t₀ + r ∈ Icc 0 T := fun r hr =>
    ⟨by linarith [ht₀.1, hr.1], by linarith [hr.2]⟩
  have hwin : ∀ r ∈ Icc 0 δ, Win p M η (x (t₀ + r)) := by
    intro r hr
    have hd : dist (t₀ + r) t₀ < δ₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hr.1]
      linarith [hr.2]
    have hxd := hδ₁' (hmem r hr) hd
    refine ⟨hM, hη.le, min_le_left _ _, min_le_right _ _, fun i => ?_, fun i => ?_⟩
    · have h1 : dist (x (t₀ + r) i) (x t₀ i) < η := (dist_le_pi_dist _ _ i).trans_lt hxd
      have h0 : 0 ≤ x t₀ i := hxt₀.1 i
      rw [Real.dist_eq] at h1
      linarith [neg_abs_le (x (t₀ + r) i - x t₀ i)]
    · have h1 : dist (x (t₀ + r) i) (x t₀ i) < η := (dist_le_pi_dist _ _ i).trans_lt hxd
      have h2 : x t₀ i ≤ ‖x t₀‖ := by
        have := norm_le_pi_norm (x t₀) i
        rw [Real.norm_eq_abs] at this
        exact (le_abs_self _).trans this
      rw [Real.dist_eq] at h1
      have : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
      linarith [le_abs_self (x (t₀ + r) i - x t₀ i)]
  have hF : IntervalIntegrable (fun s => p.field (v s) (x s)) volume 0 T := hx.1
  have hiw : IntervalIntegrable (fun r => p.field (v (t₀ + r)) (x (t₀ + r))) volume 0 δ := by
    have h1 : IntervalIntegrable (fun s => p.field (v s) (x s)) volume t₀ (t₀ + δ) :=
      hF.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith [ht₀.1])]
        exact Icc_subset_Icc ht₀.1 (by linarith))
    simpa using h1.comp_add_left t₀
  have key : ∀ k, ∀ r ∈ Icc 0 δ, 0 ≤ con p (x (t₀ + r)) k := by
    intro k r hr
    refine MathlibExt.Analysis.ODE.nonneg_of_integral_eq (ι := Fin 9) (T := δ) (K := K)
      (y := fun k r => con p (x (t₀ + r)) k)
      (f := fun k r => conL k (p.field (v (t₀ + r)) (x (t₀ + r)))) hK0 ?_ ?_ ?_ ?_ ?_ k hr
    · intro k
      exact (continuous_con p k).comp_continuousOn
        (hc.comp (continuousOn_const.add continuousOn_id) fun r hr => hmem r hr)
    · intro k
      simpa using hxt₀' k
    · intro k
      exact (conL k).integrable_comp ((intervalIntegrable_iff_integrableOn_Icc_of_le hδ.le).1 hiw)
    · intro k r hr
      have h := shift_eq ht₀.1 (by linarith) hF hx.2 (conL k) hr
      simp only [add_zero]
      rw [con_eq p (x (t₀ + r)) k, con_eq p (x t₀) k, h]
      ring
    · intro k r hr hk
      exact hK (x (t₀ + r)) (v (t₀ + r)) (hwin r hr) (hvU _) k hk
  refine ⟨δ, hδ, fun s hs hsT => ?_⟩
  have hr : s - t₀ ∈ Icc 0 δ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [mem_omegaSet_iff]
  intro k
  simpa using key k (s - t₀) hr

/-- **Positive invariance for phage therapy with resistance and innate immunity.** Every
measurable control valued in `U` preserves `omegaSet`: every solution starting in this region
remains nonnegative, its total bacterial density stays at most `kCD`, each phage density stays
at most `(q + β ψ kCD)/ω`, and its normalized immune response stays at most `1`.

The biological sign assumptions are explicit in `IsValid`: kinetic rates are nonnegative,
capacities, maximal dosing and phage decay are positive, and the mutation probability lies in
`[0,1]`. Controls are represented up to Lebesgue null sets. The integral solution formulation
allows measurable controls. Arbitrary finite horizons express
invariance throughout a solution's lifetime.

Source: G. Li, C. Y. Leung, Y. Wardi et al., "Optimizing the timing and composition of therapeutic
phage cocktails: a control-theoretic approach", Bulletin of Mathematical Biology 82 (2020),
article 75, https://doi.org/10.1007/s11538-020-00751-w, §2.1, equations (1)–(13), and §3.1,
Proposition 1.

The proof does not use the measurability hypothesis `_hu`: `p.IsSolution u x T` already asks
`fun s => p.field (u s) (x s)` to be integrable on `[0, T]`. -/
theorem omegaSet_posInvariant (p : Params) (hp : p.IsValid)
    (u : ℝ → Control) (_hu : AEMeasurable u (volume.restrict (Ici 0)))
    (hU : ∀ᵐ t ∂(volume.restrict (Ici 0)), u t ∈ U)
    (T : ℝ) (hT : 0 ≤ T) (x : ℝ → State) (hx : p.IsSolution u x T)
    (hx₀ : x 0 ∈ p.omegaSet) :
    ∀ t ∈ Icc 0 T, x t ∈ p.omegaSet := by
  obtain ⟨v, hvU, hvu⟩ := exists_ctrl u hU
  have hxv := isSolution_congr p hvu hx hT
  have hc := continuousOn_of_isSolution hxv hT
  exact mem_of_local (isClosed_omegaSet p) hc hx₀ fun t₀ ht₀ hxt₀ =>
    local_step hp hvU hxv hc ht₀ hxt₀

end WantedExt.Biology.PhageTherapyWanted
