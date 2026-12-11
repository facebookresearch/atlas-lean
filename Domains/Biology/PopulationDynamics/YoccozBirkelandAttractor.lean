/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.WeightedMovingIntegral
public import MathlibExt.Dynamics.CompactTrappingCore
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The uncoupled Yoccoz–Birkeland renewal equation

A state records the time of year and the mature female population over the last maximal
lifespan. The renewal integral determines the population at the endpoint. The trapping
region has a strictly positive floor; in particular it cannot absorb the zero solution.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped NNReal

namespace YoccozBirkeland

/-- Coefficients of the uncoupled renewal model: positive ages `A₀ < A₁`, fertility scale
`m₀ > 0`, exponent `γ ≥ 1`, winter length `0 < winter < 1`, fertility `m`, and seasonal
fraction `season` on the year circle with values in `[0,1]`. For `0 ≤ x ≤ 1`, fertility
lies in `[m₀/2,m₀]`; for `x ≥ 1`, it lies in `[min(1/2,x^(-γ))m₀,m₀ x^(-γ)]`.
The product `x m(x)` is uniformly continuous on the nonnegative half-line. The seasonal
coefficient is locally integrable; in each phase, looking backwards in age, there is an
interval of length `1 - winter` on which it equals one (endpoints do not affect integrals).
The circle encodes the one-year periodicity.

Sources: Arlot, Marmi and Papini, *Coupling the Yoccoz–Birkeland population model with price
dynamics*, §2, equation (2.1) and Theorem 2.1(assumptions 1–2), arXiv:1803.05404. -/
structure Model where
  A₀ : ℝ
  A₁ : ℝ
  m₀ : ℝ
  γ : ℝ
  winter : ℝ
  fertility : ℝ → ℝ
  season : UnitAddCircle → ℝ
  age_pos : 0 < A₀
  ages : A₀ < A₁
  fertility_pos : 0 < m₀
  exponent : 1 ≤ γ
  winter_mem : winter ∈ Ioo 0 1
  small : ∀ x ∈ Icc 0 1, fertility x ∈ Icc (m₀ / 2) m₀
  large : ∀ x ≥ 1, fertility x ∈ Icc (min (1 / 2) (x ^ (-γ)) * m₀) (m₀ * x ^ (-γ))
  regular : UniformContinuousOn (fun x => x * fertility x) (Ici 0)
  season_mem : ∀ θ, season θ ∈ Icc 0 1
  season_integrable : ∀ (θ : UnitAddCircle) (a b : ℝ),
    IntervalIntegrable (fun u : ℝ => season (θ + (u : UnitAddCircle))) volume a b
  summer : ∀ θ : UnitAddCircle, ∃ v : ℝ, ∀ a ∈ Ioo v (v + (1 - winter)),
    season (θ - (a : UnitAddCircle)) = 1

namespace Model

/-- For a renewal model the seasonal mass constant is the integral of `1 - a/A₁` from
`A₀ + winter` to `A₀ + 1`.

Sources: Arlot, Marmi and Papini, §2, Theorem 2.1 (assumption 3). -/
noncomputable def c₀ (p : Model) : ℝ :=
  ∫ a in p.A₀ + p.winter..p.A₀ + 1, 1 - a / p.A₁

/-- For a renewal model the uniform ceiling is `m₀ (A₁/2) (1 - A₀/A₁)`.

Sources: Arlot, Marmi and Papini, §2, Theorem 2.1. -/
noncomputable def ceiling (p : Model) : ℝ := p.m₀ * (p.A₁ / 2) * (1 - p.A₀ / p.A₁)

/-- For a renewal model the floor in the trapping region is `(c₀ m₀/2) ceiling^(1-γ)`.

Sources: Arlot, Marmi and Papini, §2, Theorem 2.1. -/
noncomputable def floor (p : Model) : ℝ := p.c₀ * p.m₀ / 2 * p.ceiling ^ (1 - p.γ)

/-- For a renewal model the Lipschitz bound is `m₀ (3 - A₀/A₁)`.

Sources: Arlot, Marmi and Papini, §2, Theorem 2.1. -/
noncomputable def slope (p : Model) : ℝ := p.m₀ * (3 - p.A₀ / p.A₁)

private theorem maxAge_pos (p : Model) : 0 < p.A₁ := p.age_pos.trans p.ages

/-- For a renewal model, phase `θ`, population trajectory `N` and real time `t` relative to
that phase, integrate the birth density `N(t-a) m(N(t-a)) season(θ+t-a)` against linear
survival `1-a/A₁` over the maturation-to-death interval `[A₀,A₁]`.

Sources: Arlot, Marmi and Papini, §2, equations (2.1)–(2.2). -/
noncomputable def renewal (p : Model) (θ : UnitAddCircle) (N : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in p.A₀..p.A₁, N (t-a) * p.fertility (N (t-a)) * p.season (θ + ↑(t-a)) * (1-a/p.A₁)

/-- The phase space of a renewal model consists of pairs of a season phase and a continuous
nonnegative real history on `[-A₁,0]` whose endpoint equals the renewal integral at time
zero. Projection to `[-A₁,0]` extends the history constantly outside its domain and changes
no value sampled by the integral. The subtype carries the phase and uniform-history topology.

Sources: Arlot, Marmi and Papini, §2, definition of `Y♯` following (2.3). -/
abbrev State (p : Model) := {z : UnitAddCircle × C(Icc (-p.A₁) (0 : ℝ), ℝ) //
  (∀ u, 0 ≤ z.2 u) ∧ z.2 ⟨0, by constructor <;> linarith [p.maxAge_pos]⟩ =
    p.renewal z.1 (fun x => z.2 (projIcc _ _ (by linarith [p.maxAge_pos]) x)) 0}

/-- The trapping region consists of compatible phase-labelled histories whose values are
between `floor` and `ceiling` inclusive and whose differences satisfy the absolute-value
Lipschitz bound with constant `slope` on the entire closed history interval.

Sources: Arlot, Marmi and Papini, §2, Theorem 2.1 (definition of `K`). -/
def trappingSet (p : Model) : Set p.State := {z |
  (∀ u, z.1.2 u ∈ Icc p.floor p.ceiling) ∧
    ∀ u v, |z.1.2 u - z.1.2 v| ≤ p.slope * |(u : ℝ) - v|}

/-- A continuous semiflow generates the renewal dynamics if every initial state has a
continuous nonnegative trajectory `N` satisfying the renewal equation at every `t ≥ 0`, and
at time `s ≥ 0` its phase is the initial phase plus `s` modulo one and its entire history is
`u ↦ N(s+u)` on `[-A₁,0]`. Values before `-A₁` may be extended constantly and are not used.

Sources: Arlot, Marmi and Papini, §2, definition of the semiflow following (2.3). -/
def Generates (p : Model) (φ : Flow ℝ≥0 p.State) : Prop := ∀ z : p.State,
  ∃ N : C(ℝ, ℝ), (∀ u, 0 ≤ N u) ∧ (∀ t ≥ 0, N t = p.renewal z.1.1 N t) ∧
    ∀ s : ℝ≥0, (φ s z).1.1 = z.1.1 + ↑(s : ℝ) ∧
      ∀ u : Icc (-p.A₁) (0 : ℝ), (φ s z).1.2 u = N ((s : ℝ) + u)

private theorem production_mem (p : Model) {x : ℝ} (hx : 0 ≤ x) :
    x * p.fertility x ∈ Icc 0 p.m₀ := by
  by_cases h : x ≤ 1
  · have hm := p.small x ⟨hx, h⟩
    exact ⟨mul_nonneg hx (le_trans (by linarith [p.fertility_pos]) hm.1),
      (mul_le_mul_of_nonneg_left hm.2 hx).trans (by nlinarith [p.fertility_pos])⟩
  · have h1 := le_of_lt (lt_of_not_ge h)
    have hm := p.large x h1
    have hx' : 0 < x := lt_of_lt_of_le zero_lt_one h1
    have hl : 0 ≤ min (1 / 2 : ℝ) (x ^ (-p.γ)) * p.m₀ :=
      mul_nonneg (le_min (by norm_num) (Real.rpow_nonneg hx _)) p.fertility_pos.le
    refine ⟨mul_nonneg hx (hl.trans hm.1), (mul_le_mul_of_nonneg_left hm.2 hx).trans ?_⟩
    calc x * (p.m₀ * x ^ (-p.γ)) = p.m₀ * (x ^ (-p.γ) * x) := by ring
         _ = p.m₀ * x ^ (-p.γ + 1) := by rw [Real.rpow_add_one hx'.ne']
         _ ≤ p.m₀ * 1 := mul_le_mul_of_nonneg_left
           (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [p.exponent])) p.fertility_pos.le
         _ = p.m₀ := mul_one _

private theorem survival_mem (p : Model) {a : ℝ} (ha : a ∈ Icc p.A₀ p.A₁) :
    1 - a / p.A₁ ∈ Icc 0 1 := by
  exact ⟨sub_nonneg.mpr ((div_le_one p.maxAge_pos).mpr ha.2),
    sub_le_self _ (div_nonneg (p.age_pos.le.trans ha.1) p.maxAge_pos.le)⟩

private theorem ceiling_pos (p : Model) : 0 < p.ceiling := by
  exact mul_pos (mul_pos p.fertility_pos (half_pos p.maxAge_pos))
    (sub_pos.mpr ((div_lt_one p.maxAge_pos).mpr p.ages))

/-- For every renewal model, phase and time, if the sampled population is nonnegative on
the age window `[A₀,A₁]`, the renewed population lies between zero and `Nmax`, inclusive.
No time regularity is required for this estimate on the (totalized) interval integral.

Sources: Arlot, Marmi and Papini, §2, (2.1)–(2.2) and the ceiling in Theorem 2.1;
the estimate for arbitrary nonnegative sampled data is derived here. -/
theorem renewal_mem_bounds (p : Model) (θ : UnitAddCircle) (N : ℝ → ℝ) (t : ℝ)
    (hN : ∀ a ∈ Icc p.A₀ p.A₁, 0 ≤ N (t-a)) : p.renewal θ N t ∈ Icc 0 p.ceiling := by
  let f (a : ℝ) := N (t-a) * p.fertility (N (t-a)) * p.season (θ + ↑(t-a)) * (1-a/p.A₁)
  have hb (a : ℝ) (ha : a ∈ Icc p.A₀ p.A₁) : f a ∈ Icc 0 (p.m₀ * (1-a/p.A₁)) := by
    have h := p.production_mem (hN a ha)
    have hs := p.season_mem (θ + ↑(t-a))
    have hw := (p.survival_mem ha).1
    exact ⟨mul_nonneg (mul_nonneg h.1 hs.1) hw, mul_le_mul_of_nonneg_right
      ((mul_le_mul h.2 hs.2 hs.1 p.fertility_pos.le).trans_eq (mul_one _)) hw⟩
  refine ⟨intervalIntegral.integral_nonneg p.ages.le (fun a ha => (hb a ha).1), ?_⟩
  have hi : ‖∫ a in p.A₀..p.A₁, f a‖ ≤ ∫ a in p.A₀..p.A₁, p.m₀ * (1-a/p.A₁) :=
    intervalIntegral.norm_integral_le_of_norm_le p.ages.le (ae_of_all _ fun a ha => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hb a ⟨ha.1.le, ha.2⟩).1] using
        (hb a ⟨ha.1.le, ha.2⟩).2) ((by fun_prop : Continuous _).intervalIntegrable ..)
  refine (le_abs_self _).trans (hi.trans ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_id.div_const _).intervalIntegrable ..), intervalIntegral.integral_div,
    intervalIntegral.integral_const, intervalIntegral.integral_id, smul_eq_mul]
  dsimp [ceiling]
  field_simp [p.maxAge_pos.ne']
  nlinarith [mul_nonneg (mul_nonneg p.fertility_pos.le p.age_pos.le) (sub_nonneg.mpr p.ages.le)]

/-- The identically zero trajectory satisfies the renewal equation for every model, phase and
real time, including the endpoint compatibility equation at time zero.

Sources: Derived here from Arlot, Marmi and Papini, §2, equation (2.1). -/
@[simp] theorem renewal_zero (p : Model) (θ : UnitAddCircle) (t : ℝ) :
    p.renewal θ (fun _ => 0) t = 0 := by simp [renewal]

/-- For any phase and any model the identically zero history is an endpoint-compatible state.

Sources: Derived here from Arlot, Marmi and Papini, §2, (2.1) and the definition of `Y♯`. -/
def zeroState (p : Model) (θ : UnitAddCircle) : p.State :=
  ⟨(θ, 0), fun _ => le_rfl, (p.renewal_zero θ 0).symm⟩

/-- If `c₀ m₀ > 2`, no zero history, at any phase, belongs to the trapping set: its floor
is strictly positive because the ceiling is positive, including when `γ = 1`.

Sources: Derived here from Arlot, Marmi and Papini, §2, (2.1) and Theorem 2.1's formula for `K`. -/
theorem zeroState_not_mem (p : Model) (hg : 2 < p.c₀ * p.m₀) (θ : UnitAddCircle) :
    p.zeroState θ ∉ p.trappingSet := by
  have hpos : 0 < p.floor := mul_pos (by linarith) (Real.rpow_pos_of_pos p.ceiling_pos _)
  intro h
  have hzero := (h.1 ⟨0, by constructor <;> linarith [p.maxAge_pos]⟩).1
  exact (not_le_of_gt hpos) hzero

end Model
end YoccozBirkeland
