/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.BandBarrier
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harvest allocation in a two-patch stream

Patch one is upstream. Dispersal acts in both directions, whereas drift acts only downstream.
The ratio of the two positive equilibrium densities determines both total biomass and the
allocation producing that equilibrium. This reduces the optimization to a one-variable problem.

## References

T. D. Nguyen, Z. Shuai, T. Tang, A. Veprauskas, Y. Wu and Y. Zhou, *Optimal Harvesting in
Stream Networks: Maximizing Biomass and Yield*, Bulletin of Mathematical Biology 88, 91 (2026),
[Section 3](https://doi.org/10.1007/s11538-026-01658-8). Numbering below is the journal's.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace TwoPatchStreamHarvest

/-- A two-patch stream has positive random dispersal `d`, downstream drift `q`, common competition
coefficient `c` and harvest budget `H`. The two intrinsic growth rates `r₁` and `r₂` are real.
Sources: Nguyen et al. (2026), §3, hypotheses (H1), (H2) and equation (3.2), with `c₁ = c₂`. -/
structure Stream where
  d : ℝ
  q : ℝ
  c : ℝ
  H : ℝ
  r₁ : ℝ
  r₂ : ℝ
  d_pos : 0 < d
  q_pos : 0 < q
  c_pos : 0 < c
  H_pos : 0 < H

namespace Stream

noncomputable section

private abbrev m (p : Stream) := p.d + p.q
private theorem m_pos (p : Stream) : 0 < p.m := add_pos p.d_pos p.q_pos
private abbrev a (p : Stream) (θ : ℝ) := p.r₁ - θ * p.H - p.m
private abbrev b (p : Stream) (θ : ℝ) := p.r₂ - (1 - θ) * p.H - p.d

/-- At any real split `θ`, the equilibrium equations set the upstream and downstream logistic
net growth to zero: `x(r₁-θH-cx)-(d+q)x+dy = 0` and `y(r₂-(1-θ)H-cy)+(d+q)x-dy = 0`.
Only `0 ≤ θ ≤ 1` is a harvesting allocation. No sign restriction is imposed on the densities.
Sources: Nguyen et al. (2026), §3, equations (3.2) and (3.4). -/
def IsEquilibrium (p : Stream) (θ : ℝ) (u : ℝ × ℝ) : Prop :=
  u.1 * (p.r₁ - θ * p.H - p.c * u.1) - (p.d + p.q) * u.1 + p.d * u.2 = 0 ∧
  u.2 * (p.r₂ - (1 - θ) * p.H - p.c * u.2) + (p.d + p.q) * u.1 - p.d * u.2 = 0

private def Root (p : Stream) (θ t : ℝ) : Prop :=
  0 < t ∧ 0 < p.b θ + p.m * t ∧ t * (p.b θ + p.m * t) - p.a θ - p.d / t = 0

private noncomputable def ratio (p : Stream) (θ : ℝ) : ℝ := by
  classical
  exact if h : ∃ t, p.Root θ t then h.choose else 0

private theorem ratio_spec (p : Stream) {θ : ℝ} (h : ∃ t, p.Root θ t) : p.Root θ (p.ratio θ) := by
  classical
  simpa [ratio, dite_eq_left h] using h.choose_spec

private def poly (p : Stream) (θ t : ℝ) : ℝ := t ^ 2 * (p.b θ + p.m * t) - p.a θ * t - p.d

private theorem exists_root (p : Stream) {θ : ℝ}
    (hw : 0 < p.d * (p.a θ + p.m) + p.m * (p.b θ + p.d) ∨
      0 ≤ p.d * (p.a θ + p.m) + p.m * (p.b θ + p.d) ∧ p.a θ + p.m ≠ 0) :
    ∃ t, p.Root θ t := by
  let T := 1 + (|p.a θ| + |p.b θ| + p.d + 1) / p.m
  have hm := p.m_pos
  have hd := p.d_pos
  have hquot : 0 ≤ (|p.a θ| + |p.b θ| + p.d + 1) / p.m := by positivity
  have hT : 1 ≤ T := by dsimp [T]; linarith
  have hTm : p.m * T = p.m + |p.a θ| + |p.b θ| + p.d + 1 := by
    dsimp [T]; field_simp; ring
  have hb : |p.a θ| + p.d ≤ p.b θ + p.m * T := by
    rw [hTm]; linarith [neg_abs_le (p.b θ)]
  have hTT : T ≤ T ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (show 0 ≤ T by linarith)]
  have hlarge : 0 ≤ p.poly θ T := by
    dsimp [poly]
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg T),
      mul_le_mul_of_nonneg_right hTT (abs_nonneg (p.a θ)),
      mul_le_mul_of_nonneg_right (hT.trans hTT) hd.le,
      mul_le_mul_of_nonneg_right (le_abs_self (p.a θ)) (show 0 ≤ T by linarith)]
  have hc : Continuous (p.poly θ) := by unfold poly; fun_prop
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show 0 ≤ T by linarith) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (p.poly θ 0) (p.poly θ T) from ⟨by simp [poly, hd.le], hlarge⟩)
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; simp [poly, hd.ne'] at he)
  change t ^ 2 * (p.b θ + p.m * t) - p.a θ * t - p.d = 0 at he
  have hy : 0 < p.b θ + p.m * t := by
    by_contra! h
    have hneg := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ t * (p.d * t + p.m) by positivity) h
    have halg : t * (p.d * (p.a θ + p.m) + p.m * (p.b θ + p.d)) + (p.d - p.m * t) ^ 2 =
        t * (p.d * t + p.m) * (p.b θ + p.m * t) := by linear_combination -p.d * he
    rcases hw with hw | ⟨hw, hne⟩
    · linarith [mul_pos ht' hw, sq_nonneg (p.d - p.m * t)]
    · have hn := mul_nonneg ht'.le hw
      have hz : p.d - p.m * t = 0 := by nlinarith only [hneg, hn, halg, sq_nonneg (p.d - p.m * t)]
      have hz' : t * (p.d * t + p.m) * (p.b θ + p.m * t) = 0 := by
        linarith [sq_nonneg (p.d - p.m * t)]
      have hb := (mul_eq_zero.mp hz').resolve_left (mul_pos ht' (add_pos (mul_pos hd ht') hm)).ne'
      rw [hb, mul_zero] at he
      exact hne ((mul_eq_zero.mp (show t * (p.a θ + p.m) = 0 by linarith)).resolve_left ht'.ne')
  refine ⟨t, ht', hy, ?_⟩
  rw [sub_eq_zero]
  apply (eq_div_iff ht'.ne').2
  nlinarith only [he]

private theorem feasible (p : Stream) {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (hp : p.H * p.m < p.d * p.r₁ + p.m * p.r₂) : ∃ t, p.Root θ t := by
  apply p.exists_root (Or.inl ?_)
  have := mul_nonneg (mul_nonneg hθ.1 p.H_pos.le) p.q_pos.le
  dsimp [a, b, m] at hp ⊢; linarith

private theorem probe (p : Stream) {θ t : ℝ} (h : p.Root θ t) {v : ℝ} (hv : 0 < v) :
    v * (p.b θ + p.m * v) - p.a θ - p.d / v =
      (v - t) * (p.b θ + p.m * t + p.m * v + p.d / (t * v)) := by
  obtain ⟨ht, _, he⟩ := h
  field_simp [ht.ne', hv.ne'] at he ⊢
  linear_combination v * he

private theorem root_unique (p : Stream)
    {θ t v : ℝ} (ht : p.Root θ t) (hv : p.Root θ v) : t = v := by
  have h := p.probe ht hv.1
  rw [hv.2.2] at h
  have hm := p.m_pos
  have hd := p.d_pos
  have ht' := ht.1
  have hv' := hv.1
  have hp : 0 < p.b θ + p.m * t + p.m * v + p.d / (t * v) := by
    have := ht.2.1; positivity
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hp.ne')).symm

private theorem ratio_of_root (p : Stream) {θ t : ℝ} (ht : p.Root θ t) : p.ratio θ = t :=
  p.root_unique (p.ratio_spec ⟨t, ht⟩) ht

/-- The selected equilibrium is the positive solution of the two equilibrium equations when one
exists, and the zero pair otherwise.
Sources: Nguyen et al. (2026), §3, Lemma 3.2 and equation (3.4). Zero is a totalization
convention. -/
noncomputable def equilibrium (p : Stream) (θ : ℝ) : ℝ × ℝ := by
  classical
  exact if h : ∃ u : ℝ × ℝ, 0 < u.1 ∧ 0 < u.2 ∧ p.IsEquilibrium θ u then h.choose else (0, 0)

private theorem candidate (p : Stream) {θ t : ℝ} (h : p.Root θ t) :
    let y := (p.b θ + p.m * t) / p.c
    0 < t * y ∧ 0 < y ∧ p.IsEquilibrium θ (t * y, y) := by
  let y := (p.b θ + p.m * t) / p.c
  have hc := p.c_pos
  have hy : 0 < y := div_pos h.2.1 hc
  have cy : p.c * y = p.b θ + p.m * t := by dsimp [y]; field_simp
  have hx : t * (p.c * (t * y) - p.a θ) = p.d := by
    have he := h.2.2
    rw [sub_eq_zero, eq_div_iff h.1.ne'] at he
    rw [show p.c * (t * y) = t * (p.c * y) by ring, cy]; linarith
  refine ⟨mul_pos h.1 hy, hy, ?_, ?_⟩
  · change t * y * (p.r₁ - θ * p.H - p.c * (t * y)) - p.m * (t * y) + p.d * y = 0
    dsimp only [a] at hx
    linear_combination -y * hx
  · change y * (p.r₂ - (1 - θ) * p.H - p.c * y) + p.m * (t * y) - p.d * y = 0
    rw [cy]; dsimp only [b]; ring

private theorem reconstruct (p : Stream) {θ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : p.IsEquilibrium θ (x, y)) : p.Root θ (x / y) ∧ p.b θ + p.m * (x / y) = p.c * y := by
  obtain ⟨e₁, e₂⟩ := h
  change x * (p.r₁ - θ * p.H - p.c * x) - p.m * x + p.d * y = 0 at e₁
  change y * (p.r₂ - (1 - θ) * p.H - p.c * y) + p.m * x - p.d * y = 0 at e₂
  have hb : p.b θ + p.m * (x / y) = p.c * y := by
    dsimp only [b]; field_simp [hy.ne']; linear_combination e₂
  refine ⟨⟨div_pos hx hy, hb ▸ mul_pos p.c_pos hy, ?_⟩, hb⟩
  rw [hb]; dsimp only [a]; field_simp [hx.ne', hy.ne']; linear_combination -e₁

private theorem positive_equilibrium (p : Stream) {θ t : ℝ} (h : p.Root θ t) :
    0 < (p.equilibrium θ).1 ∧ 0 < (p.equilibrium θ).2 ∧ p.IsEquilibrium θ (p.equilibrium θ) := by
  classical
  have he : ∃ u : ℝ × ℝ, 0 < u.1 ∧ 0 < u.2 ∧ p.IsEquilibrium θ u :=
    ⟨(t * ((p.b θ + p.m * t) / p.c), (p.b θ + p.m * t) / p.c), p.candidate h⟩
  simpa only [equilibrium, dite_eq_left he] using he.choose_spec

private theorem density_spec (p : Stream) {θ t : ℝ} (h : p.Root θ t) :
    p.equilibrium θ = (t * ((p.b θ + p.m * t) / p.c), (p.b θ + p.m * t) / p.c) := by
  obtain ⟨hx, hy, he⟩ := p.positive_equilibrium h
  obtain ⟨hr, hb⟩ := p.reconstruct hx hy he
  have htt := p.root_unique hr h
  rw [htt] at hb
  rw [hb, mul_div_cancel_left₀ _ p.c_pos.ne', ← htt, div_mul_cancel₀ _ hy.ne']

private theorem identify (p : Stream) {θ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : p.IsEquilibrium θ (x, y)) : (x, y) = p.equilibrium θ := by
  obtain ⟨hr, hb⟩ := p.reconstruct hx hy h
  rw [p.density_spec hr, hb, mul_div_cancel_left₀ _ p.c_pos.ne', div_mul_cancel₀ _ hy.ne']

/-- With positive dispersal, drift, competition and budget, an allocation `0 ≤ θ ≤ 1` and
`H(d+q) < d r₁ + (d+q)r₂`, the selected equilibrium is positive. A nonnegative pair solves the
equilibrium equations exactly when it is zero or is that selected pair.
Sources: Nguyen et al. (2026), §3, Lemma 3.2 and equation (3.4). Boundary classification
is derived here. -/
theorem equilibria (p : Stream) {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (hp : p.H * (p.d + p.q) < p.d * p.r₁ + (p.d + p.q) * p.r₂) :
    0 < (p.equilibrium θ).1 ∧ 0 < (p.equilibrium θ).2 ∧
      ∀ u : ℝ × ℝ, 0 ≤ u.1 → 0 ≤ u.2 →
        (p.IsEquilibrium θ u ↔ u = (0, 0) ∨ u = p.equilibrium θ) := by
  obtain ⟨t, ht⟩ := p.feasible hθ hp
  obtain ⟨hx, hy, he⟩ := p.positive_equilibrium ht
  refine ⟨hx, hy, ?_⟩
  rintro ⟨x, y⟩ hx' hy'
  change 0 ≤ x at hx'
  change 0 ≤ y at hy'
  constructor
  · intro h
    rcases hx'.eq_or_lt with hz | hx''
    · subst x
      have e := h.1
      simp [p.d_pos.ne'] at e
      simp [e]
    rcases hy'.eq_or_lt with hz | hy''
    · subst y
      have e := h.2
      simp [add_pos p.d_pos p.q_pos |>.ne', hx''.ne'] at e
    exact Or.inr (p.identify hx'' hy'' h)
  · rintro (h | h)
    · rw [h]; simp [IsEquilibrium]
    · rw [h]; exact he

/-- Total biomass is the sum of the selected upstream and downstream equilibrium densities.
Sources: Nguyen et al. (2026), §3.1, definition of total biomass. -/
noncomputable def biomass (p : Stream) (θ : ℝ) : ℝ := (p.equilibrium θ).1 + (p.equilibrium θ).2

/-- Yield at split `θ` is `θH` times the upstream density plus `(1-θ)H` times the downstream
density at the selected equilibrium.
Sources: Nguyen et al. (2026), §3.3, definition of yield. -/
noncomputable def harvestYield (p : Stream) (θ : ℝ) : ℝ :=
  θ * p.H * (p.equilibrium θ).1 + (1 - θ) * p.H * (p.equilibrium θ).2

/-- At every equilibrium, for any real split and densities, dispersal cancels from the sum:
the yield is the sum of the two intrinsic growth terms less their crowding losses.
Sources: Nguyen et al. (2026), §2, equilibrium yield identity specialized to two patches. -/
theorem yield_balance (p : Stream) {θ : ℝ} {u : ℝ × ℝ} (h : p.IsEquilibrium θ u) :
    θ * p.H * u.1 + (1 - θ) * p.H * u.2 =
      u.1 * (p.r₁ - p.c * u.1) + u.2 * (p.r₂ - p.c * u.2) := by
  linear_combination -h.1 - h.2

private abbrev residual (p : Stream) (θ t : ℝ) := t * (p.b θ + p.m * t) - p.a θ - p.d / t

private theorem residual_shift (p : Stream) (θ φ t : ℝ) :
    p.residual θ t - p.residual φ t = (θ - φ) * ((1 + t) * p.H) := by
  dsimp only [residual, a, b]; ring

private theorem nonpos_product {x y : ℝ} (hy : 0 < y) : x * y ≤ 0 ↔ x ≤ 0 := by
  constructor
  · intro h
    by_contra! hx
    exact (not_lt_of_ge h) (mul_pos hx hy)
  · exact fun h => mul_nonpos_of_nonpos_of_nonneg h hy.le

private theorem probe_sign (p : Stream) {θ t : ℝ} (ht : p.Root θ t) {v : ℝ} (hv : 0 < v) :
    (0 ≤ p.residual θ v ↔ t ≤ v) ∧ (p.residual θ v ≤ 0 ↔ v ≤ t) := by
  have hp : 0 < p.b θ + p.m * t + p.m * v + p.d / (t * v) := by
    exact add_pos (add_pos ht.2.1 (mul_pos p.m_pos hv)) (div_pos p.d_pos (mul_pos ht.1 hv))
  rw [show p.residual θ v = _ from p.probe ht hv]
  exact ⟨(mul_nonneg_iff_of_pos_right hp).trans sub_nonneg,
    (nonpos_product hp).trans sub_nonpos⟩

private theorem root_antitone (p : Stream) {θ φ t v : ℝ} (ht : p.Root θ t) (hv : p.Root φ v)
    (h : θ ≤ φ) : v ≤ t := by
  apply ((p.probe_sign ht hv.1).2).1
  have k := p.residual_shift θ φ v
  have hvz : p.residual φ v = 0 := hv.2.2
  rw [hvz, sub_zero] at k
  rw [k]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (mul_pos (by linarith [hv.1]) p.H_pos).le

private abbrev K (p : Stream) := p.r₁ + p.r₂ - p.H - p.m - p.d

private theorem mass_eq (p : Stream) {θ t : ℝ} (h : p.Root θ t) :
    p.c * p.biomass θ = p.K + p.m * t + p.d / t := by
  rw [biomass, p.density_spec h]; dsimp only [Prod.fst, Prod.snd, K]
  have he := h.2.2
  dsimp only [a, b] at *
  linear_combination (norm := skip) he
  field_simp [h.1.ne', p.c_pos.ne']
  ring

private theorem mass_difference (p : Stream) {θ φ t v : ℝ} (ht : p.Root θ t) (hv : p.Root φ v) :
    (p.biomass θ - p.biomass φ) * (p.c * t * v) = (t - v) * (p.m * t * v - p.d) := by
  linear_combination (norm := skip) t * v * (p.mass_eq ht - p.mass_eq hv)
  field_simp [ht.1.ne', hv.1.ne']
  ring

private theorem corner (p : Stream) {θ t u v : ℝ} (hθ : θ ∈ Icc 0 1)
    (h : p.Root θ t) (h₀ : p.Root 0 u) (h₁ : p.Root 1 v) :
    p.biomass θ ≤ p.biomass 0 ∨ p.biomass θ ≤ p.biomass 1 := by
  have hl := p.root_antitone h h₁ hθ.2
  have hu := p.root_antitone h₀ h hθ.1
  by_cases hprod : p.m * t * v ≤ p.d
  · right
    have hd := p.mass_difference h h₁
    exact sub_nonpos.mp ((nonpos_product (mul_pos (mul_pos p.c_pos h.1) h₁.1)).mp
      (hd ▸ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (sub_nonpos.mpr hprod)))
  · left
    have hp : p.d ≤ p.m * t * u := (lt_of_not_ge hprod).le.trans
      (mul_le_mul_of_nonneg_left (hl.trans hu) (mul_pos p.m_pos h.1).le)
    have hd := p.mass_difference h h₀
    exact sub_nonpos.mp ((nonpos_product (mul_pos (mul_pos p.c_pos h.1) h₀.1)).mp
      (hd ▸ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr hp)))

/-- For positive dispersal, drift, common competition and budget and weighted persistence
`H(d+q) < d r₁+(d+q)r₂`, at least one endpoint maximizes biomass over all feasible splits,
even when the two intrinsic growth rates differ.
Sources: Nguyen et al. (2026), §3.1, Theorem 3.5. -/
theorem biomass_endpoint_maximum (p : Stream)
    (hp : p.H * (p.d + p.q) < p.d * p.r₁ + (p.d + p.q) * p.r₂) :
    IsMaxOn p.biomass (Icc 0 1) 0 ∨ IsMaxOn p.biomass (Icc 0 1) 1 := by
  have root {k : ℝ} (hk : k ∈ Icc 0 1) := p.ratio_spec (p.feasible hk hp)
  have bound {k : ℝ} (hk : k ∈ Icc 0 1) := p.corner hk (root hk)
    (root (left_mem_Icc.mpr zero_le_one)) (root (right_mem_Icc.mpr zero_le_one))
  rcases le_total (p.biomass 0) (p.biomass 1) with h | h
  · exact .inr fun _ hk => (bound hk).elim (·.trans h) id
  · exact .inl fun _ hk => (bound hk).elim id (·.trans h)

private theorem reflected_residual (p : Stream) {v : ℝ} (h : p.Root 1 v) (hr : p.r₂ = p.r₁) :
    p.residual 0 (p.d / (p.m * v)) * (p.m * (1 + v)) =
      -p.q * (2 * p.r₁ - p.H - 2 * (p.m + p.d)) := by
  have he := h.2.2
  dsimp only [residual, a, b] at *
  rw [hr] at he ⊢
  linear_combination (norm := skip) -((p.d + p.m * v) / v) * he
  field_simp [p.m_pos.ne', p.d_pos.ne', h.1.ne']
  ring

/-- For positive dispersal, downstream drift, competition and harvest budget, equal patch growth
rates `r₁ = r₂ = r`, and persistence `H(d+q) ≤ (2d+q)r`, every split in `[0,1]` is dominated in
biomass by downstream-only harvest above `r = 2d+q+H/2`, and by upstream-only harvest below it.
At equality both endpoints attain the same maximum.
Sources: Nguyen et al. (2026), §3.2, Theorem 3.6 (Theorem 3.5 in arXiv:2602.05071v1). -/
theorem biomass_maximizing_allocation (p : Stream) (hr : p.r₂ = p.r₁)
    (hp : p.H * (p.d + p.q) ≤ (2 * p.d + p.q) * p.r₁) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    (2 * p.d + p.q + p.H / 2 < p.r₁ → p.biomass θ ≤ p.biomass 0) ∧
    (p.r₁ < 2 * p.d + p.q + p.H / 2 → p.biomass θ ≤ p.biomass 1) ∧
    (p.r₁ = 2 * p.d + p.q + p.H / 2 → p.biomass θ ≤ p.biomass 0 ∧
      p.biomass 0 = p.biomass 1) := by
  have feasible' {k : ℝ} (hk : k ∈ Icc 0 1) : ∃ t, p.Root k t := by
    apply p.exists_root
    rcases hk.1.eq_or_lt with he | he
    · subst k
      have hpos : 0 < p.r₁ := by
        by_contra! hnon
        have hm : 0 < 2 * p.d + p.q := by linarith [p.d_pos, p.q_pos]
        linarith [mul_pos p.H_pos p.m_pos, mul_nonpos_of_nonneg_of_nonpos hm.le hnon]
      right; dsimp only [a, b, m]; rw [hr]; constructor <;> linarith
    · left; dsimp only [a, b, m]; rw [hr]
      linarith [mul_pos (mul_pos he p.H_pos) p.q_pos]
  obtain ⟨u, h₀⟩ := feasible' (left_mem_Icc.mpr zero_le_one)
  obtain ⟨v, h₁⟩ := feasible' (right_mem_Icc.mpr zero_le_one)
  obtain ⟨t, ht⟩ := feasible' hθ
  have hc := p.corner hθ ht h₀ h₁
  have huv := p.root_antitone h₀ h₁ zero_le_one
  have hs := p.probe_sign h₀ (div_pos p.d_pos (mul_pos p.m_pos h₁.1))
  have href := p.reflected_residual h₁ hr
  have hm : 0 < p.m * (1 + v) := mul_pos p.m_pos (by linarith [h₁.1])
  have hmv := mul_pos p.m_pos h₁.1
  have hcuv := mul_pos (mul_pos p.c_pos h₀.1) h₁.1
  have diff := p.mass_difference h₀ h₁
  have hi (hh : 2 * p.d + p.q + p.H / 2 ≤ p.r₁) : p.biomass 1 ≤ p.biomass 0 := by
    have hsign : 0 ≤ 2 * p.r₁ - p.H - 2 * (p.m + p.d) := by dsimp only [m]; linarith
    have hres := (nonpos_product hm).mp
      (href ▸ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.q_pos.le) hsign)
    have hprod := (div_le_iff₀ hmv).mp (hs.2.mp hres)
    apply sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hcuv).mp ?_)
    rw [diff]; exact mul_nonneg (sub_nonneg.mpr huv) (by linarith)
  have lo (hh : p.r₁ ≤ 2 * p.d + p.q + p.H / 2) : p.biomass 0 ≤ p.biomass 1 := by
    have hsign : 2 * p.r₁ - p.H - 2 * (p.m + p.d) ≤ 0 := by dsimp only [m]; linarith
    have hres := (mul_nonneg_iff_of_pos_right hm).mp
      (href ▸ mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr p.q_pos.le) hsign)
    have hprod := (le_div_iff₀ hmv).mp (hs.1.mp hres)
    apply sub_nonpos.mp ((nonpos_product hcuv).mp ?_)
    rw [diff]; exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv) (by linarith)
  exact ⟨fun hh => hc.elim id (·.trans (hi hh.le)), fun hh => hc.elim (·.trans (lo hh.le)) id,
    fun hh => ⟨hc.elim id (·.trans (hi hh.ge)), le_antisymm (lo hh.le) (hi hh.ge)⟩⟩

private abbrev slopeDen (p : Stream) (θ t : ℝ) := p.b θ + p.m * t + p.m * t + p.d / t ^ 2
private abbrev changeRate (p : Stream) (θ t : ℝ) := -((1 + t) * p.H) / p.slopeDen θ t

private theorem slopeDen_pos (p : Stream) {θ t : ℝ} (h : p.Root θ t) : 0 < p.slopeDen θ t :=
  add_pos (add_pos h.2.1 (mul_pos p.m_pos h.1)) (div_pos p.d_pos (sq_pos_of_pos h.1))

private theorem local_ratio (p : Stream) {θ t : ℝ} (h : p.Root θ t) :
    HasDerivAt p.ratio (p.changeRate θ t) θ ∧ ∀ᶠ s in 𝓝 θ, p.Root s (p.ratio s) := by
  let f (v : ℝ) := θ - p.residual θ v / ((1 + v) * p.H)
  have hh := p.H_pos
  have h1 : 0 < 1 + t := by linarith [h.1]
  have hden := p.slopeDen_pos h
  have hz : p.residual θ t = 0 := h.2.2
  have hft : f t = θ := by simp [f, hz]
  have hi := hasStrictDerivAt_id t
  have co (z : ℝ) := hasStrictDerivAt_const t z
  have hd : HasStrictDerivAt (p.residual θ) (p.slopeDen θ t) t := by
    have hmul := hi.mul ((co (p.b θ)).add ((co p.m).mul hi))
    have hsub := hmul.sub (co (p.a θ))
    apply (hsub.sub ((co p.d).div hi h.1.ne')).congr_deriv
    simp only [id_eq, slopeDen, Pi.add_apply, Pi.mul_apply]; ring
  have hf : HasStrictDerivAt f (-(p.slopeDen θ t) / ((1 + t) * p.H)) t := by
    apply ((co θ).sub (hd.div (((co 1).add hi).mul (co p.H)) (mul_pos h1 hh).ne')).congr_deriv
    change 0 - (_ * ((1 + t) * p.H) - p.residual θ t * _) / ((1 + t) * p.H) ^ 2 = _
    rw [hz]; field_simp [h1.ne', hh.ne']; ring
  have hn := (div_neg_of_neg_of_pos (neg_neg_of_pos hden) (mul_pos h1 hh)).ne
  have hpos : ∀ᶠ v in 𝓝 t, 0 < p.b (f v) + p.m * v := by
    have ca : ContinuousAt (fun v => p.b (f v) + p.m * v) t := by
      have := hf.hasDerivAt.continuousAt; dsimp only [b]; fun_prop
    apply ca.tendsto.eventually_const_lt
    simpa only [hft] using h.2.1
  have hev : ∀ᶠ v in 𝓝 t, p.Root (f v) v := by
    filter_upwards [lt_mem_nhds h.1, hpos] with v hv hb
    refine ⟨hv, hb, ?_⟩
    have hp : 0 < 1 + v := by linarith
    have he := p.residual_shift (f v) θ v
    change p.residual (f v) v = 0
    calc
      _ = p.residual θ v + (f v - θ) * ((1 + v) * p.H) := by linarith
      _ = 0 := by dsimp only [f]; field_simp [hp.ne', hh.ne']; ring
  have hinv := hf.to_local_left_inverse hn (hev.mono fun _ hv => p.ratio_of_root hv)
  rw [hft] at hinv
  refine ⟨hinv.hasDerivAt.congr_deriv (by dsimp only [changeRate]; field_simp), ?_⟩
  rw [← hft, ← hf.map_nhds_eq hn, eventually_map]
  exact hev.mono fun _ hv => (p.ratio_of_root hv).symm ▸ hv

private theorem biomass_deriv (p : Stream) {θ t : ℝ} (h : p.Root θ t) :
    HasDerivAt p.biomass ((p.m - p.d / t ^ 2) * p.changeRate θ t / p.c) θ := by
  obtain ⟨hd, hev⟩ := p.local_ratio h
  have hev' : p.biomass =ᶠ[𝓝 θ] fun s => (p.K + p.m * p.ratio s + p.d / p.ratio s) / p.c := by
    filter_upwards [hev] with s hs
    apply (eq_div_iff p.c_pos.ne').2
    rw [mul_comm]; exact p.mass_eq hs
  have co (z : ℝ) := hasDerivAt_const θ z
  apply HasDerivAt.congr_of_eventuallyEq _ hev'
  apply ((((co p.K).add ((co p.m).mul hd)).add ((co p.d).div hd
    (p.ratio_of_root h ▸ h.1.ne'))).div_const p.c).congr_deriv
  rw [p.ratio_of_root h]; ring

private abbrev sRatio (p : Stream) := Real.sqrt p.d / Real.sqrt p.m

private theorem sRatio_pos (p : Stream) : 0 < p.sRatio :=
  div_pos (Real.sqrt_pos.2 p.d_pos) (Real.sqrt_pos.2 p.m_pos)

private theorem sRatio_lt (p : Stream) : p.sRatio < 1 := by
  apply (div_lt_one (Real.sqrt_pos.2 p.m_pos)).2
  exact Real.sqrt_lt_sqrt p.d_pos.le (lt_add_of_pos_right _ p.q_pos)

private theorem sRatio_sq (p : Stream) : p.m * p.sRatio ^ 2 = p.d := by
  dsimp only [sRatio]; rw [div_pow, Real.sq_sqrt p.d_pos.le, Real.sq_sqrt p.m_pos.le]
  field_simp [p.m_pos.ne']

/-- The upper growth threshold is `2d+q+H√(d+q)/(√(d+q)-√d)` for positive `d`, `q` and `H`.
Sources: Nguyen et al. (2026), Theorem 3.5(a). -/
noncomputable def upperGrowth (p : Stream) : ℝ :=
  2 * p.d + p.q + Real.sqrt (p.d + p.q) / (Real.sqrt (p.d + p.q) - Real.sqrt p.d) * p.H

/-- The lower growth threshold is `2d+q-H√d/(√(d+q)-√d)` for positive `d`, `q` and `H`.
Sources: Nguyen et al. (2026), Theorem 3.5(b). -/
noncomputable def lowerGrowth (p : Stream) : ℝ :=
  2 * p.d + p.q - Real.sqrt p.d / (Real.sqrt (p.d + p.q) - Real.sqrt p.d) * p.H

/-- For positive dispersal and drift the effective growth is the weighted difference
`(r₁√(d+q)-r₂√d)/(√(d+q)-√d)`, equal to the common growth when `r₁ = r₂`.
Sources: Nguyen et al. (2026), Theorem 3.5 and Corollary 3.7. -/
noncomputable def effectiveGrowth (p : Stream) : ℝ :=
  (p.r₁ * Real.sqrt (p.d + p.q) - p.r₂ * Real.sqrt p.d) /
    (Real.sqrt (p.d + p.q) - Real.sqrt p.d)

private theorem sqrt_diff_pos (p : Stream) : 0 < Real.sqrt p.m - Real.sqrt p.d :=
  sub_pos.mpr (Real.sqrt_lt_sqrt p.d_pos.le (lt_add_of_pos_right _ p.q_pos))

/-- If the two intrinsic growth rates coincide, their effective growth is the common rate.
Sources: Nguyen et al. (2026), Corollary 3.7. -/
theorem effectiveGrowth_eq (p : Stream) (hr : p.r₂ = p.r₁) : p.effectiveGrowth = p.r₁ := by
  unfold effectiveGrowth; rw [hr]; apply (div_eq_iff p.sqrt_diff_pos.ne').2; ring

private theorem threshold_endpoint (p : Stream) :
    p.residual 0 p.sRatio = (1 - p.sRatio) * (p.lowerGrowth - p.effectiveGrowth) ∧
    p.residual 1 p.sRatio = (1 - p.sRatio) * (p.upperGrowth - p.effectiveGrowth) := by
  have hs := p.sRatio_sq
  have hs' := p.sRatio_pos
  have hr := Real.sqrt_pos.2 p.m_pos
  have he : p.d / p.sRatio = p.m * p.sRatio := by
    apply (div_eq_iff hs'.ne').2; linarith only [hs]
  have formula (k : ℝ) : p.residual k p.sRatio =
      (1 - p.sRatio) * (p.m + p.d) + k * p.H - p.sRatio * (1 - k) * p.H -
      (p.r₁ - p.sRatio * p.r₂) := by
    dsimp only [residual, a, b]; rw [he]; nlinarith only [hs]
  rw [formula, formula]
  have hdiff := p.sqrt_diff_pos
  dsimp only [sRatio, upperGrowth, lowerGrowth, effectiveGrowth, m] at *
  constructor <;> field_simp [hr.ne', hdiff.ne'] <;> ring

private theorem deriv_sign (p : Stream) {θ t : ℝ} (h : p.Root θ t) :
    (0 < deriv p.biomass θ ↔ 0 < p.residual θ p.sRatio) ∧
    (deriv p.biomass θ < 0 ↔ p.residual θ p.sRatio < 0) := by
  have hs := p.sRatio_pos
  have hrate : p.changeRate θ t < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by linarith [h.1]) p.H_pos)) (p.slopeDen_pos h)
  have hp : 0 < p.b θ + p.m * t + p.m * p.sRatio + p.d / (t * p.sRatio) :=
    add_pos (add_pos h.2.1 (mul_pos p.m_pos hs)) (div_pos p.d_pos (mul_pos h.1 hs))
  rw [(p.biomass_deriv h).deriv, show p.residual θ p.sRatio = _ from p.probe h hs]
  have hfac : (p.m - p.d / t ^ 2) * t ^ 2 = (t - p.sRatio) * (p.m * (t + p.sRatio)) := by
    field_simp [h.1.ne']; nlinarith only [p.sRatio_sq]
  have ht2 := sq_pos_of_pos h.1
  have hfac' := mul_pos p.m_pos (add_pos h.1 hs)
  rcases lt_trichotomy t p.sRatio with hh | hh | hh
  · have hk := mul_neg_of_neg_of_pos (sub_neg.mpr hh) hfac'
    rw [← hfac] at hk
    have hneg : p.m - p.d / t ^ 2 < 0 := by
      by_contra! hnon
      exact hk.not_ge (mul_nonneg hnon ht2.le)
    have hp' := div_pos (mul_pos_of_neg_of_neg hneg hrate) p.c_pos
    have hq' := mul_pos (sub_pos.mpr hh) hp
    simp [hp', hq', hp'.not_gt, hq'.not_gt]
  · subst t; have hz : p.m - p.d / p.sRatio ^ 2 = 0 := by
      apply sub_eq_zero.mpr; apply (eq_div_iff ht2.ne').2; exact p.sRatio_sq
    simp [hz]
  · have hk := mul_pos (sub_pos.mpr hh) hfac'
    rw [← hfac] at hk
    have hpos : 0 < p.m - p.d / t ^ 2 := (mul_pos_iff_of_pos_right ht2).mp hk
    have hn := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos hrate) p.c_pos
    have hn' := mul_neg_of_neg_of_pos (sub_neg.mpr hh) hp
    simp [hn, hn', hn.not_gt, hn'.not_gt]

private theorem residual_strictMono (p : Stream) : StrictMono (fun k => p.residual k p.sRatio) := by
  intro u v huv
  have hh := p.residual_shift v u p.sRatio
  have hprod := mul_pos (sub_pos.mpr huv)
    (mul_pos (show 0 < 1 + p.sRatio by linarith [p.sRatio_pos]) p.H_pos)
  linarith

private theorem above (p : Stream) {θ : ℝ} (hθ : θ ≤ 1) (hr : p.upperGrowth < p.effectiveGrowth) :
    p.residual θ p.sRatio < 0 := by
  apply (p.residual_strictMono.monotone hθ).trans_lt
  rw [p.threshold_endpoint.2]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr p.sRatio_lt) (sub_neg.mpr hr)

/-- Under positive dispersal, drift, common competition and budget, and weighted persistence
`H(d+q) < d r₁ + (d+q)r₂`, total biomass on `[0,1]` is strictly decreasing above the upper
threshold in effective growth and strictly increasing below the lower threshold. Between the
two thresholds inclusively, exactly one split has derivative zero, and it minimizes biomass.
This includes critical points at either endpoint. For equal growth use `effectiveGrowth_eq`.
Sources: Nguyen et al. (2026), §3, Theorem 3.5 and Corollary 3.7. -/
theorem biomass_shape (p : Stream) (hp : p.H * (p.d + p.q) < p.d * p.r₁ + (p.d + p.q) * p.r₂) :
    (p.upperGrowth < p.effectiveGrowth → StrictAntiOn p.biomass (Icc 0 1)) ∧
    (p.effectiveGrowth < p.lowerGrowth → StrictMonoOn p.biomass (Icc 0 1)) ∧
    (p.effectiveGrowth ∈ Icc p.lowerGrowth p.upperGrowth →
      ∃ k ∈ Icc 0 1, IsMinOn p.biomass (Icc 0 1) k ∧
        ∀ θ ∈ Icc 0 1, deriv p.biomass θ = 0 ↔ θ = k) := by
  have roots {k : ℝ} (hk : k ∈ Icc 0 1) := p.ratio_spec (p.feasible hk hp)
  have cont : ContinuousOn p.biomass (Icc 0 1) :=
    fun _ hk => (p.biomass_deriv (roots hk)).continuousAt.continuousWithinAt
  refine ⟨fun hr => strictAntiOn_of_deriv_neg (convex_Icc 0 1) cont ?_,
    fun hr => strictMonoOn_of_deriv_pos (convex_Icc 0 1) cont ?_, ?_⟩
  · intro k hk
    have hk' := interior_subset hk
    exact (p.deriv_sign (roots hk')).2.mpr (p.above hk'.2 hr)
  · intro k hk
    have hk' := interior_subset hk
    apply (p.deriv_sign (roots hk')).1.mpr
    apply lt_of_lt_of_le _ (p.residual_strictMono.monotone hk'.1)
    rw [p.threshold_endpoint.1]; exact mul_pos (sub_pos.mpr p.sRatio_lt) (sub_pos.mpr hr)
  · intro hr
    have he : Continuous (fun k => p.residual k p.sRatio) := by
      dsimp only [residual, a, b]; fun_prop
    have hlow := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr p.sRatio_lt.le)
      (sub_nonpos.mpr hr.1)
    have hupp := mul_nonneg (sub_nonneg.mpr p.sRatio_lt.le) (sub_nonneg.mpr hr.2)
    obtain ⟨k, hk, hz⟩ := intermediate_value_Icc zero_le_one he.continuousOn
      (show (0 : ℝ) ∈ Icc (p.residual 0 p.sRatio) (p.residual 1 p.sRatio) by
        rw [p.threshold_endpoint.1, p.threshold_endpoint.2]; exact ⟨hlow, hupp⟩)
    have hs := p.probe_sign (roots hk) p.sRatio_pos
    have heq := le_antisymm (hs.1.mp hz.ge) (hs.2.mp hz.le)
    have hsrt : p.Root k p.sRatio := heq ▸ roots hk
    refine ⟨k, hk, ?_, ?_⟩
    · intro θ hθ
      have ht := roots hθ
      have hd := p.mass_difference ht hsrt
      have hfac : (p.ratio θ - p.sRatio) * (p.m * p.ratio θ * p.sRatio - p.d) =
          (p.m * p.sRatio) * (p.ratio θ - p.sRatio) ^ 2 := by
        linear_combination (p.ratio θ - p.sRatio) * p.sRatio_sq
      rw [hfac] at hd
      apply sub_nonneg.mp ((mul_nonneg_iff_of_pos_right
        (mul_pos (mul_pos p.c_pos ht.1) hsrt.1)).mp ?_)
      rw [hd]; exact mul_nonneg (mul_pos p.m_pos hsrt.1).le (sq_nonneg _)
    · intro θ hθ
      have hh := p.deriv_sign (roots hθ)
      constructor
      · intro hd
        apply p.residual_strictMono.injective
        rw [hz]; rcases lt_trichotomy (p.residual θ p.sRatio) 0 with h | h | h
        · exact False.elim ((hh.2.mpr h).ne hd)
        · exact h
        · exact False.elim ((hh.1.mpr h).ne' hd)
      · rintro rfl
        rcases lt_trichotomy (deriv p.biomass θ) 0 with h | h | h
        · exact False.elim ((hh.2.mp h).ne hz)
        · exact h
        · exact False.elim ((hh.1.mp h).ne' hz)

private abbrev harvestFactor (θ t : ℝ) := θ * t + (1 - θ)

private abbrev yieldRate (p : Stream) (θ t : ℝ) := p.H / p.c *
  ((t - 1 + θ * p.changeRate θ t) * (p.b θ + p.m * t) +
    harvestFactor θ t * (p.H + p.m * p.changeRate θ t))

private theorem yield_deriv (p : Stream) {θ t : ℝ} (h : p.Root θ t) :
    HasDerivAt p.harvestYield (p.yieldRate θ t) θ := by
  obtain ⟨hd, hev⟩ := p.local_ratio h
  have hc : p.harvestYield =ᶠ[𝓝 θ] fun s => p.H / p.c * harvestFactor s (p.ratio s) *
      (p.b s + p.m * p.ratio s) := by
    filter_upwards [hev] with s hs
    rw [harvestYield, p.density_spec hs]; dsimp only [Prod.fst, Prod.snd, harvestFactor]; ring
  have co (z : ℝ) := hasDerivAt_const θ z
  have hi := hasDerivAt_id θ
  have hf := (hi.mul hd).add ((co 1).sub hi)
  have hb := ((co p.r₂).sub (((co 1).sub hi).mul (co p.H))).sub (co p.d)
  apply HasDerivAt.congr_of_eventuallyEq _ hc
  apply ((((co (p.H / p.c)).mul hf).mul (hb.add ((co p.m).mul hd)))).congr_deriv
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq, p.ratio_of_root h, yieldRate,
    harvestFactor, b]; ring

private theorem yield_identity (p : Stream) {θ t : ℝ} (h : p.Root θ t) (hr : p.r₂ = p.r₁) :
    let B := p.b θ + p.m * t
    let D := p.slopeDen θ t
    let Z := p.m - p.d / t ^ 2
    let L := harvestFactor θ t
    p.yieldRate θ t * (p.c * D / p.H) = (p.H * (1 - 2 * θ) - p.q) * D +
      p.H * (1 - 2 * θ) * B - Z * (t * D + p.H * L) := by
  let B := p.b θ + p.m * t
  let D := p.slopeDen θ t
  let Z := p.m - p.d / t ^ 2
  let L := harvestFactor θ t
  have hc := p.c_pos
  have hh := p.H_pos
  have hD := p.slopeDen_pos h
  have hbalance : (t - 1) * B = p.H * (1 - 2 * θ) - p.q - t * Z := by
    have he := h.2.2
    dsimp only [B, Z, b, a, m] at *
    rw [hr] at he ⊢
    linear_combination (norm := skip) he
    field_simp [h.1.ne']; ring
  have alg (a b z den rate c H q k v : ℝ) (hc : c ≠ 0) (hh : H ≠ 0)
      (he : (v - 1) * b = H * (1 - 2 * k) - q - v * z)
      (hs : den + z = b + a * (1 + v)) (hd : rate * den = -((1 + v) * H)) :
      H / c * ((v - 1 + k * rate) * b + harvestFactor k v * (H + a * rate)) *
        (c * den / H) = (H * (1 - 2 * k) - q) * den + H * (1 - 2 * k) * b -
        z * (v * den + H * harvestFactor k v) := by
    dsimp only [harvestFactor]
    linear_combination (norm := skip) den * he + (k * b + (k * v + (1 - k)) * a) * hd +
      H * (k * v + (1 - k)) * hs
    field_simp [hc, hh]; ring
  apply alg p.m B Z D (p.changeRate θ t) p.c p.H p.q θ t hc.ne' hh.ne' hbalance
  · dsimp only [D, B, Z, slopeDen]; ring
  · exact div_mul_cancel₀ _ hD.ne'

private theorem yield_negative (p : Stream) {θ t : ℝ} (h : p.Root θ t) (hθ : θ ∈ Icc 0 1)
    (hr : p.r₂ = p.r₁) (hg : p.upperGrowth < p.r₁) (hcond : 2 * p.H ≤ p.q ∨ 1 / 2 ≤ θ) :
    deriv p.harvestYield θ < 0 := by
  let B := p.b θ + p.m * t
  let D := p.slopeDen θ t
  let Z := p.m - p.d / t ^ 2
  let L := harvestFactor θ t
  have hD : 0 < D := p.slopeDen_pos h
  have hB : 0 < B := h.2.1
  have hBD : B ≤ D := by
    dsimp only [B, D, slopeDen]
    linarith [mul_pos p.m_pos h.1, div_pos p.d_pos (sq_pos_of_pos h.1)]
  have hh := p.H_pos
  have hc := p.c_pos
  have hmneg := (p.deriv_sign h).2.mpr (p.above hθ.2 ((p.effectiveGrowth_eq hr).symm ▸ hg))
  rw [(p.biomass_deriv h).deriv] at hmneg
  have hZ : 0 < Z := by
    by_contra! hZ
    have hrate : p.changeRate θ t ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_pos (by linarith [h.1]) hh).le) hD.le
    exact hmneg.not_ge (div_nonneg (mul_nonneg_of_nonpos_of_nonpos hZ hrate) hc.le)
  have hL : 0 ≤ L := add_nonneg (mul_nonneg hθ.1 h.1.le) (sub_nonneg.mpr hθ.2)
  have hscaled := p.yield_identity h hr
  have hcost : 0 ≤ 2 * θ * p.H := mul_nonneg (by linarith [hθ.1]) hh.le
  have hbase : (p.H * (1 - 2 * θ) - p.q) * D + p.H * (1 - 2 * θ) * B ≤ 0 := by
    rcases hcond with hq | hk
    · have hfirst : p.H * (1 - 2 * θ) - p.q ≤ -p.H := by linarith
      have hsecond : p.H * (1 - 2 * θ) ≤ p.H := by linarith
      linarith [mul_le_mul_of_nonneg_right hfirst hD.le,
        mul_le_mul_of_nonneg_right hsecond hB.le, mul_le_mul_of_nonneg_left hBD hh.le]
    · have hs : p.H * (1 - 2 * θ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le (by linarith)
      exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith [p.q_pos]) hD.le)
        (mul_nonpos_of_nonpos_of_nonneg hs hB.le)
  have hpen := mul_pos hZ (add_pos_of_pos_of_nonneg (mul_pos h.1 hD) (mul_nonneg hh.le hL))
  rw [(p.yield_deriv h).deriv]
  by_contra! hn
  linarith [mul_nonneg hn (div_pos (mul_pos hc hD) hh).le]

/-- With positive dispersal, drift, common competition and budget, equal intrinsic growth rates
strictly above the upper biomass threshold, every yield maximizer has
upstream share below one half, and such a maximizer exists. If drift is at least twice the
budget, the downstream-only allocation maximizes both yield and biomass on `[0,1]`.
Sources: Nguyen et al. (2026), §3.3, Theorem 3.12 and Corollary 3.13(a). -/
theorem yield_maximizing_allocation (p : Stream) (hr : p.r₂ = p.r₁) (hg : p.upperGrowth < p.r₁)
    : (∃ k ∈ Icc 0 1, IsMaxOn p.harvestYield (Icc 0 1) k) ∧
    (∀ k ∈ Icc 0 1, IsMaxOn p.harvestYield (Icc 0 1) k → k < 1 / 2) ∧
    (2 * p.H ≤ p.q → IsMaxOn p.harvestYield (Icc 0 1) 0 ∧ IsMaxOn p.biomass (Icc 0 1) 0) := by
  have hgt : p.H < p.r₁ := by
    have hh : 1 < Real.sqrt p.m / (Real.sqrt p.m - Real.sqrt p.d) :=
      (one_lt_div p.sqrt_diff_pos).2 (by linarith [Real.sqrt_pos.2 p.d_pos])
    unfold upperGrowth at hg
    linarith [mul_lt_mul_of_pos_right hh p.H_pos, p.d_pos, p.q_pos]
  have hp : p.H * p.m < p.d * p.r₁ + p.m * p.r₂ := by
    rw [hr]; linarith [mul_pos p.d_pos (p.H_pos.trans hgt), mul_lt_mul_of_pos_left hgt p.m_pos]
  have roots {k : ℝ} (hk : k ∈ Icc 0 1) := p.ratio_spec (p.feasible hk hp)
  have cont : ContinuousOn p.harvestYield (Icc 0 1) :=
    fun _ hk => (p.yield_deriv (roots hk)).continuousAt.continuousWithinAt
  have half : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have sub : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left half.1
  refine ⟨isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ cont, ?_, ?_⟩
  · intro k hk hmax
    by_contra! hn
    have ha : StrictAntiOn p.harvestYield (Icc (1 / 2) 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) (cont.mono sub) fun s hs =>
        p.yield_negative (roots (sub (interior_subset hs))) (sub (interior_subset hs)) hr hg
          (Or.inr (interior_subset hs).1)
    rcases hn.eq_or_lt with he | he
    · subst k
      have hz := (hmax.isLocalMax (Icc_mem_nhds (by norm_num) (by norm_num))).deriv_eq_zero
      exact (p.yield_negative (roots half) half hr hg (Or.inr le_rfl)).ne hz
    · exact (ha ⟨le_rfl, half.2⟩ ⟨hn, hk.2⟩ he).not_ge (hmax half)
  · intro hq
    have ha : StrictAntiOn p.harvestYield (Icc 0 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) cont fun s hs =>
        p.yield_negative (roots (interior_subset hs)) (interior_subset hs) hr hg (.inl hq)
    have hb := (p.biomass_shape hp).1 ((p.effectiveGrowth_eq hr).symm ▸ hg)
    exact ⟨fun k hk => ha.antitoneOn (left_mem_Icc.mpr zero_le_one) hk hk.1,
      fun k hk => hb.antitoneOn (left_mem_Icc.mpr zero_le_one) hk hk.1⟩

/-- Under positive dispersal, drift, common competition and budget, equal growth rates below the
lower biomass threshold and weighted persistence, any yield maximizer on `[0,1]` has upstream
share strictly greater than `1/2-q/(2H)`; a maximizing allocation exists.
Sources: Nguyen et al. (2026), §3.3, Corollary 3.13(b). -/
theorem low_growth_yield_allocation (p : Stream) (hr : p.r₂ = p.r₁) (hg : p.r₁ < p.lowerGrowth)
    (hp : p.H * (p.d + p.q) < p.d * p.r₁ + (p.d + p.q) * p.r₂) :
    (∃ k ∈ Icc 0 1, IsMaxOn p.harvestYield (Icc 0 1) k) ∧
    ∀ k ∈ Icc 0 1, IsMaxOn p.harvestYield (Icc 0 1) k → 1 / 2 - p.q / (2 * p.H) < k := by
  have roots {k : ℝ} (hk : k ∈ Icc 0 1) := p.ratio_spec (p.feasible hk hp)
  have cont : ContinuousOn p.harvestYield (Icc 0 1) :=
    fun _ hk => (p.yield_deriv (roots hk)).continuousAt.continuousWithinAt
  refine ⟨isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ cont, ?_⟩
  intro k hk hmax
  by_contra! hn
  have hh := p.H_pos
  have hc := p.c_pos
  have htwo : 0 < 2 * p.H := by positivity
  have hq : p.q ≤ p.H * (1 - 2 * k) := by
    have := (div_le_iff₀ htwo).mp (show p.q / (2 * p.H) ≤ 1 / 2 - k by linarith)
    linarith
  let t := p.ratio k
  have h : p.Root k t := roots hk
  have hD := p.slopeDen_pos h
  have hres : 0 < p.residual k p.sRatio := by
    apply lt_of_lt_of_le _ (p.residual_strictMono.monotone hk.1)
    rw [p.threshold_endpoint.1, p.effectiveGrowth_eq hr]
    exact mul_pos (sub_pos.mpr p.sRatio_lt) (sub_pos.mpr hg)
  have hd := (p.deriv_sign h).1.mpr hres
  rw [(p.biomass_deriv h).deriv] at hd
  have hZ : p.m - p.d / t ^ 2 < 0 := by
    by_contra! hz
    have hrate : p.changeRate k t ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_pos (by linarith [h.1]) hh).le) hD.le
    exact hd.not_ge (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz hrate) hc.le)
  have hL := add_nonneg (mul_nonneg hk.1 h.1.le) (sub_nonneg.mpr hk.2)
  have hpen := mul_neg_of_neg_of_pos hZ (add_pos_of_pos_of_nonneg (mul_pos h.1 hD)
    (mul_nonneg hh.le (show 0 ≤ harvestFactor k t from hL)))
  have hpos : 0 < p.yieldRate k t := by
    apply (mul_pos_iff_of_pos_right (div_pos (mul_pos hc hD) hh)).mp
    rw [p.yield_identity h hr]
    linarith [mul_nonneg (sub_nonneg.mpr hq) hD.le, mul_pos (p.q_pos.trans_le hq) h.2.1]
  have hlt : k < 1 := by linarith [div_pos p.q_pos htwo]
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp (p.yield_deriv h)).2
  have hneigh : ∀ᶠ s in 𝓝[>] k, s ∈ Ioo k 1 := Ioo_mem_nhdsGT hlt
  obtain ⟨s, hks, hsl⟩ := (hneigh.and (hs.eventually_const_lt hpos)).exists
  have hmax' := hmax (show s ∈ Icc 0 1 from ⟨hk.1.trans hks.1.le, hks.2.le⟩)
  rw [slope_def_field] at hsl
  exact hsl.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmax') (sub_nonneg.mpr hks.1.le))

private theorem relative_decay {z : Bool → ℝ → ℝ} {k w : Bool → ℝ}
    (hk : ∀ i, 0 < k i) (hw : ∀ i, 0 < w i) (hz₀ : ∀ i, 0 < z i 0)
    (hz : ∀ i t, 0 ≤ t → HasDerivAt (z i)
      (-k i * z i t * (z i t - 1) + w i * (z (!i) t - z i t)) t) :
    ∃ a > 0, ∀ t ≥ 0, ∀ i, |z i t - 1| ≤
      max |z false 0 - 1| |z true 0 - 1| * Real.exp (-(a * t)) := by
  let l := min 1 (min (z false 0) (z true 0)) / 2
  have hl : 0 < l := half_pos (lt_min zero_lt_one (lt_min (hz₀ false) (hz₀ true)))
  have hl₁ : l < 1 := by dsimp [l]; linarith [min_le_left (1 : ℝ) (min (z false 0) (z true 0))]
  have hli (i : Bool) : l < z i 0 := by
    have hl' : l < min 1 (min (z false 0) (z true 0)) := by dsimp [l] at *; linarith
    apply hl'.trans_le ((min_le_right _ _).trans ?_)
    cases i <;> first | exact min_le_left _ _ | exact min_le_right _ _
  let dz i t := -k i * z i t * (z i t - 1) + w i * (z (!i) t - z i t)
  have lower := MathlibExt.Analysis.ODE.BandBarrier.forall_lt_of_deriv_neg_at_max
    (F := fun i t => -(z i t)) (F' := fun i t => -(dz i t)) (v := -l)
    (fun i t ht => (hz i t ht).neg) (fun i => neg_lt_neg (hli i)) (by
      intro i t _ he hall
      have he' : z i t = l := neg_inj.mp he
      have hj : l ≤ z (!i) t := neg_le_neg_iff.mp (hall (!i))
      dsimp only [dz]; rw [he']; apply neg_lt_zero.mpr
      have hfirst := mul_pos (mul_pos (hk i) hl) (sub_pos.mpr hl₁)
      linarith [mul_nonneg (hw i).le (sub_nonneg.mpr hj)])
  let a := l * min (k false) (k true)
  have ha : 0 < a := mul_pos hl (lt_min (hk false) (hk true))
  have hak (i : Bool) (t : ℝ) (ht : 0 ≤ t) : a < k i * z i t := by
    have hm : min (k false) (k true) ≤ k i := by cases i <;> simp
    dsimp only [a]; rw [mul_comm l]
    exact (mul_le_mul_of_nonneg_right hm hl.le).trans_lt
      (mul_lt_mul_of_pos_left (neg_lt_neg_iff.mp (lower t ht i)) (hk i))
  let M := max |z false 0 - 1| |z true 0 - 1|
  have hM (i : Bool) : |z i 0 - 1| ≤ M := by cases i <;> simp [M]
  have upper (σ v : ℝ) (hσ : ∀ i, σ * (z i 0 - 1) ≤ M) (hv : M < v) :
      ∀ t ≥ 0, ∀ i, Real.exp (a * t) * (σ * (z i t - 1)) < v := by
    let F i t := Real.exp (a * t) * (σ * (z i t - 1))
    apply MathlibExt.Analysis.ODE.BandBarrier.forall_lt_of_deriv_neg_at_max (F := F)
      (F' := fun i t => (a - k i * z i t) * F i t + w i * (F (!i) t - F i t))
    · intro i t ht
      have hd := (((hasDerivAt_const t a).mul (hasDerivAt_id t)).exp).mul
        ((hasDerivAt_const t σ).mul ((hz i t ht).sub_const 1))
      apply hd.congr_deriv
      simp only [Pi.mul_apply, id_eq, F]; ring
    · intro i; simpa [F] using (hσ i).trans_lt hv
    · intro i t ht he hall
      have hv' : 0 < v := (le_trans (abs_nonneg _) (hM false)).trans_lt hv
      rw [he]; exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos (sub_neg.mpr (hak i t ht)) hv')
        (mul_nonpos_of_nonneg_of_nonpos (hw i).le (sub_nonpos.mpr (hall (!i))))
  refine ⟨a, ha, ?_⟩
  intro t ht i
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  by_contra! h
  obtain ⟨v, hv, hv'⟩ := exists_between h
  by_cases hs : 0 ≤ z i t - 1
  · have hu := upper 1 v (fun j => by simpa using (le_abs_self _).trans (hM j)) hv t ht i
    rw [abs_of_nonneg hs] at hv'
    exact hv'.not_ge (by simpa using hu.le)
  · have hu := upper (-1) v (fun j => by simpa using (neg_le_abs _).trans (hM j)) hv t ht i
    rw [abs_of_neg (lt_of_not_ge hs)] at hv'
    exact hv'.not_ge (by simpa using hu.le)

/-- A forward trajectory at split `θ` has both derivatives given by the two stream equations at
all times `t ≥ 0`: `x′ = x(r₁-θH-cx)-(d+q)x+dy` and `y′ = y(r₂-(1-θ)H-cy)+(d+q)x-dy`.
The functions are defined on the real line, with a differentiable extension
at the initial time; only their nonnegative-time values enter the conclusions.
Sources: Nguyen et al. (2026), §3, equation (3.2) with common competition coefficient. -/
def IsTrajectory (p : Stream) (θ : ℝ) (x y : ℝ → ℝ) : Prop := ∀ t ≥ 0,
  HasDerivAt x (x t * (p.r₁ - θ * p.H - p.c * x t) - (p.d + p.q) * x t + p.d * y t) t ∧
  HasDerivAt y (y t * (p.r₂ - (1 - θ) * p.H - p.c * y t) + (p.d + p.q) * x t - p.d * y t) t

/-- For positive dispersal, drift, common competition and budget, any real patch growth rates,
any split `0 ≤ θ ≤ 1` and nonnegative initial densities, there exists a forward trajectory on all
nonnegative times that starts at those densities and remains nonnegative.
Sources: Derived here for Nguyen et al. (2026), §3, equation (3.2), by an invariant rectangle. -/
theorem exists_trajectory (p : Stream)
    {θ x₀ y₀ : ℝ} (hθ : θ ∈ Icc 0 1) (hx : 0 ≤ x₀) (hy : 0 ≤ y₀) :
    ∃ x y : ℝ → ℝ, x 0 = x₀ ∧ y 0 = y₀ ∧ p.IsTrajectory θ x y ∧
      ∀ t ≥ 0, 0 ≤ x t ∧ 0 ≤ y t := by
  classical
  let B := max (max x₀ y₀) ((max p.r₁ p.r₂ + p.q) / p.c)
  have hB : 0 ≤ B := hx.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hcap : max p.r₁ p.r₂ + p.q ≤ B * p.c := (div_le_iff₀ p.c_pos).mp (le_max_right _ _)
  let a (i : Bool) := if i then p.b θ else p.a θ
  let w (i : Bool) := if i then p.m else p.d
  let F (u : Bool → ℝ) (i : Bool) := u i * (a i - p.c * u i) + w i * u (!i)
  have hw (i : Bool) : 0 < w i := by cases i <;> first | exact p.d_pos | exact p.m_pos
  have hsum (i : Bool) : a i + w i ≤ p.c * B := by
    cases i <;> simp [a, w, Stream.a, b, m] <;>
      linarith [le_max_left p.r₁ p.r₂, le_max_right p.r₁ p.r₂, p.q_pos,
        mul_nonneg hθ.1 p.H_pos.le, mul_nonneg (sub_nonneg.mpr hθ.2) p.H_pos.le]
  let lo : Bool → ℝ := fun _ => 0
  let hi : Bool → ℝ := fun _ => B
  let u₀ (i : Bool) := if i then y₀ else x₀
  have hF : ContDiff ℝ 1 F := contDiff_pi.mpr fun i => by dsimp [F]; fun_prop
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc lo hi)) hF.locallyLipschitz.locallyLipschitzOn
  have hin (u : Bool → ℝ) (hu : u ∈ Icc lo hi) (i : Bool) :
      (u i = lo i → 0 ≤ F u i) ∧ (u i = hi i → F u i ≤ 0) := by
    constructor
    · intro he; dsimp only [F]; rw [he]; simpa [lo] using mul_nonneg (hw i).le (hu.1 (!i))
    · intro he; change u i = B at he; dsimp only [F]; rw [he]
      have h := mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr (hsum i))
      linarith [mul_le_mul_of_nonneg_left (show u (!i) ≤ B from hu.2 (!i)) (hw i).le]
  have hu₀ : u₀ ∈ Icc lo hi := by
    constructor
    · intro i; cases i <;> assumption
    · intro i; cases i
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨u, hu, hb, hd⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc
    (fun _ => hB) hC hin 0 hu₀
  refine ⟨fun t => u t false, fun t => u t true, congrFun hu false, congrFun hu true, ?_,
    fun t ht => ⟨(hb t ht).1 false, (hb t ht).1 true⟩⟩
  intro t ht
  constructor
  · apply (hasDerivAt_pi.mp (hd t ht) false).congr_deriv
    simp [F, a, w, Stream.a, m]; ring
  · apply (hasDerivAt_pi.mp (hd t ht) true).congr_deriv
    simp [F, a, w, b, m]; ring

/-- Maximum absolute relative error of the upstream and downstream densities `x,y` from a pair
`u`, namely `max(|x/u₁-1|, |y/u₂-1|)`. A zero denominator uses real division by zero, equal to
zero; the stability theorem uses only positive reference densities.
Sources: Derived here for the equilibrium in Nguyen et al. (2026), Lemma 3.2. -/
noncomputable def relativeError (u : ℝ × ℝ) (x y : ℝ) : ℝ := max |x / u.1 - 1| |y / u.2 - 1|

/-- Under positive dispersal, drift, common competition and budget, weighted persistence
`H(d+q) < d r₁+(d+q)r₂` and `0 ≤ θ ≤ 1`, the positive equilibrium is globally asymptotically
stable on the positive quadrant: for every forward trajectory starting with both densities
positive, its maximum relative error stays below its initial error times `exp(-a t)` for some
`a > 0`, and tends to zero. The comparison bound is derived here.
Sources: Nguyen et al. (2026), §2 (global stability for positive growth bound) and Lemma 3.2. -/
theorem equilibrium_stability (p : Stream) {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (hp : p.H * (p.d + p.q) < p.d * p.r₁ + (p.d + p.q) * p.r₂) {x y : ℝ → ℝ}
    (hsol : p.IsTrajectory θ x y) (hx : 0 < x 0) (hy : 0 < y 0) :
    let E := fun t => relativeError (p.equilibrium θ) (x t) (y t)
    (∃ a > 0, ∀ t ≥ 0, E t ≤ E 0 * Real.exp (-(a * t))) ∧ Tendsto E atTop (𝓝 0) := by
  let X := (p.equilibrium θ).1
  let Y := (p.equilibrium θ).2
  obtain ⟨hX, hY, e₁, e₂⟩ := p.positive_equilibrium (p.ratio_spec (p.feasible hθ hp))
  change 0 < X at hX
  change 0 < Y at hY
  change X * (p.r₁ - θ * p.H - p.c * X) - p.m * X + p.d * Y = 0 at e₁
  change Y * (p.r₂ - (1 - θ) * p.H - p.c * Y) + p.m * X - p.d * Y = 0 at e₂
  let z (i : Bool) (t : ℝ) := if i then y t / Y else x t / X
  let k (i : Bool) := if i then p.c * Y else p.c * X
  let w (i : Bool) := if i then p.m * X / Y else p.d * Y / X
  have hd (i : Bool) (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (z i)
      (-k i * z i t * (z i t - 1) + w i * (z (!i) t - z i t)) t := by
    cases i
    · apply ((hsol t ht).1.div_const X).congr_deriv
      simp [k, w, z]
      linear_combination (norm := skip) (x t / X ^ 2) * e₁
      field_simp [hX.ne', hY.ne']; ring
    · apply ((hsol t ht).2.div_const Y).congr_deriv
      simp [k, w, z]
      linear_combination (norm := skip) (y t / Y ^ 2) * e₂
      field_simp [hX.ne', hY.ne']; ring
  obtain ⟨a, ha, h⟩ := relative_decay (k := k) (w := w) (z := z)
    (fun i => by cases i <;> dsimp [k] <;> exact mul_pos p.c_pos (by assumption))
    (fun i => by cases i <;> dsimp [w] <;> first
      | exact div_pos (mul_pos p.d_pos hY) hX | exact div_pos (mul_pos p.m_pos hX) hY)
    (fun i => by cases i <;> dsimp [z] <;> first | exact div_pos hx hX | exact div_pos hy hY) hd
  let E t := relativeError (p.equilibrium θ) (x t) (y t)
  have bound (t : ℝ) (ht : 0 ≤ t) : E t ≤ E 0 * Real.exp (-(a * t)) :=
    max_le (h t ht false) (h t ht true)
  refine ⟨⟨a, ha, bound⟩, ?_⟩
  have lim := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_const_mul_atTop_of_pos ha).2
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop))
  apply squeeze_zero' (f := E) (.of_forall fun t => (abs_nonneg _).trans (le_max_left _ _))
    ((eventually_ge_atTop 0).mono bound)
  simpa using (tendsto_const_nhds (x := E 0)).mul lim

end
end Stream
end TwoPatchStreamHarvest
