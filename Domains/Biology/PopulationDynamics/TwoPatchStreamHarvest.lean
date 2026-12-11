/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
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

variable (p : Stream)

private abbrev m := p.d + p.q
private theorem m_pos : 0 < p.m := add_pos p.d_pos p.q_pos
private abbrev a (θ : ℝ) := p.r₁ - θ * p.H - p.m
private abbrev b (θ : ℝ) := p.r₂ - (1 - θ) * p.H - p.d

/-- At any real split `θ`, the equilibrium equations set the upstream and downstream logistic
net growth, including their opposite dispersal fluxes, to zero. Efforts are `θH` and `(1-θ)H`;
only `0 ≤ θ ≤ 1` is a harvesting allocation. No sign restriction is imposed on the densities.
Sources: Nguyen et al. (2026), §3, equations (3.2) and (3.4). -/
def IsEquilibrium (θ : ℝ) (u : ℝ × ℝ) : Prop :=
  u.1 * (p.r₁ - θ * p.H - p.c * u.1) - (p.d + p.q) * u.1 + p.d * u.2 = 0 ∧
  u.2 * (p.r₂ - (1 - θ) * p.H - p.c * u.2) + (p.d + p.q) * u.1 - p.d * u.2 = 0

private def Root (θ t : ℝ) : Prop :=
  0 < t ∧ 0 < p.b θ + p.m * t ∧ t * (p.b θ + p.m * t) - p.a θ - p.d / t = 0

private noncomputable def ratio (θ : ℝ) : ℝ := by
  classical
  exact if h : ∃ t, p.Root θ t then h.choose else 0

private theorem ratio_spec {θ : ℝ} (h : ∃ t, p.Root θ t) : p.Root θ (p.ratio θ) := by
  classical
  simpa [ratio, dite_eq_left h] using h.choose_spec

private def poly (θ t : ℝ) : ℝ := t ^ 2 * (p.b θ + p.m * t) - p.a θ * t - p.d

private theorem exists_root {θ : ℝ}
    (hw : 0 < p.d * (p.a θ + p.m) + p.m * (p.b θ + p.d)) : ∃ t, p.Root θ t := by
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
    nlinarith only [hneg, mul_pos ht' hw, sq_nonneg (p.d - p.m * t),
      congrArg (p.d * ·) he]
  refine ⟨t, ht', hy, ?_⟩
  rw [sub_eq_zero]
  apply (eq_div_iff ht'.ne').2
  nlinarith only [he]

private theorem feasible {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (hp : p.H * p.m < p.d * p.r₁ + p.m * p.r₂) : ∃ t, p.Root θ t := by
  apply p.exists_root
  have := mul_nonneg (mul_nonneg hθ.1 p.H_pos.le) p.q_pos.le
  dsimp [a, b, m] at hp ⊢; linarith

private theorem probe {θ t : ℝ} (h : p.Root θ t) {v : ℝ} (hv : 0 < v) :
    v * (p.b θ + p.m * v) - p.a θ - p.d / v =
      (v - t) * (p.b θ + p.m * t + p.m * v + p.d / (t * v)) := by
  obtain ⟨ht, _, he⟩ := h
  field_simp [ht.ne', hv.ne'] at he ⊢
  linear_combination v * he

private theorem root_unique {θ t v : ℝ} (ht : p.Root θ t) (hv : p.Root θ v) : t = v := by
  have h := p.probe ht hv.1
  rw [hv.2.2] at h
  have hm := p.m_pos
  have hd := p.d_pos
  have ht' := ht.1
  have hv' := hv.1
  have hp : 0 < p.b θ + p.m * t + p.m * v + p.d / (t * v) := by
    have := ht.2.1; positivity
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hp.ne')).symm

private theorem ratio_of_root {θ t : ℝ} (ht : p.Root θ t) : p.ratio θ = t :=
  p.root_unique (p.ratio_spec ⟨t, ht⟩) ht

/-- The selected equilibrium is the positive solution of the two equilibrium equations when one
exists, and the zero pair otherwise.
Sources: Nguyen et al. (2026), §3, Lemma 3.2 and equation (3.4). Zero is a totalization
convention. -/
noncomputable def equilibrium (θ : ℝ) : ℝ × ℝ := by
  classical
  exact if h : ∃ u : ℝ × ℝ, 0 < u.1 ∧ 0 < u.2 ∧ p.IsEquilibrium θ u then h.choose else (0, 0)

private theorem candidate {θ t : ℝ} (h : p.Root θ t) :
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

private theorem reconstruct {θ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : p.IsEquilibrium θ (x, y)) : p.Root θ (x / y) ∧ p.b θ + p.m * (x / y) = p.c * y := by
  obtain ⟨e₁, e₂⟩ := h
  change x * (p.r₁ - θ * p.H - p.c * x) - p.m * x + p.d * y = 0 at e₁
  change y * (p.r₂ - (1 - θ) * p.H - p.c * y) + p.m * x - p.d * y = 0 at e₂
  have hb : p.b θ + p.m * (x / y) = p.c * y := by
    dsimp only [b]; field_simp [hy.ne']; linear_combination e₂
  refine ⟨⟨div_pos hx hy, hb ▸ mul_pos p.c_pos hy, ?_⟩, hb⟩
  rw [hb]; dsimp only [a]; field_simp [hx.ne', hy.ne']; linear_combination -e₁

private theorem positive_equilibrium {θ t : ℝ} (h : p.Root θ t) :
    0 < (p.equilibrium θ).1 ∧ 0 < (p.equilibrium θ).2 ∧ p.IsEquilibrium θ (p.equilibrium θ) := by
  classical
  have he : ∃ u : ℝ × ℝ, 0 < u.1 ∧ 0 < u.2 ∧ p.IsEquilibrium θ u :=
    ⟨(t * ((p.b θ + p.m * t) / p.c), (p.b θ + p.m * t) / p.c), p.candidate h⟩
  simpa only [equilibrium, dite_eq_left he] using he.choose_spec

private theorem density_spec {θ t : ℝ} (h : p.Root θ t) :
    p.equilibrium θ = (t * ((p.b θ + p.m * t) / p.c), (p.b θ + p.m * t) / p.c) := by
  obtain ⟨hx, hy, he⟩ := p.positive_equilibrium h
  obtain ⟨hr, hb⟩ := p.reconstruct hx hy he
  have htt := p.root_unique hr h
  rw [htt] at hb
  rw [hb, mul_div_cancel_left₀ _ p.c_pos.ne', ← htt, div_mul_cancel₀ _ hy.ne']

private theorem identify {θ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : p.IsEquilibrium θ (x, y)) : (x, y) = p.equilibrium θ := by
  obtain ⟨hr, hb⟩ := p.reconstruct hx hy h
  rw [p.density_spec hr, hb, mul_div_cancel_left₀ _ p.c_pos.ne', div_mul_cancel₀ _ hy.ne']

/-- With positive dispersal, drift, competition and budget, an allocation `0 ≤ θ ≤ 1` and
`H(d+q) < d r₁ + (d+q)r₂`, the selected equilibrium is positive. A nonnegative pair solves the
equilibrium equations exactly when it is zero or is that selected pair.
Sources: Nguyen et al. (2026), §3, Lemma 3.2 and equation (3.4). Boundary classification
is derived here. -/
theorem equilibria {θ : ℝ} (hθ : θ ∈ Icc 0 1)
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
noncomputable def biomass (θ : ℝ) : ℝ := (p.equilibrium θ).1 + (p.equilibrium θ).2

/-- Yield at split `θ` is `θH` times the upstream density plus `(1-θ)H` times the downstream
density at the selected equilibrium.
Sources: Nguyen et al. (2026), §3.3, definition of yield. -/
noncomputable def harvestYield (θ : ℝ) : ℝ :=
  θ * p.H * (p.equilibrium θ).1 + (1 - θ) * p.H * (p.equilibrium θ).2

/-- At every equilibrium, for any real split and densities, dispersal cancels from the sum:
the yield is the sum of the two intrinsic growth terms less their crowding losses.
Sources: Nguyen et al. (2026), §2, equilibrium yield identity specialized to two patches. -/
theorem yield_balance {θ : ℝ} {u : ℝ × ℝ} (h : p.IsEquilibrium θ u) :
    θ * p.H * u.1 + (1 - θ) * p.H * u.2 =
      u.1 * (p.r₁ - p.c * u.1) + u.2 * (p.r₂ - p.c * u.2) := by
  linear_combination -h.1 - h.2

private abbrev residual (θ t : ℝ) := t * (p.b θ + p.m * t) - p.a θ - p.d / t

private theorem residual_shift (θ φ t : ℝ) :
    p.residual θ t - p.residual φ t = (θ - φ) * ((1 + t) * p.H) := by
  dsimp only [residual, a, b]; ring

private theorem nonpos_product {x y : ℝ} (hy : 0 < y) : x * y ≤ 0 ↔ x ≤ 0 := by
  constructor
  · intro h
    by_contra! hx
    exact (not_lt_of_ge h) (mul_pos hx hy)
  · exact fun h => mul_nonpos_of_nonpos_of_nonneg h hy.le

private theorem probe_sign {θ t : ℝ} (ht : p.Root θ t) {v : ℝ} (hv : 0 < v) :
    (0 ≤ p.residual θ v ↔ t ≤ v) ∧ (p.residual θ v ≤ 0 ↔ v ≤ t) := by
  have hp : 0 < p.b θ + p.m * t + p.m * v + p.d / (t * v) := by
    exact add_pos (add_pos ht.2.1 (mul_pos p.m_pos hv)) (div_pos p.d_pos (mul_pos ht.1 hv))
  rw [show p.residual θ v = _ from p.probe ht hv]
  exact ⟨(mul_nonneg_iff_of_pos_right hp).trans sub_nonneg,
    (nonpos_product hp).trans sub_nonpos⟩

private theorem root_antitone {θ φ t v : ℝ} (ht : p.Root θ t) (hv : p.Root φ v)
    (h : θ ≤ φ) : v ≤ t := by
  apply ((p.probe_sign ht hv.1).2).1
  have k := p.residual_shift θ φ v
  have hvz : p.residual φ v = 0 := hv.2.2
  rw [hvz, sub_zero] at k
  rw [k]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (mul_pos (by linarith [hv.1]) p.H_pos).le

private abbrev K := p.r₁ + p.r₂ - p.H - p.m - p.d

private theorem mass_eq {θ t : ℝ} (h : p.Root θ t) :
    p.c * p.biomass θ = p.K + p.m * t + p.d / t := by
  rw [biomass, p.density_spec h]; dsimp only [Prod.fst, Prod.snd, K]
  have he := h.2.2
  dsimp only [a, b] at *
  linear_combination (norm := skip) he
  field_simp [h.1.ne', p.c_pos.ne']
  ring

private theorem mass_difference {θ φ t v : ℝ} (ht : p.Root θ t) (hv : p.Root φ v) :
    (p.biomass θ - p.biomass φ) * (p.c * t * v) = (t - v) * (p.m * t * v - p.d) := by
  linear_combination (norm := skip) t * v * (p.mass_eq ht - p.mass_eq hv)
  field_simp [ht.1.ne', hv.1.ne']
  ring

private theorem corner {θ t u v : ℝ} (hθ : θ ∈ Icc 0 1)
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

private theorem reflected_residual {v : ℝ} (h : p.Root 1 v) (hr : p.r₂ = p.r₁) :
    p.residual 0 (p.d / (p.m * v)) * (p.m * (1 + v)) =
      -p.q * (2 * p.r₁ - p.H - 2 * (p.m + p.d)) := by
  have he := h.2.2
  dsimp only [residual, a, b] at *
  rw [hr] at he ⊢
  linear_combination (norm := skip) -((p.d + p.m * v) / v) * he
  field_simp [p.m_pos.ne', p.d_pos.ne', h.1.ne']
  ring

/-- For positive dispersal, downstream drift, competition and harvest budget, equal patch growth
rates `r₁ = r₂ = r`, and persistence `H(d+q) < (2d+q)r`, every split in `[0,1]` is dominated in
biomass by downstream-only harvest above `r = 2d+q+H/2`, and by upstream-only harvest below it.
At equality both endpoints attain the same maximum.
Sources: Nguyen et al. (2026), §3.2, Theorem 3.6 (Theorem 3.5 in arXiv:2602.05071v1). -/
theorem biomass_maximizing_allocation (hr : p.r₂ = p.r₁)
    (hp : p.H * (p.d + p.q) < (2 * p.d + p.q) * p.r₁) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    (2 * p.d + p.q + p.H / 2 < p.r₁ → p.biomass θ ≤ p.biomass 0) ∧
    (p.r₁ < 2 * p.d + p.q + p.H / 2 → p.biomass θ ≤ p.biomass 1) ∧
    (p.r₁ = 2 * p.d + p.q + p.H / 2 → p.biomass θ ≤ p.biomass 0 ∧
      p.biomass 0 = p.biomass 1) := by
  have hw : p.H * p.m < p.d * p.r₁ + p.m * p.r₂ := by rw [hr]; dsimp only [m]; linarith
  obtain ⟨u, h₀⟩ := p.feasible (left_mem_Icc.mpr zero_le_one) hw
  obtain ⟨v, h₁⟩ := p.feasible (right_mem_Icc.mpr zero_le_one) hw
  obtain ⟨t, ht⟩ := p.feasible hθ hw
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

end
end Stream
end TwoPatchStreamHarvest
