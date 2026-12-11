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

private noncomputable def ratio (θ : ℝ) : ℝ :=
  if h : ∃ t, p.Root θ t then h.choose else 0

private theorem ratio_spec {θ : ℝ} (h : ∃ t, p.Root θ t) : p.Root θ (p.ratio θ) := by
  classical
  simpa [ratio, dif_pos h] using h.choose_spec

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
  field_simp [ht.ne', hv.ne'] at he ⊢ <;> linear_combination v * he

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

/-- The equilibrium densities selected by the positive ratio `t = u₁/u₂` are `(t y, y)`, with
`y = (r₂-(1-θ)H-d+(d+q)t)/c`. If there is no positive equilibrium, the selected pair is zero.
Sources: Nguyen et al. (2026), §3, equations (3.4) and (3.9); zero is a totalization convention. -/
noncomputable def equilibrium (θ : ℝ) : ℝ × ℝ :=
  let t := p.ratio θ
  let y := (p.b θ + p.m * t) / p.c
  if t = 0 then (0, 0) else (t * y, y)

private theorem density_spec {θ t : ℝ} (h : p.Root θ t) :
    p.equilibrium θ = (t * ((p.b θ + p.m * t) / p.c), (p.b θ + p.m * t) / p.c) := by
  simp [equilibrium, p.ratio_of_root h, h.1.ne']

private theorem positive_equilibrium {θ t : ℝ} (h : p.Root θ t) :
    0 < (p.equilibrium θ).1 ∧ 0 < (p.equilibrium θ).2 ∧ p.IsEquilibrium θ (p.equilibrium θ) := by
  rw [p.density_spec h]
  obtain ⟨ht, hy, he⟩ := h
  have hc := p.c_pos
  refine ⟨mul_pos ht (div_pos hy hc), div_pos hy hc, ?_, ?_⟩
  · change _ * (_ - _ - _ * _) - _ * _ + _ * _ = 0
    field_simp [ht.ne'] at he
    field_simp [hc.ne']
    dsimp [a, b, m] at *
    linear_combination -(p.r₂ - (1 - θ) * p.H - p.d + (p.d + p.q) * t) * he
  · change _ * (_ - _ - _ * _) + _ * _ - _ * _ = 0
    dsimp [b, m]; field_simp [hc.ne'] <;> ring

private theorem identify {θ x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : p.IsEquilibrium θ (x, y)) : (x, y) = p.equilibrium θ := by
  have hc := p.c_pos
  obtain ⟨e₁, e₂⟩ := h
  change x * (p.r₁ - θ * p.H - p.c * x) - p.m * x + p.d * y = 0 at e₁
  change y * (p.r₂ - (1 - θ) * p.H - p.c * y) + p.m * x - p.d * y = 0 at e₂
  have hb : p.b θ + p.m * (x / y) = p.c * y := by
    dsimp [b]; field_simp [hy.ne']; linear_combination e₂
  have hr : p.Root θ (x / y) := by
    refine ⟨div_pos hx hy, hb ▸ mul_pos hc hy, ?_⟩
    rw [hb]; dsimp [a]; field_simp [hx.ne', hy.ne'] <;> linear_combination -y * e₁
  rw [p.density_spec hr, hb]; congr 1 <;> field_simp [hc.ne', hy.ne']

/-- With positive dispersal, drift, competition and budget, an allocation `0 ≤ θ ≤ 1` and
`H(d+q) < d r₁ + (d+q)r₂`, the selected equilibrium is positive. A nonnegative pair solves the
equilibrium equations exactly when it is zero or is that selected pair.
Sources: Nguyen et al. (2026), §3, Lemma 3.2 and equation (3.4); boundary classification derived here. -/
theorem equilibria {θ : ℝ} (hθ : θ ∈ Icc 0 1) (hp : p.H * p.m < p.d * p.r₁ + p.m * p.r₂) :
    0 < (p.equilibrium θ).1 ∧ 0 < (p.equilibrium θ).2 ∧
      ∀ u : ℝ × ℝ, 0 ≤ u.1 → 0 ≤ u.2 →
        (p.IsEquilibrium θ u ↔ u = (0, 0) ∨ u = p.equilibrium θ) := by
  obtain ⟨t, ht⟩ := p.feasible hθ hp
  obtain ⟨hx, hy, he⟩ := p.positive_equilibrium ht
  refine ⟨hx, hy, ?_⟩
  rintro ⟨x, y⟩ hx' hy'
  constructor
  · intro h
    rcases hx'.eq_or_lt with hz | hx''
    · subst x; have e := h.1; simp [p.d_pos.ne'] at e; simp [e]
    rcases hy'.eq_or_lt with hz | hy''
    · subst y; have e := h.2; simp [p.m_pos.ne', hx''.ne'] at e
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

end Stream
end TwoPatchStreamHarvest
