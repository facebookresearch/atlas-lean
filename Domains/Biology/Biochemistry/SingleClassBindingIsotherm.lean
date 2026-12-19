/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.GoldbeterKoshland
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Equilibrium occupancy of one class of independent binding sites

For one-step binding `R + L ⇌ RL` at equilibrium, `singleClassBinding_occupancy` shows that the
fraction of occupied receptor sites is the Langmuir isotherm `[L] / (K_d + [L])` of the free
ligand concentration, and records its basic properties: it vanishes at `0`, increases strictly,
tends to `1`, equals `1 / 2` exactly at `[L] = K_d`, and is the Hill response with Hill
coefficient `1` and half-saturation constant `K_d`.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.SingleClassBindingIsotherm

open Filter Topology

/-- **Equilibrium occupancy of one class of independent binding sites.** Let `R_T > 0` be the
total receptor site concentration and `K_d > 0` the dissociation constant of one-step binding
`R + L ⇌ RL`, with association constant `K = 1 / K_d`, and let `θ([L]) = [L] / (K_d + [L])`.
For all real numbers `[R], [L], [RL] ≥ 0` (free receptor, free ligand and complex) with
`K_d [RL] = [R] [L]` and `[R] + [RL] = R_T`, the fractional occupancy is
`[RL] / R_T = θ([L]) = K [L] / (1 + K [L])`; so it is determined by `[L]` and `K_d`. Moreover:

1. `θ(0) = 0`, `θ` is strictly increasing on `[0, ∞)`, and `θ([L]) → 1` as `[L] → ∞`;
2. for `[L] ≥ 0`, `θ([L]) = 1 / 2` if and only if `[L] = K_d`;
3. for `[L] ≥ 0`, `θ([L])` equals the Hill response `hill 1 K_d [L] = [L]^1 / (K_d^1 + [L]^1)`
   with Hill coefficient `1` and half-saturation constant `K_d`, the powers being real powers.

Sources: E. C. Hulme and M. A. Trevethick, "Ligand binding assays at equilibrium: validation and
interpretation", British Journal of Pharmacology 161(6) (2010), 1219–1237,
https://doi.org/10.1111/j.1476-5381.2009.00604.x, "Saturation binding studies", Eqs. (1a)–(1b);
I. Jarmoskaite, I. AlSadhan, P. P. Vaidyanathan and D. Herschlag, "How to measure and evaluate
binding affinities", eLife 9 (2020), e57264, https://doi.org/10.7554/eLife.57264,
"Avoid the titration regime", Eqs. (4a)–(4b). -/
theorem singleClassBinding_occupancy {RT Kd : ℝ} (hRT : 0 < RT) (hKd : 0 < Kd) :
    let θ : ℝ → ℝ := fun l => l / (Kd + l)
    (∀ r l rl : ℝ, 0 ≤ r → 0 ≤ l → 0 ≤ rl → Kd * rl = r * l → r + rl = RT →
      rl / RT = θ l ∧ θ l = 1 / Kd * l / (1 + 1 / Kd * l)) ∧
    θ 0 = 0 ∧ StrictMonoOn θ (Set.Ici 0) ∧ Tendsto θ atTop (𝓝 1) ∧
    (∀ l : ℝ, 0 ≤ l → (θ l = 1 / 2 ↔ l = Kd)) ∧
    ∀ l : ℝ, 0 ≤ l → θ l = MathlibExt.Biology.Dynamics.GoldbeterKoshland.hill 1 Kd l := by
  intro θ
  -- `θ l = 1 - K_d / (K_d + l)`.
  have hθ (l : ℝ) (hl : 0 ≤ l) : θ l = 1 - Kd / (Kd + l) := by
    have : 0 < Kd + l := by linarith
    simp only [θ]
    field_simp
    ring
  refine ⟨fun r l rl hr hl hrl heq hsum => ?_, by simp [θ], ?_, ?_, fun l hl => ?_,
    fun l hl => ?_⟩
  · have hpos : 0 < Kd + l := by linarith
    have hr' : r = RT - rl := by linarith
    -- From `K_d [RL] = (R_T - [RL]) [L]`, `[RL] (K_d + [L]) = R_T [L]`.
    have key : rl * (Kd + l) = RT * l := by rw [hr'] at heq; linarith
    constructor
    · simp only [θ]
      rw [div_eq_div_iff hRT.ne' hpos.ne']
      linarith
    · simp only [θ]
      field_simp
  · intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    rw [hθ x hx, hθ y hy]
    have h1 : 0 < Kd + x := by linarith
    have h2 : Kd + x < Kd + y := by linarith
    have : Kd / (Kd + y) < Kd / (Kd + x) := div_lt_div_of_pos_left hKd h1 h2
    linarith
  · have h : Tendsto (fun l : ℝ => 1 - Kd / (Kd + l)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun l : ℝ => Kd / (Kd + l)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with l hl
    exact (hθ l hl).symm
  · have hpos : 0 < Kd + l := by linarith
    simp only [θ]
    rw [div_eq_iff hpos.ne']
    constructor <;> intro h <;> linarith
  · simp [θ, MathlibExt.Biology.Dynamics.GoldbeterKoshland.hill, Real.rpow_one]

end Domains.Biology.Biochemistry.SingleClassBindingIsotherm
