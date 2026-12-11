/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Yield optimization and the Charnes–Cooper transformation

Flux polyhedra, positive fluxes, flux yields and the Charnes–Cooper feasible set, with the
equivalence between yield maximization over a nonempty flux polyhedron and its
Charnes–Cooper linear program: feasibility, unboundedness above and suprema agree, the
forward normalization and, for `t > 0`, its inverse preserve feasibility and objectives,
feasible points with `t = 0` are normalized recession directions whose objectives are limits
of yields along feasible rays, and an LP optimum attained only at `t = 0` is approached but
not attained by any finite flux.

Sources: S. Klamt, S. Müller, G. Regensburger and J. Zanghellini, "A mathematical framework
for yield (vs. rate) optimization in constraint-based modeling and applications in metabolic
engineering", Metabolic Engineering (2018), Equations (3)–(4), (7)–(15), Section 2.2.2,
https://doi.org/10.1016/j.ymben.2018.02.001; A. Charnes and W. W. Cooper, "Programming with
linear fractional functionals", Naval Research Logistics Quarterly 9 (1962), 181–186,
https://doi.org/10.1002/nav.3800090303.
-/

@[expose] public section

namespace WantedExt.Biology.YieldOptimizationWanted

open Matrix Filter Topology

/-- Fluxes satisfying the linear inequalities, including any encoded steady-state equations. -/
def fluxPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {x | A *ᵥ x ≤ b}

/-- The feasible fluxes on which substrate uptake is strictly positive. -/
def positiveFluxes {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (d : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ fluxPolyhedron A b ∧ 0 < d ⬝ᵥ x}

/-- Product flux divided by substrate uptake; used only with a positive denominator. -/
noncomputable def fluxYield {n : ℕ} (c d x : Fin n → ℝ) : ℝ :=
  (c ⬝ᵥ x) / (d ⬝ᵥ x)

/-- The Charnes–Cooper feasible set: pairs `(y, t)` in `ℝⁿ × ℝ` with `A y ≤ t • b`, `dᵀy = 1` and
`0 ≤ t` (the boundary `t = 0` included). -/
def transformedFluxes {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (d : Fin n → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | A *ᵥ p.1 ≤ p.2 • b ∧ d ⬝ᵥ p.1 = 1 ∧ 0 ≤ p.2}

private theorem fwd_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (d : Fin n → ℝ) (x : Fin n → ℝ) (hx : x ∈ positiveFluxes A b d) :
    ((d ⬝ᵥ x)⁻¹ • x, (d ⬝ᵥ x)⁻¹) ∈ transformedFluxes A b d := by
  obtain ⟨hxP, hdx⟩ := hx
  have ht : (0 : ℝ) < (d ⬝ᵥ x)⁻¹ := inv_pos.mpr hdx
  refine ⟨?_, ?_, le_of_lt ht⟩
  · change A *ᵥ ((d ⬝ᵥ x)⁻¹ • x) ≤ (d ⬝ᵥ x)⁻¹ • b
    rw [Matrix.mulVec_smul]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hxP i) (le_of_lt ht)
  · change d ⬝ᵥ ((d ⬝ᵥ x)⁻¹ • x) = 1
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hdx)]

private theorem fwd_obj {n : ℕ} (c d x : Fin n → ℝ) :
    c ⬝ᵥ ((d ⬝ᵥ x)⁻¹ • x) = fluxYield c d x := by
  simp only [dotProduct_smul, smul_eq_mul, fluxYield, div_eq_mul_inv, mul_comm]

private theorem inv_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (d : Fin n → ℝ) (p : (Fin n → ℝ) × ℝ) (hp : p ∈ transformedFluxes A b d)
    (ht : 0 < p.2) : p.2⁻¹ • p.1 ∈ positiveFluxes A b d := by
  obtain ⟨hineq, hdot, -⟩ := hp
  have hs : (0 : ℝ) < p.2⁻¹ := inv_pos.mpr ht
  have hne : p.2 ≠ 0 := ne_of_gt ht
  refine ⟨?_, ?_⟩
  · change A *ᵥ (p.2⁻¹ • p.1) ≤ b
    have hle : p.2⁻¹ • (A *ᵥ p.1) ≤ p.2⁻¹ • (p.2 • b) := by
      intro i
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hineq i) (le_of_lt hs)
    have hsmul : p.2⁻¹ • (p.2 • b) = b := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [Matrix.mulVec_smul]
    exact hle.trans_eq hsmul
  · rw [dotProduct_smul, hdot, smul_eq_mul, mul_one]
    exact hs

private theorem inv_obj {n : ℕ} (c d : Fin n → ℝ) (p : (Fin n → ℝ) × ℝ)
    (hdot : d ⬝ᵥ p.1 = 1) (ht : 0 < p.2) :
    fluxYield c d (p.2⁻¹ • p.1) = c ⬝ᵥ p.1 := by
  have hs : p.2⁻¹ ≠ 0 := ne_of_gt (inv_pos.mpr ht)
  simp only [fluxYield, dotProduct_smul, hdot, smul_eq_mul, mul_one]
  exact mul_div_cancel_left₀ _ hs

private theorem zero_mem_parts {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (d : Fin n → ℝ) (z : Fin n → ℝ) (hz : (z, 0) ∈ transformedFluxes A b d) :
    A *ᵥ z ≤ 0 ∧ d ⬝ᵥ z = 1 := by
  obtain ⟨hineq, hdot, -⟩ := hz
  have hineq' : A *ᵥ z ≤ (0 : ℝ) • b := hineq
  refine ⟨?_, hdot⟩
  simpa using hineq'

private theorem recession_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (d : Fin n → ℝ) (z x : Fin n → ℝ) (a : ℝ) (hz : (z, 0) ∈ transformedFluxes A b d)
    (hx : x ∈ fluxPolyhedron A b) (ha : 0 ≤ a) : x + a • z ∈ fluxPolyhedron A b := by
  obtain ⟨hz0, -⟩ := zero_mem_parts A b d z hz
  change A *ᵥ (x + a • z) ≤ b
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  intro i
  have h1 : (A *ᵥ x) i ≤ b i := hx i
  have h2 : (A *ᵥ z) i ≤ 0 := hz0 i
  have h3 : a * (A *ᵥ z) i ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left h2 ha
    rwa [mul_zero] at h
  calc (A *ᵥ x + a • (A *ᵥ z)) i = (A *ᵥ x) i + a * (A *ᵥ z) i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    _ ≤ b i + 0 := add_le_add h1 h3
    _ = b i := add_zero _

private theorem ray_mem_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (d : Fin n → ℝ) (z x₀ : Fin n → ℝ) (a : ℝ) (hz : (z, 0) ∈ transformedFluxes A b d)
    (hx₀ : x₀ ∈ positiveFluxes A b d) (ha : 0 ≤ a) :
    x₀ + a • z ∈ positiveFluxes A b d := by
  obtain ⟨hxP, hdx⟩ := hx₀
  have hdot' : d ⬝ᵥ z = 1 := (zero_mem_parts A b d z hz).2
  refine ⟨recession_mem A b d z x₀ a hz hxP ha, ?_⟩
  have h : d ⬝ᵥ (x₀ + a • z) = d ⬝ᵥ x₀ + a := by
    rw [dotProduct_add, dotProduct_smul, hdot', smul_eq_mul, mul_one]
  rw [h]
  linarith

private theorem ray_yield_tendsto {n : ℕ} (c d z x₀ : Fin n → ℝ) (hdot : d ⬝ᵥ z = 1)
    (hdx : 0 < d ⬝ᵥ x₀) :
    Tendsto (fun a : ℝ => fluxYield c d (x₀ + a • z)) atTop (𝓝 (c ⬝ᵥ z)) := by
  have hexp : ∀ a : ℝ, 0 ≤ a →
      fluxYield c d (x₀ + a • z)
        = c ⬝ᵥ z + (c ⬝ᵥ x₀ - c ⬝ᵥ z * d ⬝ᵥ x₀) / (d ⬝ᵥ x₀ + a) := by
    intro a ha
    have hne : d ⬝ᵥ x₀ + a ≠ 0 := ne_of_gt (by linarith)
    have hc : c ⬝ᵥ (x₀ + a • z) = c ⬝ᵥ x₀ + a * c ⬝ᵥ z := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hd : d ⬝ᵥ (x₀ + a • z) = d ⬝ᵥ x₀ + a := by
      rw [dotProduct_add, dotProduct_smul, hdot, smul_eq_mul, mul_one]
    simp only [fluxYield, hc, hd]
    field_simp
    ring
  have hlim : Tendsto (fun a : ℝ => (c ⬝ᵥ x₀ - c ⬝ᵥ z * d ⬝ᵥ x₀) / (d ⬝ᵥ x₀ + a)) atTop
      (𝓝 0) := by
    have hat : Tendsto (fun a : ℝ => d ⬝ᵥ x₀ + a) atTop atTop :=
      tendsto_atTop_add_const_left atTop (d ⬝ᵥ x₀) tendsto_id
    have h0 : Tendsto (fun u : ℝ => (c ⬝ᵥ x₀ - c ⬝ᵥ z * d ⬝ᵥ x₀) / u) atTop (𝓝 0) := by
      have h0inv : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have h := h0inv.const_mul (c ⬝ᵥ x₀ - c ⬝ᵥ z * d ⬝ᵥ x₀)
      simpa [div_eq_mul_inv] using h
    exact h0.comp hat
  have heq : (fun a : ℝ => fluxYield c d (x₀ + a • z)) =ᶠ[atTop]
      (fun a : ℝ => c ⬝ᵥ z + (c ⬝ᵥ x₀ - c ⬝ᵥ z * d ⬝ᵥ x₀) / (d ⬝ᵥ x₀ + a)) := by
    filter_upwards [eventually_ge_atTop 0] with a ha using hexp a ha
  have hadd := hlim.const_add (c ⬝ᵥ z)
  simpa using hadd.congr' heq.symm

private theorem nonempty_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (d : Fin n → ℝ) (hP : (fluxPolyhedron A b).Nonempty) :
    (positiveFluxes A b d).Nonempty ↔ (transformedFluxes A b d).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, fwd_mem A b d x hx⟩
  · rintro ⟨⟨y, t⟩, h⟩
    by_cases ht : 0 < t
    · exact ⟨_, inv_mem A b d (y, t) h ht⟩
    · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) h.2.2
      subst ht0
      obtain ⟨x₀, hx₀⟩ := hP
      have hdot' : d ⬝ᵥ y = 1 := (zero_mem_parts A b d y h).2
      refine ⟨x₀ + (|d ⬝ᵥ x₀| + 1) • y, ?_, ?_⟩
      · have hnn : (0 : ℝ) ≤ |d ⬝ᵥ x₀| + 1 := by
          have h := abs_nonneg (d ⬝ᵥ x₀)
          linarith
        exact recession_mem A b d y x₀ (|d ⬝ᵥ x₀| + 1) h hx₀ hnn
      · have hexp : d ⬝ᵥ (x₀ + (|d ⬝ᵥ x₀| + 1) • y) = d ⬝ᵥ x₀ + (|d ⬝ᵥ x₀| + 1) := by
          rw [dotProduct_add, dotProduct_smul, hdot', smul_eq_mul, mul_one]
        rw [hexp]
        have hle : -|d ⬝ᵥ x₀| ≤ d ⬝ᵥ x₀ := neg_abs_le _
        linarith

private theorem yield_mem_obj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c d : Fin n → ℝ) (v : ℝ) (hv : v ∈ fluxYield c d '' positiveFluxes A b d) :
    v ∈ (fun p : (Fin n → ℝ) × ℝ => c ⬝ᵥ p.1) '' transformedFluxes A b d := by
  obtain ⟨x, hx, rfl⟩ := hv
  exact ⟨_, fwd_mem A b d x hx, fwd_obj c d x⟩

private theorem obj_le_of_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c d : Fin n → ℝ) (B : ℝ) (hB : B ∈ upperBounds (fluxYield c d '' positiveFluxes A b d))
    (hPpos : (positiveFluxes A b d).Nonempty) (v : ℝ)
    (hv : v ∈ (fun p : (Fin n → ℝ) × ℝ => c ⬝ᵥ p.1) '' transformedFluxes A b d) :
    v ≤ B := by
  obtain ⟨⟨y, t⟩, h, rfl⟩ := hv
  by_cases ht : 0 < t
  · have hmem : fluxYield c d (t⁻¹ • y) ∈ fluxYield c d '' positiveFluxes A b d :=
      ⟨_, inv_mem A b d (y, t) h ht, rfl⟩
    have hle := (mem_upperBounds.mp hB) _ hmem
    have heq := inv_obj c d (y, t) h.2.1 ht
    rwa [heq] at hle
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) h.2.2
    subst ht0
    have hdot : d ⬝ᵥ y = 1 := (zero_mem_parts A b d y h).2
    obtain ⟨x₀, hx₀⟩ := hPpos
    refine le_of_tendsto (ray_yield_tendsto c d y x₀ hdot hx₀.2) ?_
    filter_upwards [eventually_ge_atTop 0] with a ha
    exact (mem_upperBounds.mp hB) _ ⟨_, ray_mem_pos A b d y x₀ a h hx₀ ha, rfl⟩

private theorem obj_coe_le_sSup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c d : Fin n → ℝ) (hPpos : (positiveFluxes A b d).Nonempty) (v : ℝ)
    (hv : v ∈ (fun p : (Fin n → ℝ) × ℝ => c ⬝ᵥ p.1) '' transformedFluxes A b d) :
    (v : EReal)
      ≤ sSup ((fun r : ℝ => (r : EReal)) '' fluxYield c d '' positiveFluxes A b d) := by
  obtain ⟨⟨y, t⟩, h, rfl⟩ := hv
  by_cases ht : 0 < t
  · have hmem : fluxYield c d (t⁻¹ • y) ∈ fluxYield c d '' positiveFluxes A b d :=
      ⟨_, inv_mem A b d (y, t) h ht, rfl⟩
    have heq := inv_obj c d (y, t) h.2.1 ht
    have hle : ((fluxYield c d (t⁻¹ • y) : ℝ) : EReal)
        ≤ sSup ((fun r : ℝ => (r : EReal)) '' fluxYield c d '' positiveFluxes A b d) :=
      le_sSup ⟨_, hmem, rfl⟩
    rwa [heq] at hle
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) h.2.2
    subst ht0
    have hdot : d ⬝ᵥ y = 1 := (zero_mem_parts A b d y h).2
    obtain ⟨x₀, hx₀⟩ := hPpos
    have hE1 : ((fun r : ℝ => (r : EReal)) '' fluxYield c d '' positiveFluxes A b d).Nonempty :=
      ⟨_, _, ⟨x₀, hx₀, rfl⟩, rfl⟩
    have hle : ∀ a : ℝ, 0 ≤ a →
        ((fluxYield c d (x₀ + a • y) : ℝ) : EReal)
          ≤ sSup ((fun r : ℝ => (r : EReal)) '' fluxYield c d '' positiveFluxes A b d) := by
      intro a ha
      exact le_sSup ⟨_, ⟨_, ray_mem_pos A b d y x₀ a h hx₀ ha, rfl⟩, rfl⟩
    by_cases htop :
      sSup ((fun r : ℝ => (r : EReal)) '' fluxYield c d '' positiveFluxes A b d) = ⊤
    · rw [htop]
      exact le_top
    · by_cases hbot :
        sSup ((fun r : ℝ => (r : EReal)) '' fluxYield c d '' positiveFluxes A b d) = ⊥
      · obtain ⟨e, he⟩ := hE1
        have hle' : e ≤ sSup
            ((fun r : ℝ => (r : EReal)) '' fluxYield c d '' positiveFluxes A b d) :=
          le_sSup he
        rw [hbot] at hle'
        obtain ⟨r, -, rfl⟩ := he
        change ((r : ℝ) : EReal) ≤ ⊥ at hle'
        exact absurd hle' (not_le.mpr (EReal.bot_lt_coe r))
      · have hcoe := EReal.coe_toReal htop hbot
        rw [← hcoe, EReal.coe_le_coe_iff]
        refine le_of_tendsto (ray_yield_tendsto c d y x₀ hdot hx₀.2) ?_
        filter_upwards [eventually_ge_atTop 0] with a ha
        have hh := hle a ha
        rw [← hcoe] at hh
        exact EReal.coe_le_coe_iff.mp hh

/-- Yield maximization over a nonempty flux polyhedron is equivalent to the Charnes–Cooper
linear program: feasibility, unboundedness above and supremal objective values agree.
The forward normalization and its inverse for `t > 0` preserve feasibility and objectives.
Feasible points with `t = 0` are normalized recession directions; their objectives are limits
of yields along feasible rays. If an LP optimizer exists and every LP optimizer has `t = 0`,
the optimal yield is approached but is not attained at any finite flux.

Suprema are taken in `EReal`, with infeasibility represented by `⊥` and unboundedness by `⊤`.
The optimizer premise makes the final refinement nonvacuous.

Sources: S. Klamt, S. Müller, G. Regensburger and J. Zanghellini, "A mathematical framework
for yield (vs. rate) optimization in constraint-based modeling and applications in metabolic
engineering", Metabolic Engineering (2018), Equations (3)–(4), (7)–(15), Section 2.2.2,
https://doi.org/10.1016/j.ymben.2018.02.001; A. Charnes and W. W. Cooper, "Programming with
linear fractional functionals", Naval Research Logistics Quarterly 9 (1962), 181–186,
https://doi.org/10.1002/nav.3800090303. -/
public theorem yieldOptimization_charnesCooper (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c d : Fin n → ℝ)
    (hP : (fluxPolyhedron A b).Nonempty) :
    let Ppos := positiveFluxes A b d
    let P' := transformedFluxes A b d
    let yields := fluxYield c d '' Ppos
    let objectives := (fun p : (Fin n → ℝ) × ℝ => c ⬝ᵥ p.1) '' P'
    (Ppos.Nonempty ↔ P'.Nonempty) ∧
    (¬ BddAbove yields ↔ ¬ BddAbove objectives) ∧
    sSup ((fun r : ℝ => (r : EReal)) '' yields) =
      sSup ((fun r : ℝ => (r : EReal)) '' objectives) ∧
    (∀ x ∈ Ppos,
      ((d ⬝ᵥ x)⁻¹ • x, (d ⬝ᵥ x)⁻¹) ∈ P' ∧
      0 < (d ⬝ᵥ x)⁻¹ ∧
      c ⬝ᵥ ((d ⬝ᵥ x)⁻¹ • x) = fluxYield c d x) ∧
    (∀ p ∈ P', 0 < p.2 →
      p.2⁻¹ • p.1 ∈ Ppos ∧
      fluxYield c d (p.2⁻¹ • p.1) = c ⬝ᵥ p.1) ∧
    (∀ z : Fin n → ℝ, (z, 0) ∈ P' →
      A *ᵥ z ≤ 0 ∧ d ⬝ᵥ z = 1 ∧
      (∀ x ∈ fluxPolyhedron A b, ∀ a : ℝ, 0 ≤ a →
        x + a • z ∈ fluxPolyhedron A b) ∧
      (∀ x₀ ∈ Ppos,
        (∀ a : ℝ, 0 ≤ a → x₀ + a • z ∈ Ppos) ∧
        Tendsto (fun a : ℝ => fluxYield c d (x₀ + a • z)) atTop (𝓝 (c ⬝ᵥ z)))) ∧
    (∀ p ∈ P', IsGreatest objectives (c ⬝ᵥ p.1) →
      (∀ q ∈ P', IsGreatest objectives (c ⬝ᵥ q.1) → q.2 = 0) →
      (∀ x ∈ Ppos, fluxYield c d x < c ⬝ᵥ p.1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ x ∈ Ppos, c ⬝ᵥ p.1 - ε < fluxYield c d x))
    := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact nonempty_iff A b d hP
  · constructor
    · intro hy ho
      apply hy
      obtain ⟨B, hB⟩ := ho
      refine ⟨B, ?_⟩
      intro v hv
      exact (mem_upperBounds.mp hB) _ (yield_mem_obj A b c d v hv)
    · intro ho hy
      apply ho
      obtain ⟨B, hB⟩ := hy
      refine ⟨B, ?_⟩
      intro v hv
      by_cases hPpos : (positiveFluxes A b d).Nonempty
      · exact obj_le_of_mem A b c d B hB hPpos v hv
      · obtain ⟨p, hp, -⟩ := hv
        exact absurd ((nonempty_iff A b d hP).mpr ⟨p, hp⟩) hPpos
  · apply le_antisymm
    · apply sSup_le_sSup
      intro e he
      obtain ⟨r, hr, rfl⟩ := he
      exact ⟨_, yield_mem_obj A b c d r hr, rfl⟩
    · apply sSup_le
      intro e he
      obtain ⟨v, hv, rfl⟩ := he
      by_cases hPpos : (positiveFluxes A b d).Nonempty
      · exact obj_coe_le_sSup A b c d hPpos v hv
      · obtain ⟨p, hp, -⟩ := hv
        exact absurd ((nonempty_iff A b d hP).mpr ⟨p, hp⟩) hPpos
  · intro x hx
    exact ⟨fwd_mem A b d x hx, inv_pos.mpr hx.2, fwd_obj c d x⟩
  · intro p hp ht
    exact ⟨inv_mem A b d p hp ht, inv_obj c d p hp.2.1 ht⟩
  · intro z hz
    obtain ⟨hz0, hdot⟩ := zero_mem_parts A b d z hz
    refine ⟨hz0, hdot, ?_, ?_⟩
    · intro x hx a ha
      exact recession_mem A b d z x a hz hx ha
    · intro x₀ hx₀
      refine ⟨?_, ray_yield_tendsto c d z x₀ hdot hx₀.2⟩
      intro a ha
      exact ray_mem_pos A b d z x₀ a hz hx₀ ha
  · intro p hp hgreat hall
    have hp2 : p.2 = 0 := hall p hp hgreat
    constructor
    · intro x hx
      have hqmem : ((d ⬝ᵥ x)⁻¹ • x, (d ⬝ᵥ x)⁻¹) ∈ transformedFluxes A b d :=
        fwd_mem A b d x hx
      have hqpos : (0 : ℝ) < ((d ⬝ᵥ x)⁻¹ • x, (d ⬝ᵥ x)⁻¹).2 := inv_pos.mpr hx.2
      have hobj := fwd_obj c d x
      have hle : fluxYield c d x ≤ c ⬝ᵥ p.1 := by
        have hmem : c ⬝ᵥ ((d ⬝ᵥ x)⁻¹ • x)
            ∈ (fun p : (Fin n → ℝ) × ℝ => c ⬝ᵥ p.1) '' transformedFluxes A b d :=
          ⟨_, hqmem, rfl⟩
        have h := (mem_upperBounds.mp hgreat.2) _ hmem
        rwa [hobj] at h
      have hne : fluxYield c d x ≠ c ⬝ᵥ p.1 := by
        intro heq
        have hqgreat : IsGreatest
            ((fun p : (Fin n → ℝ) × ℝ => c ⬝ᵥ p.1) '' transformedFluxes A b d)
            (c ⬝ᵥ ((d ⬝ᵥ x)⁻¹ • x)) := by
          rw [hobj, heq]
          exact hgreat
        have hq2 := hall _ hqmem hqgreat
        rw [hq2] at hqpos
        linarith
      exact lt_of_le_of_ne hle hne
    · intro ε hε
      have hPpos : (positiveFluxes A b d).Nonempty :=
        (nonempty_iff A b d hP).mpr ⟨p, hp⟩
      obtain ⟨x₀, hx₀⟩ := hPpos
      have heq : p = (p.1, 0) := by rw [← hp2]
      have hp0 : (p.1, 0) ∈ transformedFluxes A b d := heq ▸ hp
      have hray := ray_yield_tendsto c d p.1 x₀ (zero_mem_parts A b d p.1 hp0).2 hx₀.2
      have hev := (Metric.tendsto_nhds.mp hray) ε hε
      obtain ⟨a, hdist, ha0⟩ := (hev.and (eventually_ge_atTop 0)).exists
      have hdist' : dist (fluxYield c d (x₀ + a • p.1)) (c ⬝ᵥ p.1) < ε := hdist
      refine ⟨x₀ + a • p.1, ray_mem_pos A b d p.1 x₀ a hp0 hx₀ ha0, ?_⟩
      rw [Real.dist_eq] at hdist'
      have h := (abs_lt.mp hdist').1
      linarith

end WantedExt.Biology.YieldOptimizationWanted
