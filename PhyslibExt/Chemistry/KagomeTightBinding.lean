/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.VariationalPerturbationHuckel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kagome nearest-neighbour tight-binding model

## i. Overview

`WantedExt.Physics.triangularLattice`, `WantedExt.Physics.kagomeSites`, and
`WantedExt.Physics.kagomeGraph` describe the sites and nearest-neighbour bonds in the plane.
Doubled lattice coordinates classify the neighbours and their corner-sharing triangles.
Partial translation operators on infinite `ℓ²` give the bounded self-adjoint adjacency operator.

## ii. Key results

- `WantedExt.Physics.kagome_tightBinding`: four neighbours per site, one triangle per bond,
  two triangles per site, and the self-adjoint tight-binding operator with its induced finite
  Hückel matrix elements.

## iii. Table of contents

- Lattice, sites, and nearest-neighbour graph.
- Doubled coordinates, parity, neighbours, and triangles.
- Partial shifts and the bounded self-adjoint adjacency operator.
- Tight-binding operator and finite Hückel matrix elements.

## iv. References

Sources: M. G. Yamada, T. Soejima, N. Tsuji, D. Hirai, M. Dincă and H. Aoki, *First-principles
design of a half-filled flat band of the kagome lattice in two-dimensional metal-organic
frameworks*, Phys. Rev. B 94, 081102(R) (2016), https://doi.org/10.1103/PhysRevB.94.081102,
arXiv:1510.00164v3, Eq. (1) with `t₁ = t`, `t₂ = 0`, and Fig. 1(c); D. L. Bergman, C. Wu and
L. Balents, *Band touching from real-space topology in frustrated hopping models*, Phys. Rev. B
78, 125104 (2008), https://doi.org/10.1103/PhysRevB.78.125104, arXiv:0803.3628v2, Eq. (1) and
Fig. 1.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Physics

open scoped InnerProductSpace lp
open PhyslibExt.Chemistry.VariationalPerturbationHuckel

/-- The integer span `Λ = ℤ a₁ + ℤ a₂` of `a₁` and `a₂` in the plane. It is the triangular
Bravais lattice when `a₁` and `a₂` have equal length and enclose the angle `120°`. -/
def triangularLattice (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ m n : ℤ, x = m • a₁ + n • a₂}

/-- The union `Λ ∪ (Λ + a₁ / 2) ∪ (Λ - a₂ / 2)` of the integer span `Λ = triangularLattice a₁ a₂`
and two of its translates. When `a₁` and `a₂` have equal length and enclose the angle `120°`,
these are the sites of the kagome lattice. -/
noncomputable def kagomeSites (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  triangularLattice a₁ a₂ ∪ (fun x => x + (2⁻¹ : ℝ) • a₁) '' triangularLattice a₁ a₂ ∪
    (fun x => x - (2⁻¹ : ℝ) • a₂) '' triangularLattice a₁ a₂

/-- The graph on `kagomeSites a₁ a₂` joining distinct sites at distance `ℓ`. When `a₁` and `a₂`
have length `2ℓ` and enclose the angle `120°`, it is the nearest-neighbour graph of the kagome
lattice. -/
def kagomeGraph (ℓ : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) : SimpleGraph (kagomeSites a₁ a₂) :=
  SimpleGraph.fromRel fun u v => dist (u : EuclideanSpace ℝ (Fin 2)) v = ℓ

private lemma kagome_gram {ℓ : ℝ} {a₁ a₂ : EuclideanSpace ℝ (Fin 2)}
    (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3) :
    ⟪a₁, a₁⟫_ℝ = 4 * ℓ ^ 2 ∧ ⟪a₂, a₂⟫_ℝ = 4 * ℓ ^ 2 ∧
      ⟪a₁, a₂⟫_ℝ = -2 * ℓ ^ 2 := by
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = 2 * (Real.pi / 3) by ring,
      Real.cos_two_mul, Real.cos_pi_div_three]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq, ha₁]
    ring
  · rw [real_inner_self_eq_norm_sq, ha₂]
    ring
  · rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, hangle, hcos, ha₁, ha₂]
    ring

private lemma kagome_norm_sq {ℓ : ℝ} {a₁ a₂ : EuclideanSpace ℝ (Fin 2)}
    (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3) (p q : ℝ) :
    ‖(p / 2) • a₁ + (q / 2) • a₂‖ ^ 2 = ℓ ^ 2 * (p ^ 2 - p * q + q ^ 2) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := kagome_gram ha₁ ha₂ hangle
  have h₂₁ : ⟪a₂, a₁⟫_ℝ = -2 * ℓ ^ 2 := by
    rw [real_inner_comm]
    exact h₁₂
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
    h₁, h₂, h₁₂, h₂₁]
  ring

private lemma kagome_integer_unit (p q : ℤ) (h : p ^ 2 - p * q + q ^ 2 = 1) :
    (p = 1 ∧ q = 0) ∨ (p = -1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨
      (p = 0 ∧ q = -1) ∨ (p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1) := by
  have hp' : 3 * p ^ 2 ≤ 4 := by nlinarith [sq_nonneg (p - 2 * q)]
  have hq' : 3 * q ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * p - q)]
  have hp₂ : p ^ 2 ≤ 1 := by omega
  have hq₂ : q ^ 2 ≤ 1 := by omega
  have hp : -1 ≤ p ∧ p ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (p + 1), sq_nonneg (p - 1)]
  have hq : -1 ≤ q ∧ q ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (q + 1), sq_nonneg (q - 1)]
  obtain ⟨hp₁, hp₂'⟩ := hp
  obtain ⟨hq₁, hq₂'⟩ := hq
  interval_cases p <;> interval_cases q <;> norm_num at h <;> norm_num

/-- The point `(p / 2) • a₁ + (q / 2) • a₂` with doubled lattice coordinates `(p, q)`. -/
private noncomputable def kagome_coordinate (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) (p q : ℝ) :
    EuclideanSpace ℝ (Fin 2) := (p / 2) • a₁ + (q / 2) • a₂

private lemma kagome_coordinate_zero {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3) (p q : ℝ)
    (h : kagome_coordinate a₁ a₂ p q = 0) : p = 0 ∧ q = 0 := by
  have hn := kagome_norm_sq ha₁ ha₂ hangle p q
  change ‖kagome_coordinate a₁ a₂ p q‖ ^ 2 = _ at hn
  rw [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hn
  have hQ : p ^ 2 - p * q + q ^ 2 = 0 :=
    (mul_eq_zero.mp hn.symm).resolve_left (pow_ne_zero 2 (ne_of_gt hℓ))
  constructor <;> nlinarith [sq_nonneg p, sq_nonneg q, sq_nonneg (p - q)]

private lemma kagome_coordinate_injective {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3) :
    Function.Injective (fun x : ℝ × ℝ => kagome_coordinate a₁ a₂ x.1 x.2) := by
  intro x y h
  have hz : kagome_coordinate a₁ a₂ (x.1 - y.1) (x.2 - y.2) = 0 := by
    calc
      _ = kagome_coordinate a₁ a₂ x.1 x.2 - kagome_coordinate a₁ a₂ y.1 y.2 := by
        dsimp [kagome_coordinate]
        module
      _ = 0 := sub_eq_zero.mpr h
  obtain ⟨hp, hq⟩ := kagome_coordinate_zero hℓ ha₁ ha₂ hangle _ _ hz
  exact Prod.ext (sub_eq_zero.mp hp) (sub_eq_zero.mp hq)

private lemma kagome_distance_unit {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3) (p q r s : ℤ) :
    dist (kagome_coordinate a₁ a₂ p q) (kagome_coordinate a₁ a₂ r s) = ℓ ↔
      (p - r) ^ 2 - (p - r) * (q - s) + (q - s) ^ 2 = 1 := by
  have hv : kagome_coordinate a₁ a₂ p q - kagome_coordinate a₁ a₂ r s =
      kagome_coordinate a₁ a₂ (p - r) (q - s) := by
    dsimp [kagome_coordinate]
    module
  have hn := kagome_norm_sq ha₁ ha₂ hangle ((p - r : ℤ) : ℝ) ((q - s : ℤ) : ℝ)
  change ‖kagome_coordinate a₁ a₂ _ _‖ ^ 2 = _ at hn
  rw [dist_eq_norm, hv]
  simp only [Int.cast_sub] at hn
  constructor
  · intro h
    rw [h] at hn
    have hQ : ((p - r : ℤ) : ℝ) ^ 2 - ((p - r : ℤ) : ℝ) * ((q - s : ℤ) : ℝ) +
        ((q - s : ℤ) : ℝ) ^ 2 = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hℓ))
      simpa only [mul_one, Int.cast_sub] using hn.symm
    exact_mod_cast hQ
  · intro h
    have hQ : ((p - r : ℤ) : ℝ) ^ 2 - ((p - r : ℤ) : ℝ) * ((q - s : ℤ) : ℝ) +
        ((q - s : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast h
    simp only [Int.cast_sub] at hQ
    rw [hQ, mul_one] at hn
    nlinarith [norm_nonneg (kagome_coordinate a₁ a₂ (p - r) (q - s))]

private lemma kagome_site_coordinates (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (x : kagomeSites a₁ a₂) :
    ∃ p q : ℤ, (p % 2 = 0 ∨ q % 2 = 0) ∧ (x : EuclideanSpace ℝ (Fin 2)) =
      kagome_coordinate a₁ a₂ p q := by
  obtain ⟨x, hx⟩ := x
  rcases hx with (hx | hx) | hx
  · obtain ⟨m, n, rfl⟩ := hx
    refine ⟨2 * m, 2 * n, Or.inl (by omega), ?_⟩
    simp only [kagome_coordinate, Int.cast_mul, Int.cast_ofNat,
      ← Int.cast_smul_eq_zsmul ℝ]
    module
  · obtain ⟨y, ⟨m, n, rfl⟩, rfl⟩ := hx
    refine ⟨2 * m + 1, 2 * n, Or.inr (by omega), ?_⟩
    simp only [kagome_coordinate, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one, ← Int.cast_smul_eq_zsmul ℝ]
    module
  · obtain ⟨y, ⟨m, n, rfl⟩, rfl⟩ := hx
    refine ⟨2 * m, 2 * n - 1, Or.inl (by omega), ?_⟩
    simp only [kagome_coordinate, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one, ← Int.cast_smul_eq_zsmul ℝ]
    module

private lemma kagome_coordinate_mem (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (p q : ℤ) (h : p % 2 = 0 ∨ q % 2 = 0) :
    kagome_coordinate a₁ a₂ p q ∈ kagomeSites a₁ a₂ := by
  by_cases hp : p % 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, p = 2 * m := ⟨p / 2, by omega⟩
    by_cases hq : q % 2 = 0
    · obtain ⟨n, hn⟩ : ∃ n : ℤ, q = 2 * n := ⟨q / 2, by omega⟩
      refine Or.inl (Or.inl ⟨m, n, ?_⟩)
      rw [hm, hn]
      simp only [kagome_coordinate, Int.cast_mul, Int.cast_ofNat,
        ← Int.cast_smul_eq_zsmul ℝ]
      module
    · obtain ⟨n, hn⟩ : ∃ n : ℤ, q = 2 * n - 1 := ⟨(q + 1) / 2, by omega⟩
      refine Or.inr ⟨m • a₁ + n • a₂, ⟨m, n, rfl⟩, ?_⟩
      rw [hm, hn]
      simp only [kagome_coordinate, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
        Int.cast_one, ← Int.cast_smul_eq_zsmul ℝ]
      module
  · have hq : q % 2 = 0 := h.resolve_left hp
    obtain ⟨m, hm⟩ : ∃ m : ℤ, p = 2 * m + 1 := ⟨(p - 1) / 2, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n : ℤ, q = 2 * n := ⟨q / 2, by omega⟩
    refine Or.inl (Or.inr ⟨m • a₁ + n • a₂, ⟨m, n, rfl⟩, ?_⟩)
    rw [hm, hn]
    simp only [kagome_coordinate, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one, ← Int.cast_smul_eq_zsmul ℝ]
    module

/-- The six doubled-coordinate displacements `(±1, 0)`, `(0, ±1)`, `(1, 1)`, and `(-1, -1)`. -/
private def kagome_directions : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}

private lemma kagome_directions_iff (p q : ℤ) :
    (p, q) ∈ kagome_directions ↔ p ^ 2 - p * q + q ^ 2 = 1 := by
  constructor
  · intro h
    simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h <;> cases h <;> norm_num
  · intro h
    rcases kagome_integer_unit p q h with h | h | h | h | h | h <;>
      obtain ⟨rfl, rfl⟩ := h <;> norm_num [kagome_directions]

/-- The candidate displacements for which `(p + d.1, q + d.2)` has an even component. -/
private def kagome_allowed (p q : ℤ) : Finset (ℤ × ℤ) :=
  kagome_directions.filter fun d => (p + d.1) % 2 = 0 ∨ (q + d.2) % 2 = 0

private lemma kagome_allowed_card (p q : ℤ) (h : p % 2 = 0 ∨ q % 2 = 0) :
    (kagome_allowed p q).card = 4 := by
  have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hp with hp | hp <;> rcases hq with hq | hq
  all_goals norm_num [kagome_allowed, kagome_directions, Finset.filter_insert,
    Int.add_emod, hp, hq] at h
  all_goals norm_num [kagome_allowed, kagome_directions, Finset.filter_insert,
    Finset.filter_singleton,
    Int.add_emod, hp, hq]

private lemma kagome_common_coordinates (p q r s : ℤ)
    (hu : p % 2 = 0 ∨ q % 2 = 0) (hv : r % 2 = 0 ∨ s % 2 = 0)
    (hadj : (r - p, s - q) ∈ kagome_directions) :
    ∃! w : ℤ × ℤ, (w.1 % 2 = 0 ∨ w.2 % 2 = 0) ∧
      (w.1 - p, w.2 - q) ∈ kagome_directions ∧
      (w.1 - r, w.2 - s) ∈ kagome_directions := by
  have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hadj
  rcases hadj with hd | hd | hd | hd | hd | hd
  · rcases hp with hp | hp
    · refine ⟨(p, q - 1), ?_, ?_⟩
      · simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      · rintro ⟨x, y⟩ hw
        simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hw ⊢
        omega
    · refine ⟨(p + 1, q + 1), ?_, ?_⟩
      · simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      · rintro ⟨x, y⟩ hw
        simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hw ⊢
        omega
  · rcases hp with hp | hp
    · refine ⟨(p, q + 1), ?_, ?_⟩
      · simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      · rintro ⟨x, y⟩ hw
        simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hw ⊢
        omega
    · refine ⟨(p - 1, q - 1), ?_, ?_⟩
      · simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      · rintro ⟨x, y⟩ hw
        simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hw ⊢
        omega
  · rcases hq with hq | hq
    · refine ⟨(p - 1, q), ?_, ?_⟩
      · simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      · rintro ⟨x, y⟩ hw
        simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hw ⊢
        omega
    · refine ⟨(p + 1, q + 1), ?_, ?_⟩
      · simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      · rintro ⟨x, y⟩ hw
        simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hw ⊢
        omega
  · rcases hq with hq | hq
    · refine ⟨(p + 1, q), ?_, ?_⟩
      · simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      · rintro ⟨x, y⟩ hw
        simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hw ⊢
        omega
    · refine ⟨(p - 1, q - 1), ?_, ?_⟩
      · simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      · rintro ⟨x, y⟩ hw
        simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hw ⊢
        omega
  · rcases hp with hp | hp
    · refine ⟨(p, q + 1), ?_, ?_⟩
      · simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      · rintro ⟨x, y⟩ hw
        simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hw ⊢
        omega
    · refine ⟨(p + 1, q), ?_, ?_⟩
      · simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      · rintro ⟨x, y⟩ hw
        simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hw ⊢
        omega
  · rcases hp with hp | hp
    · refine ⟨(p, q - 1), ?_, ?_⟩
      · simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      · rintro ⟨x, y⟩ hw
        simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hw ⊢
        omega
    · refine ⟨(p - 1, q), ?_, ?_⟩
      · simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      · rintro ⟨x, y⟩ hw
        simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hw ⊢
        omega

private lemma kagome_adj_dist {ℓ : ℝ} (hℓ : 0 < ℓ)
    (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) (u v : kagomeSites a₁ a₂) :
    (kagomeGraph ℓ a₁ a₂).Adj u v ↔ dist (u : EuclideanSpace ℝ (Fin 2)) v = ℓ := by
  rw [kagomeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa only [dist_comm] using h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    subst v
    simp only [dist_self] at h
    exact (ne_of_gt hℓ) h.symm

/-- The site obtained by applying an allowed doubled-coordinate displacement to `(p, q)`. -/
private noncomputable def kagome_neighbor_vertex (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (p q : ℤ) (d : kagome_allowed p q) : kagomeSites a₁ a₂ :=
  ⟨kagome_coordinate a₁ a₂ (p + d.val.1 : ℤ) (q + d.val.2 : ℤ),
    kagome_coordinate_mem a₁ a₂ _ _ (Finset.mem_filter.mp d.property).2⟩

open Classical in
/-- The finite set of sites obtained from all allowed displacements of `(p, q)`. -/
private noncomputable def kagome_neighbors (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) (p q : ℤ) :
    Finset (kagomeSites a₁ a₂) :=
  (kagome_allowed p q).attach.image (kagome_neighbor_vertex a₁ a₂ p q)

private lemma kagome_neighbor_vertex_injective {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3) (p q : ℤ) :
    Function.Injective (kagome_neighbor_vertex a₁ a₂ p q) := by
  intro d e h
  have hc := congrArg Subtype.val h
  change kagome_coordinate a₁ a₂ (p + d.val.1 : ℤ) (q + d.val.2 : ℤ) =
    kagome_coordinate a₁ a₂ (p + e.val.1 : ℤ) (q + e.val.2 : ℤ) at hc
  have hxy : (((p + d.val.1 : ℤ) : ℝ), ((q + d.val.2 : ℤ) : ℝ)) =
      (((p + e.val.1 : ℤ) : ℝ), ((q + e.val.2 : ℤ) : ℝ)) :=
    kagome_coordinate_injective hℓ ha₁ ha₂ hangle hc
  apply Subtype.ext
  apply Prod.ext
  · have hx := congrArg Prod.fst hxy
    change ((p + d.val.1 : ℤ) : ℝ) = ((p + e.val.1 : ℤ) : ℝ) at hx
    have heq : p + d.val.1 = p + e.val.1 := by exact_mod_cast hx
    omega
  · have hy := congrArg Prod.snd hxy
    change ((q + d.val.2 : ℤ) : ℝ) = ((q + e.val.2 : ℤ) : ℝ) at hy
    have heq : q + d.val.2 = q + e.val.2 := by exact_mod_cast hy
    omega

open Classical in
private lemma kagome_neighbors_eq {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3)
    (v : kagomeSites a₁ a₂) (p q : ℤ)
    (hv : (v : EuclideanSpace ℝ (Fin 2)) = kagome_coordinate a₁ a₂ p q) :
    (kagomeGraph ℓ a₁ a₂).neighborSet v = (kagome_neighbors a₁ a₂ p q : Set _) := by
  ext u
  change (kagomeGraph ℓ a₁ a₂).Adj v u ↔ u ∈ kagome_neighbors a₁ a₂ p q
  rw [kagome_adj_dist hℓ]
  constructor
  · intro h
    obtain ⟨r, s, hrs, hu⟩ := kagome_site_coordinates a₁ a₂ u
    rw [hv, hu, dist_comm] at h
    have hd := (kagome_distance_unit hℓ ha₁ ha₂ hangle r s p q).mp h
    have hdir : (r - p, s - q) ∈ kagome_directions := (kagome_directions_iff _ _).mpr hd
    have hall : (r - p, s - q) ∈ kagome_allowed p q := by
      simp only [kagome_allowed, Finset.mem_filter]
      exact ⟨hdir, by simpa using hrs⟩
    apply Finset.mem_image.mpr
    refine ⟨⟨(r - p, s - q), hall⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    simpa [kagome_neighbor_vertex] using hu.symm
  · intro h
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h
    have hdir := (Finset.mem_filter.mp d.property).1
    have hd := (kagome_directions_iff d.val.1 d.val.2).mp hdir
    rw [hv, dist_comm]
    change dist (kagome_coordinate a₁ a₂ (p + d.val.1 : ℤ) (q + d.val.2 : ℤ))
      (kagome_coordinate a₁ a₂ p q) = ℓ
    apply (kagome_distance_unit hℓ ha₁ ha₂ hangle (p + d.val.1) (q + d.val.2) p q).mpr
    simpa using hd

open Classical in
private lemma kagome_degree_four {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3)
    (v : kagomeSites a₁ a₂) : ((kagomeGraph ℓ a₁ a₂).neighborSet v).encard = 4 := by
  obtain ⟨p, q, hpq, hv⟩ := kagome_site_coordinates a₁ a₂ v
  rw [kagome_neighbors_eq hℓ ha₁ ha₂ hangle v p q hv,
    Set.encard_coe_eq_coe_finsetCard]
  simp only [kagome_neighbors, Finset.card_image_of_injective _
    (kagome_neighbor_vertex_injective hℓ ha₁ ha₂ hangle p q), Finset.card_attach,
    kagome_allowed_card p q hpq]
  norm_num

private lemma kagome_common_neighbor {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3)
    (u v : kagomeSites a₁ a₂) (h : (kagomeGraph ℓ a₁ a₂).Adj u v) :
    ∃! w, (kagomeGraph ℓ a₁ a₂).Adj u w ∧ (kagomeGraph ℓ a₁ a₂).Adj v w := by
  obtain ⟨p, q, hpq, hu⟩ := kagome_site_coordinates a₁ a₂ u
  obtain ⟨r, s, hrs, hv⟩ := kagome_site_coordinates a₁ a₂ v
  have hdist := (kagome_adj_dist hℓ a₁ a₂ u v).mp h
  rw [hu, hv, dist_comm] at hdist
  have hd := (kagome_directions_iff _ _).mpr
    ((kagome_distance_unit hℓ ha₁ ha₂ hangle r s p q).mp hdist)
  obtain ⟨w, ⟨hw, hwu, hwv⟩, huniq⟩ := kagome_common_coordinates p q r s hpq hrs hd
  let z : kagomeSites a₁ a₂ := ⟨kagome_coordinate a₁ a₂ w.1 w.2, kagome_coordinate_mem a₁ a₂ _ _ hw⟩
  have hz : (kagomeGraph ℓ a₁ a₂).Adj u z ∧ (kagomeGraph ℓ a₁ a₂).Adj v z := by
    constructor
    · rw [kagome_adj_dist hℓ, hu, dist_comm]
      exact (kagome_distance_unit hℓ ha₁ ha₂ hangle w.1 w.2 p q).mpr
        ((kagome_directions_iff _ _).mp hwu)
    · rw [kagome_adj_dist hℓ, hv, dist_comm]
      exact (kagome_distance_unit hℓ ha₁ ha₂ hangle w.1 w.2 r s).mpr
        ((kagome_directions_iff _ _).mp hwv)
  refine ⟨z, hz, ?_⟩
  intro z' hz'
  obtain ⟨x, y, hxy, hz'coord⟩ := kagome_site_coordinates a₁ a₂ z'
  have hzu := (kagome_adj_dist hℓ a₁ a₂ u z').mp hz'.1
  have hzv := (kagome_adj_dist hℓ a₁ a₂ v z').mp hz'.2
  rw [hu, hz'coord, dist_comm] at hzu
  rw [hv, hz'coord, dist_comm] at hzv
  have heq := huniq (x, y) ⟨hxy,
    (kagome_directions_iff _ _).mpr ((kagome_distance_unit hℓ ha₁ ha₂ hangle x y p q).mp hzu),
    (kagome_directions_iff _ _).mpr ((kagome_distance_unit hℓ ha₁ ha₂ hangle x y r s).mp hzv)⟩
  apply Subtype.ext
  change (z' : EuclideanSpace ℝ (Fin 2)) = kagome_coordinate a₁ a₂ w.1 w.2
  rw [hz'coord]
  exact congrArg (fun k : ℤ × ℤ => kagome_coordinate a₁ a₂ k.1 k.2) heq

private lemma kagome_triangle_pair {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) (s : Finset V) (hv : v ∈ s) (hs : G.IsNClique 3 s) :
    ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ s = {v, a, b} := by
  have herase := hs.erase_of_mem hv
  have hcard : (s.erase v).card = 2 := herase.card_eq
  obtain ⟨a, b, _hab, heq⟩ := Finset.card_eq_two.mp hcard
  have hset : s = {v, a, b} := by
    rw [← Finset.insert_erase hv, heq]
  rw [hset, G.is3Clique_triple_iff] at hs
  exact ⟨a, b, hs.1, hs.2.1, hs.2.2, hset⟩

open Classical in
private lemma kagome_triangles_of_neighbors {V : Type*} (G : SimpleGraph V) (v : V)
    (N : Finset V) (hcard : N.card = 4) (hN : G.neighborSet v = (N : Set V))
    (hcommon : ∀ a b, G.Adj a b → ∃! w, G.Adj a w ∧ G.Adj b w) :
    {s : Finset V | v ∈ s ∧ G.IsNClique 3 s}.encard = 2 := by
  have hmem : ∀ a, a ∈ N ↔ G.Adj v a := by
    intro a
    change a ∈ (N : Set V) ↔ _
    rw [← hN]
    rfl
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
  have hvu := (hmem u).mp hu
  obtain ⟨w, ⟨hvw, huw⟩, huniq⟩ := hcommon v u hvu
  have hw := (hmem w).mpr hvw
  have huwne : u ≠ w := huw.ne
  have hsmall : ({u, w} : Finset V).card = 2 := by simp [huwne]
  have hnot : ¬ N ⊆ ({u, w} : Finset V) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨x, hx, hxp⟩ := Finset.not_subset.mp hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxp
  have hxu : x ≠ u := hxp.1
  have hxw : x ≠ w := hxp.2
  have hvx := (hmem x).mp hx
  obtain ⟨y, ⟨hvy, hxy⟩, huniqx⟩ := hcommon v x hvx
  have hy := (hmem y).mpr hvy
  have hxyne : x ≠ y := hxy.ne
  have hyu : y ≠ u := by
    intro heq
    have hux : G.Adj u x := by simpa [heq] using hxy.symm
    have hxw' := huniq x ⟨hvx, hux⟩
    exact hxw hxw'
  have hyw : y ≠ w := by
    intro heq
    obtain ⟨z, hz, hzuniq⟩ := hcommon v w hvw
    have hu' := hzuniq u ⟨hvu, huw.symm⟩
    have hx' := hzuniq x ⟨hvx, by simpa [heq] using hxy.symm⟩
    exact hxu (hx'.trans hu'.symm)
  have hfour : ({u, w, x, y} : Finset V).card = 4 := by
    simp [huwne, hxyne, Ne.symm hxu, Ne.symm hxw,
      Ne.symm hyu, Ne.symm hyw]
  have hNset : N = {u, w, x, y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hu, hw, hx, hy⟩
    · omega
  have hcross : ∀ a b, G.Adj v a → G.Adj v b → G.Adj a b →
      ({v, a, b} : Finset V) = {v, u, w} ∨ ({v, a, b} : Finset V) = {v, x, y} := by
    intro a b hva hvb hab
    have ha := (hmem a).mpr hva
    rw [hNset] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha | ha
    · subst a
      have hb' := huniq b ⟨hvb, hab⟩
      subst b
      exact Or.inl rfl
    · subst a
      obtain ⟨z, hz, hzuniq⟩ := hcommon v w hvw
      have hu' := hzuniq u ⟨hvu, huw.symm⟩
      have hb' := hzuniq b ⟨hvb, hab⟩
      have hbu := hb'.trans hu'.symm
      rw [hbu]
      exact Or.inl (congrArg (fun t : Finset V => insert v t) (Finset.pair_comm w u))
    · subst a
      have hb' := huniqx b ⟨hvb, hab⟩
      subst b
      exact Or.inr rfl
    · subst a
      obtain ⟨z, hz, hzuniq⟩ := hcommon v y hvy
      have hx' := hzuniq x ⟨hvx, hxy.symm⟩
      have hb' := hzuniq b ⟨hvb, hab⟩
      have hbx := hb'.trans hx'.symm
      rw [hbx]
      exact Or.inr (congrArg (fun t : Finset V => insert v t) (Finset.pair_comm y x))
  have ht₁ : v ∈ ({v, u, w} : Finset V) ∧ G.IsNClique 3 {v, u, w} :=
    ⟨by simp, G.is3Clique_triple_iff.mpr ⟨hvu, hvw, huw⟩⟩
  have ht₂ : v ∈ ({v, x, y} : Finset V) ∧ G.IsNClique 3 {v, x, y} :=
    ⟨by simp, G.is3Clique_triple_iff.mpr ⟨hvx, hvy, hxy⟩⟩
  have hneq : ({v, u, w} : Finset V) ≠ {v, x, y} := by
    intro heq
    have hux : u ∈ ({v, x, y} : Finset V) := heq ▸ (by simp : u ∈ ({v, u, w} : Finset V))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hux
    rcases hux with huv | hux | huy
    · exact hvu.ne huv.symm
    · exact hxu hux.symm
    · exact hyu huy.symm
  have hset : {s : Finset V | v ∈ s ∧ G.IsNClique 3 s} =
      ({({v, u, w} : Finset V), {v, x, y}} : Finset (Finset V)) := by
    ext s
    constructor
    · rintro ⟨hvs, hs⟩
      obtain ⟨a, b, hva, hvb, hab, rfl⟩ := kagome_triangle_pair G v s hvs hs
      simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using
        hcross a b hva hvb hab
    · intro hs
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact ht₁
      · exact ht₂
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  simp [hneq]

/-- Continuous linear pullback `ψ ↦ ψ ∘ f` of complex `ℓ²` functions along an injection. -/
private noncomputable def kagome_pullback {V W : Type*} (f : V → W)
    (hf : Function.Injective f) : ℓ²(W, ℂ) →L[ℂ] ℓ²(V, ℂ) := by
  let F : ℓ²(W, ℂ) →ₗ[ℂ] ℓ²(V, ℂ) :=
    { toFun := fun ψ => ⟨fun v => ψ (f v),
        (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
          (((lp.memℓp ψ).summable (by norm_num)).comp_injective hf)⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  refine F.mkContinuous 1 fun ψ => ?_
  simp only [one_mul]
  apply lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg ψ)
  rw [lp.norm_rpow_eq_tsum (by norm_num)]
  exact tsum_comp_le_tsum_of_inj ((lp.memℓp ψ).summable (by norm_num))
    (fun v => Real.rpow_nonneg (norm_nonneg (ψ v)) _) hf

open Classical in
/-- A complex `ℓ²` function on `S`, extended by zero outside `S`. -/
private noncomputable def kagome_extend_fun {V : Type*} (S : Set V)
    (ψ : ℓ²(S, ℂ)) (v : V) : ℂ := if h : v ∈ S then ψ ⟨v, h⟩ else 0

private lemma kagome_extend_mem {V : Type*} (S : Set V) (ψ : ℓ²(S, ℂ)) :
    Memℓp (kagome_extend_fun S ψ) 2 := by
  classical
  have hsub : Summable ((fun v => ‖kagome_extend_fun S ψ v‖ ^ (2 : ENNReal).toReal) ∘
      (Subtype.val : S → V)) := by
    simpa [Function.comp_def, kagome_extend_fun] using
      (lp.memℓp ψ).summable (by norm_num)
  have hind : S.indicator (fun v => ‖kagome_extend_fun S ψ v‖ ^ (2 : ENNReal).toReal) =
      fun v => ‖kagome_extend_fun S ψ v‖ ^ (2 : ENNReal).toReal := by
    funext v
    by_cases h : v ∈ S <;> simp [Set.indicator, kagome_extend_fun, h]
  apply (memℓp_gen_iff (by norm_num)).mpr
  rw [← hind]
  exact summable_subtype_iff_indicator.mp hsub

/-- Zero extension from `ℓ²(S, ℂ)` to `ℓ²(V, ℂ)` as a continuous linear map. -/
private noncomputable def kagome_extend {V : Type*} (S : Set V) :
    ℓ²(S, ℂ) →L[ℂ] ℓ²(V, ℂ) := by
  classical
  let F : ℓ²(S, ℂ) →ₗ[ℂ] ℓ²(V, ℂ) :=
    { toFun := fun ψ => ⟨kagome_extend_fun S ψ, kagome_extend_mem S ψ⟩
      map_add' := fun ψ φ => by
        ext v
        change kagome_extend_fun S (ψ + φ) v =
          kagome_extend_fun S ψ v + kagome_extend_fun S φ v
        by_cases h : v ∈ S <;> simp [kagome_extend_fun, h]
      map_smul' := fun c ψ => by
        ext v
        change kagome_extend_fun S (c • ψ) v = c • kagome_extend_fun S ψ v
        by_cases h : v ∈ S <;> simp [kagome_extend_fun, h] }
  refine F.mkContinuous 1 fun ψ => ?_
  simp only [one_mul]
  apply lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg ψ)
  rw [lp.norm_rpow_eq_tsum (by norm_num)]
  have hind : S.indicator (fun v => ‖kagome_extend_fun S ψ v‖ ^ (2 : ENNReal).toReal) =
      fun v => ‖kagome_extend_fun S ψ v‖ ^ (2 : ENNReal).toReal := by
    funext v
    by_cases h : v ∈ S <;> simp [Set.indicator, kagome_extend_fun, h]
  change (∑' v, ‖kagome_extend_fun S ψ v‖ ^ (2 : ENNReal).toReal) ≤ _
  rw [← hind, ← tsum_subtype]
  simp [kagome_extend_fun]

/-- The partial shift sending `ψ` to `v ↦ ψ(v + d)` when `v + d` is a site,
and to zero otherwise. -/
private noncomputable def kagome_shift (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (d : EuclideanSpace ℝ (Fin 2)) :
    ℓ²(kagomeSites a₁ a₂, ℂ) →L[ℂ] ℓ²(kagomeSites a₁ a₂, ℂ) := by
  let S : Set (kagomeSites a₁ a₂) := {v | (v : EuclideanSpace ℝ (Fin 2)) + d ∈ kagomeSites a₁ a₂}
  let f : S → kagomeSites a₁ a₂ := fun v => ⟨(v.val : EuclideanSpace ℝ (Fin 2)) + d, v.property⟩
  have hf : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply Subtype.ext
    exact add_right_cancel (congrArg Subtype.val h)
  exact (kagome_extend S).comp (kagome_pullback f hf)

open Classical in
private lemma kagome_shift_apply (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (d : EuclideanSpace ℝ (Fin 2)) (ψ : ℓ²(kagomeSites a₁ a₂, ℂ))
    (v : kagomeSites a₁ a₂) :
    kagome_shift a₁ a₂ d ψ v = if h : (v : EuclideanSpace ℝ (Fin 2)) + d ∈ kagomeSites a₁ a₂
      then ψ ⟨(v : EuclideanSpace ℝ (Fin 2)) + d, h⟩ else 0 := by
  classical
  rfl

open Classical in
private lemma kagome_shift_single (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (d : EuclideanSpace ℝ (Fin 2)) (v w : kagomeSites a₁ a₂) (c : ℂ) :
    kagome_shift a₁ a₂ d (lp.single 2 w c) v =
      if (v : EuclideanSpace ℝ (Fin 2)) + d = (w : EuclideanSpace ℝ (Fin 2)) then c else 0 := by
  rw [kagome_shift_apply]
  by_cases h : (v : EuclideanSpace ℝ (Fin 2)) + d ∈ kagomeSites a₁ a₂
  · rw [dite_eq_left h]
    by_cases heq : (v : EuclideanSpace ℝ (Fin 2)) + d = (w : EuclideanSpace ℝ (Fin 2))
    · simp [heq]
    · have hs : w ≠ (⟨(v : EuclideanSpace ℝ (Fin 2)) + d, h⟩ : kagomeSites a₁ a₂) := by
        intro hs
        exact heq (congrArg Subtype.val hs.symm)
      simp [heq, lp.single_apply, hs]
  · rw [dite_eq_right h]
    have heq : (v : EuclideanSpace ℝ (Fin 2)) + d ≠ (w : EuclideanSpace ℝ (Fin 2)) := by
      intro heq
      apply h
      simpa only [heq] using w.property
    simp [heq]

private lemma kagome_shift_adjoint (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (d : EuclideanSpace ℝ (Fin 2)) :
    ContinuousLinearMap.adjoint (kagome_shift a₁ a₂ d) = kagome_shift a₁ a₂ (-d) := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num)
  intro w
  apply ContinuousLinearMap.ext
  intro c
  apply lp.ext
  funext v
  change ContinuousLinearMap.adjoint (kagome_shift a₁ a₂ d) (lp.single 2 w c) v =
    kagome_shift a₁ a₂ (-d) (lp.single 2 w c) v
  have hi := ContinuousLinearMap.adjoint_inner_right (kagome_shift a₁ a₂ d)
    (lp.single 2 v (1 : ℂ)) (lp.single 2 w c)
  rw [lp.inner_single_left, lp.inner_single_right] at hi
  simp only [RCLike.inner_apply, map_one, mul_one] at hi
  rw [hi, kagome_shift_single, kagome_shift_single]
  have heq : ((w : EuclideanSpace ℝ (Fin 2)) + d = (v : EuclideanSpace ℝ (Fin 2))) ↔
      ((v : EuclideanSpace ℝ (Fin 2)) + -d = (w : EuclideanSpace ℝ (Fin 2))) := by
    constructor
    · intro h
      rw [← h, add_neg_cancel_right]
    · intro h
      rw [← h, neg_add_cancel_right]
  by_cases h : (w : EuclideanSpace ℝ (Fin 2)) + d = (v : EuclideanSpace ℝ (Fin 2))
  · simp [h, heq.mp h]
  · have hn := mt heq.mpr h
    simp [h, hn]

/-- The sum of the six candidate nearest-neighbour partial shifts. -/
private noncomputable def kagome_adjacency (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    ℓ²(kagomeSites a₁ a₂, ℂ) →L[ℂ] ℓ²(kagomeSites a₁ a₂, ℂ) :=
  ∑ d ∈ kagome_directions, kagome_shift a₁ a₂ (kagome_coordinate a₁ a₂ d.1 d.2)

private lemma kagome_directions_neg (d : ℤ × ℤ) (hd : d ∈ kagome_directions) :
    (-d.1, -d.2) ∈ kagome_directions := by
  obtain ⟨p, q⟩ := d
  simp only [kagome_directions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hd
  rcases hd with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
    norm_num [kagome_directions]

private lemma kagome_adjacency_selfAdjoint (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    IsSelfAdjoint (kagome_adjacency a₁ a₂) := by
  change star (kagome_adjacency a₁ a₂) = kagome_adjacency a₁ a₂
  simp only [ContinuousLinearMap.star_eq_adjoint, kagome_adjacency, map_sum, kagome_shift_adjoint]
  apply Finset.sum_bij (fun (d : ℤ × ℤ) _ => (-d.1, -d.2))
  · intro d hd
    exact kagome_directions_neg d hd
  · intro d hd e he hde
    have hx := congrArg Prod.fst hde
    have hy := congrArg Prod.snd hde
    exact Prod.ext (neg_injective hx) (neg_injective hy)
  · intro d hd
    refine ⟨(-d.1, -d.2), kagome_directions_neg d hd, ?_⟩
    simp
  · intro d hd
    congr 1
    dsimp [kagome_coordinate]
    simp only [Int.cast_neg]
    module

private lemma kagome_adj_displacement {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3)
    (u v : kagomeSites a₁ a₂) : (kagomeGraph ℓ a₁ a₂).Adj u v ↔
      ∃ d : ℤ × ℤ, d ∈ kagome_directions ∧ (v : EuclideanSpace ℝ (Fin 2)) =
        (u : EuclideanSpace ℝ (Fin 2)) + kagome_coordinate a₁ a₂ d.1 d.2 := by
  obtain ⟨p, q, hpq, hu⟩ := kagome_site_coordinates a₁ a₂ u
  rw [kagome_adj_dist hℓ]
  constructor
  · intro h
    obtain ⟨r, s, hrs, hv⟩ := kagome_site_coordinates a₁ a₂ v
    rw [hu, hv, dist_comm] at h
    refine ⟨(r - p, s - q), (kagome_directions_iff _ _).mpr
      ((kagome_distance_unit hℓ ha₁ ha₂ hangle r s p q).mp h), ?_⟩
    rw [hu, hv]
    simp only [kagome_coordinate, Int.cast_sub]
    module
  · rintro ⟨d, hd, hv⟩
    have hc : kagome_coordinate a₁ a₂ p q + kagome_coordinate a₁ a₂ d.1 d.2 =
        kagome_coordinate a₁ a₂ (p + d.1 : ℤ) (q + d.2 : ℤ) := by
      simp only [kagome_coordinate, Int.cast_add]
      module
    rw [hv, hu, hc, dist_comm]
    exact (kagome_distance_unit hℓ ha₁ ha₂ hangle (p + d.1) (q + d.2) p q).mpr
      (by simpa using (kagome_directions_iff _ _).mp hd)

private lemma kagome_integer_coordinate_injective {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3) :
    Function.Injective (fun d : ℤ × ℤ => kagome_coordinate a₁ a₂ d.1 d.2) := by
  intro d e h
  have hxy : ((d.1 : ℝ), (d.2 : ℝ)) = ((e.1 : ℝ), (e.2 : ℝ)) :=
    kagome_coordinate_injective hℓ ha₁ ha₂ hangle h
  apply Prod.ext
  · have hx : (d.1 : ℝ) = (e.1 : ℝ) := congrArg Prod.fst hxy
    exact_mod_cast hx
  · have hy : (d.2 : ℝ) = (e.2 : ℝ) := congrArg Prod.snd hxy
    exact_mod_cast hy

open Classical in
private lemma kagome_adjacency_single {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3)
    (v w : kagomeSites a₁ a₂) (c : ℂ) :
    kagome_adjacency a₁ a₂ (lp.single 2 w c) v =
      if (kagomeGraph ℓ a₁ a₂).Adj v w then c else 0 := by
  simp only [kagome_adjacency, sum_apply, lp.coeFn_sum, Finset.sum_apply]
  by_cases h : (kagomeGraph ℓ a₁ a₂).Adj v w
  · rw [ite_eq_left h]
    obtain ⟨d, hd, heq⟩ := (kagome_adj_displacement hℓ ha₁ ha₂ hangle v w).mp h
    rw [Finset.sum_eq_single d]
    · simp [kagome_shift_single, heq]
    · intro e he hne
      rw [kagome_shift_single]
      have hneq : (v : EuclideanSpace ℝ (Fin 2)) + kagome_coordinate a₁ a₂ e.1 e.2 ≠
          (w : EuclideanSpace ℝ (Fin 2)) := by
        intro h'
        apply hne
        apply kagome_integer_coordinate_injective hℓ ha₁ ha₂ hangle
        exact add_left_cancel (h'.trans heq)
      simp only [ite_eq_right hneq]
    · intro hnot
      exact (hnot hd).elim
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro d hd
    rw [kagome_shift_single]
    have hneq : (v : EuclideanSpace ℝ (Fin 2)) + kagome_coordinate a₁ a₂ d.1 d.2 ≠
        (w : EuclideanSpace ℝ (Fin 2)) := by
      intro h'
      exact h ((kagome_adj_displacement hℓ ha₁ ha₂ hangle v w).mpr ⟨d, hd, h'.symm⟩)
    simp only [ite_eq_right hneq]

open Classical in
private lemma kagome_adjacency_apply {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3)
    (ψ : ℓ²(kagomeSites a₁ a₂, ℂ)) (v : kagomeSites a₁ a₂) :
    kagome_adjacency a₁ a₂ ψ v =
      ∑' u : (kagomeGraph ℓ a₁ a₂).neighborSet v, ψ (u : kagomeSites a₁ a₂) := by
  obtain ⟨p, q, hpq, hv⟩ := kagome_site_coordinates a₁ a₂ v
  let N := kagome_neighbors a₁ a₂ p q
  have hN := kagome_neighbors_eq hℓ ha₁ ha₂ hangle v p q hv
  have hclm : (lp.evalCLM ℂ (fun _ : kagomeSites a₁ a₂ => ℂ) 2 v).comp
      (kagome_adjacency a₁ a₂) =
      ∑ u ∈ N, lp.evalCLM ℂ (fun _ : kagomeSites a₁ a₂ => ℂ) 2 u := by
    apply lp.ext_continuousLinearMap (by norm_num)
    intro w
    apply ContinuousLinearMap.ext
    intro c
    simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, sum_apply]
    change kagome_adjacency a₁ a₂ (lp.single 2 w c) v =
      ∑ u ∈ N, (lp.single 2 w c : ℓ²(kagomeSites a₁ a₂, ℂ)) u
    rw [kagome_adjacency_single hℓ ha₁ ha₂ hangle]
    have hw : w ∈ N ↔ (kagomeGraph ℓ a₁ a₂).Adj v w := by
      change w ∈ (kagome_neighbors a₁ a₂ p q : Set (kagomeSites a₁ a₂)) ↔ _
      rw [← hN]
      rfl
    by_cases h : (kagomeGraph ℓ a₁ a₂).Adj v w
    · simp [lp.single_apply, Pi.single_apply, h, hw.mpr h]
    · have hn : w ∉ N := mt hw.mp h
      simp [lp.single_apply, Pi.single_apply, h, hn]
  have ha := congrArg (fun F => F ψ) hclm
  simp only [ContinuousLinearMap.comp_apply, sum_apply] at ha
  change kagome_adjacency a₁ a₂ ψ v = ∑ u ∈ N, ψ u at ha
  rw [ha, hN, tsum_subtype]
  have hz : ∀ u ∉ N, (N : Set (kagomeSites a₁ a₂)).indicator (fun u => ψ u) u = 0 := by
    intro u hu
    simp [hu]
  rw [(hasSum_sum_of_ne_finset_zero hz).tsum_eq]
  apply Finset.sum_congr rfl
  intro u hu
  simp [hu]

open Classical in
private lemma kagome_neighbor_single {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v w : V) :
    ∑' u : G.neighborSet v, (lp.single 2 w (1 : ℂ) : ℓ²(V, ℂ)) (u : V) =
      if G.Adj v w then 1 else 0 := by
  by_cases h : G.Adj v w
  · rw [ite_eq_left h]
    let u : G.neighborSet v := ⟨w, h⟩
    rw [tsum_eq_single u]
    · simp [u]
    · intro u' hne
      have hw : w ≠ (u' : V) := by
        intro heq
        apply hne
        exact Subtype.ext heq.symm
      simp [lp.single_apply, hw]
  · rw [ite_eq_right h]
    have hz : ∀ u : G.neighborSet v,
        (lp.single 2 w (1 : ℂ) : ℓ²(V, ℂ)) (u : V) = 0 := by
      intro u
      have hw : w ≠ (u : V) := by
        intro heq
        exact h (heq ▸ u.property)
      simp [lp.single_apply, hw]
    simp only [hz, tsum_zero]

open Classical in
private lemma kagome_matrix_elements {V : Type*} [DecidableEq V] (G : SimpleGraph V) (t : ℝ)
    (H : ℓ²(V, ℂ) →L[ℂ] ℓ²(V, ℂ))
    (hH : ∀ (ψ : ℓ²(V, ℂ)) (v : V),
      H ψ v = -(t : ℂ) * ∑' u : G.neighborSet v, ψ (u : V))
    (n : ℕ) (f : Fin n → V) (i j : Fin n) :
    ⟪lp.single 2 (f i) (1 : ℂ), H (lp.single 2 (f j) (1 : ℂ))⟫_ℂ =
      ((huckelMatrix 0 (-t) (G.comap f) i j : ℝ) : ℂ) := by
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, hH,
    kagome_neighbor_single]
  by_cases h : G.Adj (f i) (f j) <;>
    simp [huckelMatrix, SimpleGraph.adjMatrix_apply, SimpleGraph.comap_adj, h]

open Classical in
/-- **Kagome nearest-neighbour tight-binding model.** Let `a₁, a₂ ∈ ℝ²` have equal length
`2ℓ > 0` and enclose the angle `120°` (`2π / 3`), let `a₃ = -a₁ - a₂`, and let `Λ` be the
triangular lattice they span. The kagome lattice has the sites `Λ ∪ (Λ + a₁ / 2) ∪ (Λ - a₂ / 2)`
(`kagomeSites a₁ a₂`), two sites being nearest neighbours when their distance is `ℓ`
(`kagomeGraph ℓ a₁ a₂`). Then:

1. every site has exactly four nearest neighbours, and the bonds form corner-sharing triangles:
   each bond lies in exactly one triangle (its two ends have exactly one common neighbour), and
   each site lies in exactly two triangles;
2. for real hopping `t` there is a bounded self-adjoint operator `H` on `ℓ²` of the sites (one
   spin component; the spinful model acts in the same way on each spin) with
   `(H ψ)(v) = -t ∑_{u ∼ v} ψ(u)`;
3. on a finite set of sites, enumerated injectively by `f : Fin n → sites`, with the induced
   bonds, the matrix `⟪δ_{f i}, H δ_{f j}⟫` of `H` is the Hückel matrix `huckelMatrix 0 (-t)` of
   the induced graph, that is, `α = 0` and `β = -t`.

The sum over the neighbours is written as a `tsum`; by the first clause it is a sum of four
terms.

Sources: M. G. Yamada, T. Soejima, N. Tsuji, D. Hirai, M. Dincă and H. Aoki, *First-principles
design of a half-filled flat band of the kagome lattice in two-dimensional metal-organic
frameworks*, Phys. Rev. B 94, 081102(R) (2016), https://doi.org/10.1103/PhysRevB.94.081102,
arXiv:1510.00164v3, Eq. (1) with `t₁ = t`, `t₂ = 0`, and Fig. 1(c); D. L. Bergman, C. Wu and
L. Balents, *Band touching from real-space topology in frustrated hopping models*, Phys. Rev. B
78, 125104 (2008), https://doi.org/10.1103/PhysRevB.78.125104, arXiv:0803.3628v2, Eq. (1) and
Fig. 1. -/
public theorem kagome_tightBinding {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3) (t : ℝ) :
    let G := kagomeGraph ℓ a₁ a₂
    ((∀ v, (G.neighborSet v).encard = 4) ∧
      (∀ u v, G.Adj u v → ∃! w, G.Adj u w ∧ G.Adj v w) ∧
      ∀ v, {s : Finset (kagomeSites a₁ a₂) | v ∈ s ∧ G.IsNClique 3 s}.encard = 2) ∧
    ∃ H : ℓ²(kagomeSites a₁ a₂, ℂ) →L[ℂ] ℓ²(kagomeSites a₁ a₂, ℂ), IsSelfAdjoint H ∧
      (∀ (ψ : ℓ²(kagomeSites a₁ a₂, ℂ)) (v : kagomeSites a₁ a₂),
        H ψ v = -(t : ℂ) * ∑' u : G.neighborSet v, ψ (u : kagomeSites a₁ a₂)) ∧
      ∀ (n : ℕ) (f : Fin n → kagomeSites a₁ a₂), Function.Injective f →
        ∀ (i j : Fin n),
          ⟪lp.single 2 (f i) (1 : ℂ), H (lp.single 2 (f j) (1 : ℂ))⟫_ℂ =
            ((huckelMatrix 0 (-t) (G.comap f) i j : ℝ) : ℂ)
    := by
  refine ⟨⟨kagome_degree_four hℓ ha₁ ha₂ hangle,
    kagome_common_neighbor hℓ ha₁ ha₂ hangle, ?_⟩, ?_⟩
  · intro v
    obtain ⟨p, q, hpq, hv⟩ := kagome_site_coordinates a₁ a₂ v
    apply kagome_triangles_of_neighbors (kagomeGraph ℓ a₁ a₂) v
      (kagome_neighbors a₁ a₂ p q)
    · simp only [kagome_neighbors, Finset.card_image_of_injective _
        (kagome_neighbor_vertex_injective hℓ ha₁ ha₂ hangle p q), Finset.card_attach,
        kagome_allowed_card p q hpq]
    · exact kagome_neighbors_eq hℓ ha₁ ha₂ hangle v p q hv
    · exact kagome_common_neighbor hℓ ha₁ ha₂ hangle
  · let H : ℓ²(kagomeSites a₁ a₂, ℂ) →L[ℂ] ℓ²(kagomeSites a₁ a₂, ℂ) :=
      -(t : ℂ) • kagome_adjacency a₁ a₂
    have hH : ∀ (ψ : ℓ²(kagomeSites a₁ a₂, ℂ)) (v : kagomeSites a₁ a₂),
        H ψ v = -(t : ℂ) * ∑' u : (kagomeGraph ℓ a₁ a₂).neighborSet v,
          ψ (u : kagomeSites a₁ a₂) := by
      intro ψ v
      simp only [H, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        kagome_adjacency_apply hℓ ha₁ ha₂ hangle]
    refine ⟨H, ?_, hH, ?_⟩
    · exact (show IsSelfAdjoint (-(t : ℂ)) by simp [isSelfAdjoint_iff]).smul
        (kagome_adjacency_selfAdjoint a₁ a₂)
    · intro n f _hf i j
      exact kagome_matrix_elements (kagomeGraph ℓ a₁ a₂) t H hH n f i j

end WantedExt.Physics
