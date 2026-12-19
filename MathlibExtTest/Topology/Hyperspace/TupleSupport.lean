/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Hyperspace.TupleSupport
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic

open Set Filter Topology TopologicalSpace FiniteVietoris
open scoped OnePoint

namespace TupleSupportTest

attribute [local instance] TopologicalSpace.vietoris

private abbrev z : OnePoint ℕ := OnePoint.some 0
private def repeatsLimit : Fin 3 → OnePoint ℕ := ![∞, ∞, z]
private def repeatsZero : Fin 3 → OnePoint ℕ := ![∞, z, z]

-- These two maps to the same point of the target have different behavior on neighborhoods.
example : support repeatsLimit = support repeatsZero ∧
    map support (𝓝 repeatsLimit) = 𝓝 (support repeatsLimit) ∧
    map support (𝓝 repeatsZero) ≠ 𝓝 (support repeatsZero) := by
  have eq₁ : range repeatsLimit = {∞, z} := by simp [repeatsLimit, pair_comm]
  have eq₂ : range repeatsZero = {∞, z} := by simp [repeatsZero, pair_comm]
  have left : repeatsLimit ⁻¹' {∞} = {0,1} := by
    ext i; fin_cases i <;> simp [repeatsLimit, z]
  have right : repeatsZero ⁻¹' {∞} = {0} := by
    ext i; fin_cases i <;> simp [repeatsZero, z]
  have hz : IsOpen ({z} : Set (OnePoint ℕ)) := by
    simpa using OnePoint.isOpenMap_coe _ (isOpen_discrete ({0} : Set ℕ))
  have hinf : ¬ IsOpen ({∞} : Set (OnePoint ℕ)) := by
    intro h; have hc := ((OnePoint.isOpen_iff_of_mem' (mem_singleton ∞)).mp h).1
    have he : (OnePoint.some ⁻¹' ({∞} : Set (OnePoint ℕ))) = ∅ := by ext; simp
    rw [he, compl_empty, isCompact_iff_finite] at hc; exact infinite_univ hc
  refine ⟨Subtype.ext (eq₁.trans eq₂.symm), (open_at_iff _).mpr ?_, ?_⟩
  · intro a ha h; rw [eq₁] at ha; rcases ha with rfl | rfl
    · rw [eq₁, left, ncard_pair (by simp [z]), ncard_pair (by decide)]
    · exact (h hz).elim
  · intro h; have hc := (open_at_iff _).mp h ∞ (eq₂.symm ▸ mem_insert _ _) hinf
    rw [eq₂, right, ncard_pair (by simp [z]), ncard_singleton] at hc; omega

-- On the collision-free stratum there is one slot at every value, and no spare slots.
example {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ} [NeZero n]
    (t : Fin n → X) (ht : Function.Injective t) : map support (𝓝 t) = 𝓝 (support t) := by
  apply (open_at_iff _).mpr; intro a ha _
  have hp : (t ⁻¹' {a}).Nonempty := by obtain ⟨i, hi⟩ := ha; exact ⟨i,hi⟩
  rw [ncard_range_of_injective ht, Nat.card_fin]; have := hp.ncard_pos (t ⁻¹' {a}).toFinite; omega

-- At degree two equality of supports is exactly equality as native unordered pairs.
-- This includes the collision diagonal, and identifies the quotient relation in the circle test.
example {X : Type*} (a b c d : X) : support ![a,b] = support ![c,d] ↔ s(a,b) = s(c,d) := by
  calc
    _ ↔ range ![a,b] = range ![c,d] := Subtype.ext_iff
    _ ↔ (s(a,b) : Set X) = (s(c,d) : Set X) := by simp [pair_comm]
    _ ↔ _ := SetLike.coe_set_eq

example : IsOpenMap (support (X := Circle) (n := 2)) ∧
    IsQuotientMap (support (X := Circle) (n := 2)) :=
  ⟨open_map_iff.mpr (.inl (by decide)), proper_quotient.2⟩

-- Compactness of the base is not needed for properness, and properness does not give openness.
example : IsProperMap (support (X := ℝ) (n := 3)) ∧ ¬ IsOpenMap (support (X := ℝ) (n := 3)) := by
  refine ⟨proper_quotient.1, fun h ↦ ?_⟩
  have hd := (open_map_iff.mp h).resolve_left (by decide)
  exact not_isOpen_singleton (0 : ℝ) (isOpen_discrete _)

end TupleSupportTest
