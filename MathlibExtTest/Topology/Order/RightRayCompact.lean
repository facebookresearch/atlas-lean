/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Order.RightRayCompact
import Mathlib.Topology.UnitInterval
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

open Set Topology WithUpper
open scoped unitInterval NNReal

namespace RightRayCompactTest

-- The actual (unbounded) arrow uses all strict right rays, not half-open intervals.
example (s : Set (WithUpper ℝ≥0)) : IsCompact s ↔ s = ∅ ∨ ∃ a, IsLeast s a :=
  RightRayCompact.line_iff s

private def anti (t : I) : Bool → I := fun b ↦ if b then t else σ t
private def ray (t : I) (b : Bool) : WithUpper I := toUpper (anti t b)

private lemma anti_cont : Continuous anti := by
  apply continuous_pi; intro b; cases b
  · exact unitInterval.continuous_symm
  · exact continuous_id

private lemma ray_cont : Continuous ray := continuous_pi fun b ↦
  continuous_toUpper.comp ((continuous_apply b).comp anti_cont)

private lemma anti_le {s t : I} : anti s ≤ anti t ↔ s = t := by
  refine ⟨fun h ↦ le_antisymm (h true) (unitInterval.symm_le_symm.mp (h false)), ?_⟩
  rintro rfl; exact le_rfl

-- Every point on the full compact antidiagonal is minimal: no finite subset is coinitial.
example : IsCompact (range ray) ∧
    ¬ ∃ F : Finset (Bool → WithUpper I), (↑F : Set _) ⊆ range ray ∧
      ∀ x ∈ range ray, ∃ y ∈ F, y ≤ x := by
  refine ⟨isCompact_range ray_cont, ?_⟩
  rintro ⟨F, hF, h⟩
  have sub : range ray ⊆ (F : Set _) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨y, hy, hyt⟩ := h _ (mem_range_self t)
    obtain ⟨s, rfl⟩ := hF hy
    exact (anti_le.mp hyt) ▸ hy
  have hinj : Function.Injective ray := fun _ _ eq ↦ anti_le.mp eq.le
  let : Infinite I := Icc.infinite (zero_lt_one : (0 : ℝ) < 1)
  exact (infinite_range_of_injective hinj).not_finite (F.finite_toSet.subset sub)

private noncomputable def mid : I := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable def cut : Set (Bool → WithUpper I) := ray '' {mid}ᶜ

-- After removing the midpoint both projections still have a minimum, but compactness fails.
example : (∀ b, IsCompact ((fun x : Bool → WithUpper I ↦ x b) '' cut)) ∧ ¬ IsCompact cut := by
  constructor
  · intro b
    apply (RightRayCompact.line_iff _).mpr
    right; refine ⟨toUpper (0 : I), ?_, fun _ _ ↦ (bot_le : (0 : I) ≤ _)⟩
    cases b
    · exact ⟨ray 1, ⟨1, by norm_num [mid, Set.mem_compl_iff, Subtype.ext_iff], rfl⟩,
        by simp [ray, anti]⟩
    · exact ⟨ray 0, ⟨0, by norm_num [mid, Set.mem_compl_iff, Subtype.ext_iff], rfl⟩, rfl⟩
  · intro hc
    have hclosed := ((RightRayCompact.product_iff (L := fun _ : Bool ↦ I) cut).mp hc).preimage
      anti_cont
    have eq : anti ⁻¹' (upperClosure ((fun (x : Bool → WithUpper I) i ↦ ofUpper (x i)) '' cut) :
        Set (Bool → I)) = {mid}ᶜ := by
      ext t; constructor
      · rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, hst⟩; exact (anti_le.mp hst) ▸ hs
      · intro ht; exact ⟨anti t, ⟨ray t, ⟨t, ht, rfl⟩, rfl⟩, le_rfl⟩
    rw [eq] at hclosed
    have hmid : mid ∈ closure ({mid}ᶜ : Set I) := (dense_compl_singleton mid) mid
    exact (hclosed.closure_eq ▸ hmid) rfl

-- In two unbounded arrows even a closed upward set can fail compactness.
private def region : Set (Bool → ℝ≥0) := {x | 1 ≤ x false * x true}

example : IsClosed (upperClosure region : Set (Bool → ℝ≥0)) ∧
    ¬ IsCompact ((fun (x : Bool → ℝ≥0) b ↦ toUpper (x b)) '' region) := by
  have hup : IsUpperSet region := by
    intro x y h hx
    change 1 ≤ x false * x true at hx
    change 1 ≤ y false * y true
    exact hx.trans (mul_le_mul (h false) (h true) bot_le bot_le)
  rw [hup.upperClosure]
  refine ⟨isClosed_le continuous_const ((continuous_apply false).mul (continuous_apply true)), ?_⟩
  intro hc
  let S := (fun (x : Bool → ℝ≥0) b ↦ toUpper (x b)) '' region
  let P := (fun x : Bool → WithUpper ℝ≥0 ↦ x true) '' S
  have pos {x : WithUpper ℝ≥0} (hx : x ∈ P) : 0 < ofUpper x := by
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
    by_contra! h
    have he : p true = 0 := le_antisymm h zero_le
    change 1 ≤ p false * p true at hp; simp [he] at hp
  have mem {t : ℝ≥0} (ht : 0 < t) : toUpper t ∈ P := by
    let p : Bool → ℝ≥0 := fun b ↦ if b then t else t⁻¹
    have hp : p ∈ region := by change 1 ≤ t⁻¹ * t; simp [ht.ne']
    exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  obtain ⟨a, ha, hle⟩ := (hc.image (continuous_apply true)).exists_isLeast
    (show P.Nonempty from ⟨_, mem (t := 1) zero_lt_one⟩)
  have hpos := pos ha
  exact (not_le.mpr (half_lt_self hpos)) (hle (mem (half_pos hpos)))

end RightRayCompactTest
