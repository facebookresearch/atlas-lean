/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.RCC8
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.DenselyOrdered

open Cslib.Modal.RCC8
open scoped Cslib.Logic

namespace RCC8Test

private def interval (a b : ℝ) (h : a < b) : Region ℝ :=
  ⟨Set.Icc a b, ⟨a, le_rfl, h.le⟩, by rw [interior_Icc, closure_Ioo h.ne]⟩

private def left : Region ℝ := interval 0 1 (by norm_num)
private def touching : Region ℝ := interval 1 2 (by norm_num)
private def separate : Region ℝ := interval 2 3 (by norm_num)
private def larger : Region ℝ := interval 0 2 (by norm_num)
private def crossing : Region ℝ := interval 1 3 (by norm_num)
private def outer : Region ℝ := interval 0 3 (by norm_num)

private theorem dc_left_separate : Rel.dc.Holds left separate := by
  change Disjoint (Set.Icc (0 : ℝ) 1) (Set.Icc 2 3)
  exact Set.disjoint_left.mpr fun _ hx hy ↦ (by linarith [hx.2, hy.1])

private theorem ec_left_touching : Rel.ec.Holds left touching := by
  change Disjoint (interior (Set.Icc (0 : ℝ) 1)) (interior (Set.Icc 1 2)) ∧
    ¬ Disjoint (Set.Icc (0 : ℝ) 1) (Set.Icc 1 2)
  simp only [interior_Icc]
  refine ⟨Set.disjoint_left.mpr fun _ hx hy ↦ lt_asymm hx.2 hy.1, ?_⟩
  intro h
  have hleft : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  exact Set.disjoint_left.mp h hleft (by norm_num)

example : ¬ Rel.dc.Holds left touching := ec_left_touching.2

example : Rel.po.Holds larger crossing := by
  change ¬ Disjoint (interior (Set.Icc (0 : ℝ) 2)) (interior (Set.Icc 1 3)) ∧
    ¬ Set.Icc (0 : ℝ) 2 ⊆ Set.Icc 1 3 ∧ ¬ Set.Icc (1 : ℝ) 3 ⊆ Set.Icc 0 2
  simp only [interior_Icc]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hleft : (3 / 2 : ℝ) ∈ Set.Ioo 0 2 := by norm_num
    exact Set.disjoint_left.mp h hleft (by norm_num)
  · intro h
    have ho : (0 : ℝ) ∈ Set.Icc 1 3 := h (by norm_num)
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) ho.1
  · intro h
    have ho : (3 : ℝ) ∈ Set.Icc 0 2 := h (by norm_num)
    exact (by norm_num : ¬ (3 : ℝ) ≤ 2) ho.2

example : Rel.eq.Holds left left := rfl

private theorem tpp_left_larger : Rel.tpp.Holds left larger := by
  change Set.Icc (0 : ℝ) 1 ⊆ Set.Icc 0 2 ∧
    ¬ Set.Icc (0 : ℝ) 1 ⊆ interior (Set.Icc 0 2) ∧ Set.Icc (0 : ℝ) 1 ≠ Set.Icc 0 2
  simp only [interior_Icc]
  refine ⟨fun _ hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩, ?_, ?_⟩
  · intro h
    have ho : (0 : ℝ) ∈ Set.Ioo 0 2 := h (by norm_num)
    exact (lt_irrefl _) ho.1
  · intro h
    have ho : (2 : ℝ) ∈ Set.Icc 0 1 := h ▸ (by norm_num : (2 : ℝ) ∈ Set.Icc 0 2)
    exact (by norm_num : ¬ (2 : ℝ) ≤ 1) ho.2

private theorem ntpp_touching_outer : Rel.ntpp.Holds touching outer := by
  change Set.Icc (1 : ℝ) 2 ⊆ interior (Set.Icc 0 3) ∧ Set.Icc (1 : ℝ) 2 ≠ Set.Icc 0 3
  simp only [interior_Icc]
  refine ⟨fun _ hx ↦ ⟨(by norm_num : (0 : ℝ) < 1).trans_le hx.1,
    hx.2.trans_lt (by norm_num)⟩, ?_⟩
  intro h
  have ho : (0 : ℝ) ∈ Set.Icc 1 2 := h ▸ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 3)
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) ho.1

example : Rel.tppi.Holds larger left := tpp_left_larger
example : Rel.ntppi.Holds outer touching := ntpp_touching_outer

example : ¬ Rel.tpp.Holds touching outer := fun h ↦ h.2.1 ntpp_touching_outer.1

example : ¬ Rel.ntpp.Holds left larger := fun h ↦ tpp_left_larger.2.1 h.1

example : ¬ Rel.ec.Holds larger crossing := by
  intro h
  have hleft : (3 / 2 : ℝ) ∈ interior (Set.Icc (0 : ℝ) 2) := by rw [interior_Icc]; norm_num
  have hright : (3 / 2 : ℝ) ∈ interior (Set.Icc (1 : ℝ) 3) := by rw [interior_Icc]; norm_num
  exact Set.disjoint_left.mp h.1 hleft hright

example : ¬ Rel.po.Holds left larger := fun h ↦ h.2.1 tpp_left_larger.1

example : ¬ ∃ s : Region ℝ, s.carrier = {0} := by
  rintro ⟨s, hs⟩
  have empty := s.closure_interior
  rw [hs, ← Set.Icc_self, interior_Icc, Set.Ioo_self, closure_empty] at empty
  have present : (0 : ℝ) ∈ (∅ : Set ℝ) := empty ▸ Set.left_mem_Icc.mpr le_rfl
  exact present

private abbrev W : Set (Region ℝ) := Set.univ
private def wleft : W := ⟨left, by trivial⟩
private def wseparate : W := ⟨separate, by trivial⟩
private def value (w : W) (_ : Unit) : Prop := w.val = left
private abbrev p : Formula Unit := .atom ()

example : Cslib.Logic.Modal.Satisfies (model W value) wleft (d[Rel.eq]p) := by
  apply (satisfies_box_iff value .eq wleft p).mpr
  intro t ht
  exact ((holds_eq_iff _ _).mp ht).symm

example : ¬ Cslib.Logic.Modal.Satisfies (model W value) wleft (d[Rel.dc]p) := by
  intro h
  have he := (satisfies_box_iff value .dc wleft p).mp h wseparate dc_left_separate
  have hset : Set.Icc (2 : ℝ) 3 = Set.Icc 0 1 := congrArg Region.carrier he
  have hbad : (2 : ℝ) ∈ Set.Icc 0 1 := hset ▸ (by norm_num : (2 : ℝ) ∈ Set.Icc 2 3)
  exact (by norm_num : ¬ (2 : ℝ) ≤ 1) hbad.2

example : ¬ ValidOn W p := fun h ↦ h (fun _ _ ↦ False) wleft

example : ValidIn (∅ : Set RegionStructure) p := fun _ h ↦ h.elim

example : ¬ ValidTop (d[Rel.dc] (⊥ : Formula Unit)) := by
  intro h
  have hb := (validTop_iff _).mp h ℝ inferInstance ⟨0⟩ (fun _ _ ↦ False) wleft
  exact (satisfies_box_iff _ Rel.dc wleft ⊥).mp hb wseparate dc_left_separate

private def fullLine : RegionStructure := RegionStructure.ofFamily W

local instance : TopologicalSpace Unit := ⊤

private def fullPoint : RegionStructure :=
  RegionStructure.ofFamily (Set.univ : Set (Region Unit))

-- A one-point space has no pair of disjoint nonempty regions.
example : d[Rel.dc] (⊥ : Formula Unit) ∈ logicOf {fullPoint} Unit := by
  intro S hS
  rcases Set.mem_singleton_iff.mp hS with rfl
  change ValidOn (Set.univ : Set (Region Unit)) (d[Rel.dc] (⊥ : Formula Unit))
  intro v s
  apply (satisfies_box_iff v .dc s ⊥).mpr
  intro t h
  obtain ⟨a, ha⟩ := s.val.nonempty
  obtain ⟨b, hb⟩ := t.val.nonempty
  exact Set.disjoint_left.mp h ha ((Subsingleton.elim b a) ▸ hb)

-- Adding a structure with a different underlying space can destroy validity.
example : d[Rel.dc] (⊥ : Formula Unit) ∉ logicOf {fullPoint, fullLine} Unit := by
  intro h
  have hb := h fullLine (by simp) (fun _ _ ↦ False) wleft
  exact (satisfies_box_iff _ Rel.dc wleft ⊥).mp hb wseparate dc_left_separate

-- This box fails because `larger` is a tangential successor where the atom is false.
example : ¬ Cslib.Logic.Modal.Satisfies (model W value) wleft (d[Rel.tpp]p) := by
  intro h
  have he := (satisfies_box_iff value .tpp wleft p).mp h ⟨larger, trivial⟩ tpp_left_larger
  exact tpp_left_larger.2.2 (congrArg Region.carrier he).symm

private def allLine : Region (Fin 1 → ℝ) :=
  ⟨Set.univ, ⟨fun _ ↦ 0, trivial⟩, by rw [interior_univ, closure_univ]⟩

example : allLine ∈ convexFamily 1 := convex_univ

private theorem allLine_rectangular : allLine ∈ rectangularFamily 1 :=
  ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨isClosed_univ, Set.ordConnected_univ, Set.nontrivial_univ⟩,
    (Set.pi_univ _).symm⟩

-- The whole line is a rectangle, and it cannot lie strictly inside any larger region.
example : ¬ ValidEuclidean 0 .rectangular (d⟨Rel.ntpp⟩ (⊤ : Formula Unit)) := by
  intro h
  obtain ⟨t, ht, -⟩ := Cslib.Logic.Modal.Satisfies.dynDiamond_iff_exists.mp
    (h (fun _ _ ↦ True) ⟨allLine, allLine_rectangular⟩)
  obtain ⟨hsub, hne⟩ := ht
  exact hne ((hsub.trans interior_subset).antisymm (Set.subset_univ _))

-- A gap between two open rays persists in their closure.
private def twoRays : Set (Fin 1 → ℝ) := {x | x 0 < 0 ∨ 1 < x 0}

private theorem twoRays_open : IsOpen twoRays :=
  (isOpen_lt (continuous_apply 0) continuous_const).union
    (isOpen_lt continuous_const (continuous_apply 0))

private def gapped : Region (Fin 1 → ℝ) where
  carrier := closure (interior twoRays)
  nonempty := ⟨fun _ ↦ -1, subset_closure (by
    rw [twoRays_open.interior_eq]
    exact Or.inl (by norm_num))⟩
  closure_interior := closure_interior_idem

private theorem gapped_not_convex : gapped ∉ convexFamily 1 := by
  intro hc
  change Convex ℝ gapped.carrier at hc
  let lo : Fin 1 → ℝ := fun _ ↦ -1
  let hi : Fin 1 → ℝ := fun _ ↦ 2
  have hlo : lo ∈ gapped.carrier := subset_closure (by
    rw [twoRays_open.interior_eq]
    exact Or.inl (by norm_num [lo]))
  have hhi : hi ∈ gapped.carrier := subset_closure (by
    rw [twoRays_open.interior_eq]
    exact Or.inr (by norm_num [hi]))
  have mid := hc hlo hhi (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  let cover : Set (Fin 1 → ℝ) := {x | x 0 ≤ 0 ∨ 1 ≤ x 0}
  have closed : IsClosed cover :=
    (isClosed_le (continuous_apply 0) continuous_const).union
      (isClosed_le continuous_const (continuous_apply 0))
  have bound : gapped.carrier ⊆ cover := closure_minimal (fun x hx ↦ by
    have hx' := interior_subset hx
    exact hx'.imp le_of_lt le_of_lt) closed
  have h := bound mid
  change (1 / 2 : ℝ) * (-1) + (1 / 2) * 2 ≤ 0 ∨
    1 ≤ (1 / 2 : ℝ) * (-1) + (1 / 2) * 2 at h
  norm_num at h

-- A rectangular product is convex, so it cannot contain both rays while missing the gap.
example : gapped ∉ rectangularFamily 1 := by
  rintro ⟨intervals, hi, heq⟩
  apply gapped_not_convex
  change Convex ℝ gapped.carrier
  rw [heq]
  exact convex_pi fun i _ ↦ (hi i).2.1.convex

example (φ : Formula Unit) :
    ValidEuclidean 1 .regularClosed φ ↔ ValidOn (Set.univ : Set (Region (Fin 2 → ℝ))) φ := Iff.rfl

example (φ : Formula Unit) : ValidEuclidean 1 .convex φ ↔ ValidOn (convexFamily 2) φ := Iff.rfl

example (φ : Formula Unit) :
    ValidEuclidean 1 .rectangular φ ↔ ValidOn (rectangularFamily 2) φ := Iff.rfl

end RCC8Test
