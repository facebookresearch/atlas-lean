/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TwoSidedMatching
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-! Pairwise stability precludes an acceptable edge between two unmatched agents. The two
endpoints of each stable edge can cover at most two edges of any other acceptable matching. -/
public section

namespace MathlibExt.GameTheory.Matching.RuralHospitals
variable {M W : Type*} {mp : MPrefsSingle M W} {wp : WPrefsSingle M W} {μ ν : M ≃. W}

theorem not_acceptable_at_both_of_single (h : IsStableSingle mp wp μ)
    {m : M} {w : W} (hm : μ m = none) (hw : μ.symm w = none) :
    ¬ (Acceptable (mp m) w ∧ Acceptable (wp w) m) := by
  rintro ⟨a,b⟩
  exact h.2.2 m w ⟨hm ▸ a,hw ▸ b⟩

open Classical in
private def assigned [Fintype M] (μ : M ≃. W) := Finset.univ.filter (fun m => (μ m).isSome)

/-- A stable matching covers at least half as many pairs as any mutually acceptable matching. -/
theorem card_le_twice_of_isStable [Fintype M] (h : IsStableSingle mp wp μ)
    (ok : ∀ m w, ν m = some w → Acceptable (mp m) w ∧ Acceptable (wp w) m) :
    (Finset.univ.filter (fun m => (ν m).isSome)).card ≤ 2 *
      (Finset.univ.filter (fun m => (μ m).isSome)).card := by
  classical
  let U := assigned μ
  let V := assigned ν
  have memU (m : M) : m ∈ U ↔ (μ m).isSome := by simp [U,assigned]
  have memV (m : M) : m ∈ V ↔ (ν m).isSome := by simp [V,assigned]
  have partner (m : M) (hm : m ∈ V \ U) : ∃ m', m' ∈ U ∧ ν m = μ m' := by
    obtain ⟨v,nv⟩ := Option.isSome_iff_exists.mp ((memV m).mp (Finset.mem_sdiff.mp hm).1)
    have un : μ m = none := by
      cases e : μ m with
      | none => rfl
      | some w => exact False.elim ((Finset.mem_sdiff.mp hm).2 ((memU _).mpr (by simp [e])))
    cases e : μ.symm v with
    | none => exact False.elim ((not_acceptable_at_both_of_single h un e) (ok _ _ nv))
    | some a =>
      have eq := μ.eq_some_iff.mp e
      exact ⟨a,(memU _).mpr (by simp [eq]),nv.trans eq.symm⟩
  let f : ↥(V \ U) → ↥U := fun a => ⟨(partner a a.property).choose,(partner a
      a.property).choose_spec.1⟩
  have inj : Function.Injective f := by
    intro a b eq
    have v : ν a = ν b := (partner a a.property).choose_spec.2.trans
      ((congrArg μ (congrArg Subtype.val eq)).trans (partner b b.property).choose_spec.2.symm)
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp ((memV _).mp (Finset.mem_sdiff.mp a.property).1)
    exact Subtype.ext (ν.inj hw (v.symm.trans hw))
  have hcard := Finset.card_le_card_of_injective inj
  have hcover : V.card ≤ (V \ U).card + U.card := Finset.card_le_card_sdiff_add_card
  change V.card ≤ 2 * U.card
  omega

end MathlibExt.GameTheory.Matching.RuralHospitals
