/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CollegeAdmissions
public import MathlibExt.GameTheory.Matching.StableMechanism
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import MathlibExt.GameTheory.Matching.ResponsiveRuralHospitals

/-! The 2×2 admissions example plus an independent slack program. Programs 0=x, 1=y,
2=z; residents 0=A, 1=B, 2=C. Programs x,y accept A,B; z has two places and accepts
only C. C accepts only z. Every proposed seat assignment is independently checked in the
actual stable-slot model and then projected through the verified college bridge. -/
@[expose] public section

namespace MatchingMarketsSlack
open MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.CollegeAdmissions
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)
abbrev q : Fin 3 → ℕ := ![1,1,2]
abbrev x : Slot q := ⟨0, ⟨0, by decide⟩⟩
abbrev y : Slot q := ⟨1, ⟨0, by decide⟩⟩
abbrev z : Slot q := ⟨2, ⟨0, by decide⟩⟩
abbrev sp : MPrefsSingle (Fin 3) (Fin 3) := fun s =>
  rankOrder (fun h => if s = 0 then h.elim 2 ![0,1,3] else if s = 1 then h.elim 2 ![1,0,3]
                      else h.elim 1 ![2,3,0]) (by revert s; decide)
abbrev cp : WPrefsSingle (Fin 3) (Fin 3) := fun h =>
  rankOrder (fun s => if h = 0 then s.elim 2 ![1,0,3] else if h = 1 then s.elim 2 ![0,1,3]
                      else s.elim 1 ![2,3,0]) (by revert h; decide)
instance (s : Fin 3) : DecidableRel (studentPrefs q sp s).lt := fun a b => by
  unfold studentPrefs; dsimp only; infer_instance
abbrev slots₁ : Fin 3 ≃. Slot q :=
  ⟨![some x,some y,some z], fun s => if s = x then some 0 else if s = y then some 1 else
    if s = z then some 2 else none, by decide⟩
abbrev slots₂ : Fin 3 ≃. Slot q :=
  ⟨![some y,some x,some z], fun s => if s = x then some 1 else if s = y then some 0 else
    if s = z then some 2 else none, by decide⟩
abbrev a := collapse slots₁
abbrev b := collapse slots₂

theorem a_stable : IsStable sp cp a := stable_collapse (by unfold IsStableSingle; decide +kernel)
theorem b_stable : IsStable sp cp b := stable_collapse (by unfold IsStableSingle; decide +kernel)

theorem z_roster : roster a.assign 2 = {2} := by
  ext s; rw [mem_roster]; revert s; decide +kernel

theorem z_below_quota : (roster a.assign 2).card < q 2 := by rw [z_roster]; decide

theorem full_rosters_differ : roster a.assign 0 ≠ roster b.assign 0 := by
  intro eq
  have h : (0 : Fin 3) ∈ roster a.assign 0 := mem_roster.mpr (by decide)
  have h' := mem_roster.mp (eq ▸ h : (0 : Fin 3) ∈ roster b.assign 0)
  exact (by decide : b.assign 0 ≠ some 0) h'

/-- The general theorem fixes this nonempty roster at every stable assignment,
including assignments other than the two explicitly constructed here. -/
example (v : Assignment (Fin 3) (Fin 3) q) (hv : IsStable sp cp v) : roster v.assign 2 = {2} :=
  (roster_eq_of_stable_of_lt a_stable hv z_below_quota).symm.trans z_roster

#print axioms a_stable
#print axioms b_stable
#print axioms z_roster
#print axioms z_below_quota
#print axioms full_rosters_differ
open MathlibExt.GameTheory.Matching.CollegeAdmissions MathlibExt.GameTheory.Matching.RuralHospitals

abbrev z₀ : Fin (q 2) := ⟨0, by decide⟩
abbrev z₁ : Fin (q 2) := ⟨1, by decide⟩

/-- For any stable assignment the first copy of z is occupied and the second one is empty. -/
theorem slack_copy_status (v : Assignment (Fin 3) (Fin 3) q) (hv : IsStable sp cp v) :
    ((lift cp v).symm ⟨2,z₀⟩).isSome ∧
      (lift cp v).symm ⟨2,z₁⟩ = none := by
  have hs := (stable_lift_iff sp cp v).mpr hv
  have card : (roster v.assign 2).card = 1 := by
    rw [← roster_card_eq_of_stable a_stable hv, z_roster]; rfl
  have cut (i : Fin (q 2)) := occupied_iff_lt_roster_card hs 2 i
  simp only [collapse_lift,card] at cut
  refine ⟨(cut z₀).mpr (by decide),?_⟩
  cases h : (lift cp v).symm ⟨2,z₁⟩ with
  | none => rfl
  | some s => exact False.elim ((by decide : ¬ z₁.val < 1) ((cut z₁).mp (by rw [h]; rfl)))

/-- Resident DA chooses `a`: each resident gets their first choice rather than the other stable
assignment `b`, which swaps the first two residents' colleges. -/
theorem residentDA_eq_a : residentDA q sp cp = a := by
  have top : ∀ (s : Fin 3) (v : Option (Fin 3)), v ≠ a.assign s → (sp s).lt (a.assign s) v := by
    decide +kernel
  apply Assignment.ext
  funext s
  by_contra h
  exact residentDA_optimal q sp cp a a_stable s (top s _ h)

example : residentDA q sp cp ≠ b := by
  rw [residentDA_eq_a]
  intro h
  exact full_rosters_differ (congrArg (fun u : Assignment (Fin 3) (Fin 3) q => roster u.assign 0) h)

end MatchingMarketsSlack
