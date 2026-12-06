/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CollegeAdmissions
public import MathlibExt.GameTheory.Matching.StableMechanism
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Option
import MathlibExt.GameTheory.Matching.ResponsiveRuralHospitals

/-!
# Week 6 worked example: a quota-2 program and a quota-0 program

Residents `r₁, r₂, r₃` are `0, 1, 2`; programs `x, y` are `0, 1` with quotas `2` and `0`.
Every resident ranks `x ≻ y ≻ ∅`; both programs rank `r₁ ≻ r₂ ≻ r₃ ≻ ∅`.
-/

@[expose] public section

namespace MatchingMarketsSortedRoster

open MathlibExt.GameTheory.Matching
open MathlibExt.GameTheory.Matching.CollegeAdmissions
open MathlibExt.GameTheory.Matching.RuralHospitals (MPrefsSingle WPrefsSingle IsStableSingle)
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)

/-- Quotas: `x` has two seats, `y` none. -/
def q : Fin 2 → ℕ := ![2, 0]

/-- Residents' rank of an optional program: `x ↦ 0`, `y ↦ 1`, `∅ ↦ 2`. -/
def resRank (o : Option (Fin 2)) : ℕ := o.elim 2 Fin.val

/-- Programs' rank of an optional resident: `rᵢ ↦ i - 1`, `∅ ↦ 3`. -/
def progRank (o : Option (Fin 3)) : ℕ := o.elim 3 Fin.val

theorem resRank_injective : Function.Injective resRank := fun a b h =>
  (by decide : ∀ a b : Option (Fin 2), resRank a = resRank b → a = b) a b h
theorem progRank_injective : Function.Injective progRank := fun a b h =>
  (by decide : ∀ a b : Option (Fin 3), progRank a = progRank b → a = b) a b h

/-- Every resident ranks `x ≻ y ≻ ∅`. -/
def sp : MPrefsSingle (Fin 3) (Fin 2) := fun _ => rankOrder resRank resRank_injective
/-- Every program ranks `r₁ ≻ r₂ ≻ r₃ ≻ ∅`. -/
def cp : WPrefsSingle (Fin 3) (Fin 2) := fun _ => rankOrder progRank progRank_injective

instance (s : Fin 3) : DecidableRel (sp s).lt :=
  fun a b => inferInstanceAs (Decidable (resRank a < resRank b))
instance (c : Fin 2) : DecidableRel (cp c).lt :=
  fun a b => inferInstanceAs (Decidable (progRank a < progRank b))

/-- `r₁, r₂` at `x`, `r₃` unmatched. -/
def f : Fin 3 → Option (Fin 2) := ![some 0, some 0, none]
/-- `r₁, r₃` at `x`, `r₂` unmatched. -/
def g : Fin 3 → Option (Fin 2) := ![some 0, none, some 0]

theorem roster_f (c : Fin 2) : roster f c = if c = 0 then {0, 1} else ∅ := by
  ext s; rw [mem_roster]; revert s c; decide
theorem roster_g (c : Fin 2) : roster g c = if c = 0 then {0, 2} else ∅ := by
  ext s; rw [mem_roster]; revert s c; decide

/-- The assignment `{r₁, r₂} ↦ x`. -/
def stableA : Assignment (Fin 3) (Fin 2) q := ⟨f, fun c => by rw [roster_f]; revert c; decide⟩
/-- The assignment `{r₁, r₃} ↦ x`. -/
def unstableA : Assignment (Fin 3) (Fin 2) q := ⟨g, fun c => by rw [roster_g]; revert c; decide⟩

theorem roster_stableA (c : Fin 2) : roster stableA.assign c = if c = 0 then {0, 1} else ∅ :=
  roster_f c
theorem roster_unstableA (c : Fin 2) : roster unstableA.assign c = if c = 0 then {0, 2} else ∅ :=
  roster_g c

/-- `{r₁, r₂} ↦ x` is stable. -/
theorem stableA_isStable : CollegeAdmissions.IsStable sp cp stableA := by
  unfold CollegeAdmissions.IsStable Blocks
  simp only [roster_stableA]
  decide

/-- `r₂` blocks `{r₁, r₃} ↦ x` with `x` by replacing `r₃`. -/
theorem unstableA_blocked : Blocks sp cp unstableA 1 0 := by
  unfold Blocks
  simp only [roster_unstableA]
  decide

theorem unstableA_not_stable : ¬ CollegeAdmissions.IsStable sp cp unstableA :=
  fun h => h.2.2 1 0 unstableA_blocked

/-- The quota-0 program `y` blocks with nobody. -/
theorem y_never_blocks (a : Assignment (Fin 3) (Fin 2) q) (s : Fin 3) : ¬ Blocks sp cp a s 1 :=
  not_blocks_of_quota_zero sp cp a (c := 1) rfl s

theorem roster_x : roster stableA.assign 0 = {0, 1} := by
  ext s; rw [mem_roster]; revert s; decide

/-- Priority ranks inside `x`'s roster: `r₁` has none above, `r₂` has one. -/
theorem ranks : rank cp stableA 0 0 = 0 ∧ rank cp stableA 0 1 = 1 := by
  unfold rank
  rw [roster_x]
  constructor
  · convert (by decide : (Finset.filter (fun t => (cp 0).lt (some t) (some 0)) ({0, 1} : Finset (Fin 3))).card = 0)
  · convert (by decide : (Finset.filter (fun t => (cp 0).lt (some t) (some 1)) ({0, 1} : Finset (Fin 3))).card = 1)

/-- The sorted lift seats `r₁` in copy `(x, 0)` and `r₂` in copy `(x, 1)`. -/
theorem sorted_lift :
    lift cp stableA 0 = some ⟨0, ⟨0, by decide⟩⟩ ∧ lift cp stableA 1 = some ⟨0, ⟨1, by decide⟩⟩ :=
  ⟨lift_eq_some_iff.2 ⟨rfl, ranks.1⟩, lift_eq_some_iff.2 ⟨rfl, ranks.2⟩⟩

/-- The sorted lift is stable in the copies market (instance of the library equivalence). -/
theorem sorted_lift_stable :
    IsStableSingle (studentPrefs q sp) (slotPrefs q cp) (lift cp stableA) :=
  (stable_lift_iff sp cp stableA).2 stableA_isStable

/-- In the copies market, `r₁` prefers copy `(x,0)` to `(x,1)`, and copy `(x,0)` prefers `r₁`
to `r₂`: an unsorted placement with `r₂` in `(x,0)` and `r₁` in `(x,1)` is blocked. -/
theorem unsorted_pair_blocks :
    (studentPrefs q sp 0).lt (some ⟨0, ⟨0, by decide⟩⟩) (some ⟨0, ⟨1, by decide⟩⟩) ∧
      (slotPrefs q cp ⟨0, ⟨0, by decide⟩⟩).lt (some 0) (some 1) := by
  refine ⟨Or.inr ⟨rfl, by decide⟩, by decide⟩

open MathlibExt.GameTheory.Matching.CollegeAdmissions
open MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)

/-- With just one positive quota in the worked market, invariance of matched residents
already identifies every resident's college. This quantifies over all feasible assignments. -/
theorem isStable_iff_eq_stableA (a : Assignment (Fin 3) (Fin 2) q) :
    IsStable sp cp a ↔ a = stableA := by
  refine ⟨fun ha => ?_,fun e => e ▸ stableA_isStable⟩
  apply Assignment.ext
  funext s
  have h := isSome_assign_iff_of_stable ha stableA_isStable s
  have zero (b : Assignment (Fin 3) (Fin 2) q) (c : Fin 2) (hc : b.assign s = some c) : c = 0 := by
    by_contra hn
    have h1 : c = 1 := (by decide : ∀ j : Fin 2, j ≠ 0 → j = 1) c hn
    have mem := mem_roster.mpr hc
    rw [roster_eq_empty_of_quota_zero b (c := c) (by rw [h1]; rfl)] at mem
    exact Finset.notMem_empty s mem
  cases ha' : a.assign s <;> cases hb' : stableA.assign s
  · rfl
  · simp [ha',hb'] at h
  · simp [ha',hb'] at h
  · exact congrArg some ((zero _ _ ha').trans (zero _ _ hb').symm)

/-- A second sorted lift, with a higher-priority non-incumbent: program z has three seats;
priorities are t3, t1, t4, t2, and its roster is t1, t2, t3. -/
def priority : Option (Fin 4) → ℕ := fun x => x.elim 4 ![1,3,0,2]
def cp₄ (_ : Unit) := rankOrder priority (by decide : Function.Injective priority)
def assign₄ (s : Fin 4) : Option Unit := if s = 3 then none else some ()
private theorem roster₄ : roster assign₄ () = {0,1,2} := by
  ext s; rw [mem_roster]; revert s; decide
private def seat₄ : Assignment (Fin 4) Unit (fun _ => 3) :=
  ⟨assign₄, fun () => by rw [roster₄]; decide⟩
private instance : DecidableRel (cp₄ ()).lt :=
  fun a b => inferInstanceAs (Decidable (priority a < priority b))

/-- The sorted seat indices of t3, t1, t2 are respectively 0, 1, 2. -/
theorem priority_sorted_positions :
    ∃ (cp : WPrefsSingle (Fin 4) Unit) (a : Assignment (Fin 4) Unit (fun _ => 3)),
      cp = cp₄ ∧ a.assign = assign₄ ∧ lift cp a 2 = some ⟨(),(0 : Fin 3)⟩ ∧
      lift cp a 0 = some ⟨(),(1 : Fin 3)⟩ ∧ lift cp a 1 = some ⟨(),(2 : Fin 3)⟩ := by
  have ranks₄ (s : Fin 4) : rank cp₄ seat₄ () s = ![1,2,0,2] s := by
    unfold rank
    have ros : roster seat₄.assign () = {0,1,2} := roster₄
    rw [ros]
    convert (by decide : ∀ j : Fin 4, (({0,1,2} : Finset (Fin 4)).filter
      (fun t => (cp₄ ()).lt (some t) (some j))).card = ![1,2,0,2] j) s
  refine ⟨cp₄,seat₄,rfl,rfl,?_,?_,?_⟩
  · exact lift_eq_some_iff.mpr ⟨rfl,ranks₄ 2⟩
  · exact lift_eq_some_iff.mpr ⟨rfl,ranks₄ 0⟩
  · exact lift_eq_some_iff.mpr ⟨rfl,ranks₄ 1⟩

open MathlibExt.GameTheory.Matching.CollegeAdmissions
open MathlibExt.GameTheory.Matching.RuralHospitals

/-- Swap the two residents occupying the sorted seats. The projected college stays the same
for every resident, but the earlier seat and its higher-priority resident now block. -/
theorem unsorted_not_stable :
    ∃ μ : Fin 3 ≃. Slot q, collapse μ = stableA ∧
      ¬ IsStableSingle (studentPrefs q sp) (slotPrefs q cp) μ := by
  let e := Equiv.swap (0 : Fin 3) 1
  let μ := e.toPEquiv.trans (lift cp stableA)
  have zero : μ 0 = some ⟨0,⟨1,by decide⟩⟩ := by
    change lift cp stableA (e 0) = _
    simpa [e] using sorted_lift.2
  have one : μ 1 = some ⟨0,⟨0,by decide⟩⟩ := by
    change lift cp stableA (e 1) = _
    simpa [e] using sorted_lift.1
  have proj (s : Fin 3) : (collapse μ).assign s = stableA.assign (e s) :=
    congrArg (fun a : Assignment (Fin 3) (Fin 2) q => a.assign (e s)) (collapse_lift cp stableA)
  refine ⟨μ,Assignment.ext (funext fun s => (proj s).trans ?_),?_⟩
  · exact (by decide +kernel : ∀ s : Fin 3, stableA.assign (e s) = stableA.assign s) s
  · intro hs
    have deny := hs.2.2 0 (⟨0,⟨0,by decide⟩⟩ : Slot q)
    rw [zero,μ.eq_some_iff.mpr one] at deny
    exact deny unsorted_pair_blocks

end MatchingMarketsSortedRoster
