/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ResidentDeferredAcceptance
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# A Hospitals-Residents market for the rural hospitals theorem

Two residents, two hospitals of quota one with opposed preferences, and a third hospital
nobody finds acceptable. The market grounds the statement of Roth's rural hospitals theorem,
`WantedExt.GameTheory.rural_hospitals`, which no test library may import because the build
graph has no test library for `WantedExt`.

* The theorem's hypotheses are satisfiable: resident-proposing deferred acceptance gives a
  stable assignment of this market.
* Its third conclusion, about a hospital that does not fill its quota, has a hospital to speak
  about: the unwanted one takes nobody.
* Its first two conclusions need stability. Two feasible assignments break both, so neither is
  a consequence of feasibility alone.
-/

namespace MathlibExtTest.GameTheory.Matching.RuralHospitalsMarket

open MathlibExt.Order
open MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.CollegeAdmissions

set_option autoImplicit false

/-- The strict total order ranking `a` above `b` when `r a < r b`. -/
abbrev ofRank {α : Type*} (r : α → ℕ) (hr : Function.Injective r) : StrictTotalOrder α where
  lt a b := r a < r b
  irrefl _ := lt_irrefl _
  trans := lt_trans
  total hne := lt_or_gt_of_ne fun e => hne (hr e)

/-- Resident `0` ranks hospital `0` first, resident `1` ranks hospital `1` first; hospital `2`
is unacceptable to both. -/
def residentRank (r : Fin 2) : Option (Fin 3) → Nat :=
  fun o => o.elim 2 fun h =>
    if r = 0 then (if h = 0 then 0 else if h = 1 then 1 else 3)
    else (if h = 1 then 0 else if h = 0 then 1 else 3)

/-- Each hospital prefers the other hospital's favourite, and hospital `2` finds nobody
acceptable. -/
def hospitalRank (h : Fin 3) : Option (Fin 2) → Nat :=
  fun o => o.elim 2 fun r =>
    if h = 0 then (if r = 1 then 0 else 1)
    else if h = 1 then (if r = 0 then 0 else 1)
    else (if r = 0 then 3 else 4)

theorem residentRank_injective : ∀ r, Function.Injective (residentRank r) := by decide

theorem hospitalRank_injective : ∀ h, Function.Injective (hospitalRank h) := by decide

/-- Every hospital has one seat. -/
def quotaEx : Fin 3 → Nat := ![1, 1, 1]

/-- The residents' preferences. -/
abbrev spEx : MPrefsSingle (Fin 2) (Fin 3) :=
  fun r => ofRank (residentRank r) (residentRank_injective r)

/-- The hospitals' preferences. -/
abbrev cpEx : WPrefsSingle (Fin 2) (Fin 3) :=
  fun h => ofRank (hospitalRank h) (hospitalRank_injective h)

/-- Resident-proposing deferred acceptance gives a stable assignment of this market, so the
rural hospitals theorem quantifies over a nonempty set. -/
example : IsStable spEx cpEx (residentDA quotaEx spEx cpEx) :=
  residentDA_stable quotaEx spEx cpEx

/-- The assignment sending each resident to their favourite hospital. -/
def favourite : Fin 2 → Option (Fin 3) := ![some 0, some 1]

theorem roster_favourite_two : roster favourite 2 = (∅ : Finset (Fin 2)) := by
  ext r
  fin_cases r <;> simp [mem_roster, favourite]

/-- Hospital `2` takes nobody, so it does not fill its quota: the theorem's third conclusion
has a hospital to speak about. -/
example : (roster favourite 2).card < quotaEx 2 := by
  rw [roster_favourite_two]
  simp [quotaEx]

/-- The assignment that leaves both residents unmatched. -/
def empty2 : Fin 2 → Option (Fin 3) := ![none, none]

theorem roster_empty2 (h : Fin 3) : roster empty2 h = (∅ : Finset (Fin 2)) := by
  ext r
  fin_cases r <;> simp [mem_roster, empty2]

/-- **The same residents are matched is not a consequence of feasibility**: resident `0` is
matched under one feasible assignment and unmatched under the other. -/
theorem not_isSome_eq : ¬ ((favourite 0).isSome = (empty2 0).isSome) := by
  simp [favourite, empty2]

/-- **Nor is the equality of the hospitals' numbers**: hospital `0` takes one resident under
one feasible assignment and none under the other. -/
theorem not_card_eq : ¬ ((roster favourite 0).card = (roster empty2 0).card) := by
  rw [roster_empty2]
  have h : roster favourite 0 = ({0} : Finset (Fin 2)) := by
    ext r
    fin_cases r <;> simp [mem_roster, favourite]
  rw [h]
  simp

/-! ### Axiom audit -/

#print axioms residentRank_injective
#print axioms hospitalRank_injective
#print axioms roster_favourite_two
#print axioms roster_empty2
#print axioms not_isSome_eq
#print axioms not_card_eq

end MathlibExtTest.GameTheory.Matching.RuralHospitalsMarket
