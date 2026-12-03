/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.AccessControl.ChineseWallAccess

/-! # Regressions for grants after an access in the Chinese Wall model -/

namespace Cslib.Security.AccessControl.ChineseWall.AccessTests

private inductive File where
  | oilA | oilB | bank
  deriving DecidableEq

-- Each file is its own company dataset; the two oil files share a conflict-of-interest class.
private def company : File → File := id

private def coi (c : File) : Bool := c == .bank

private theorem sameClass : coi.FactorsThrough company := fun _ _ h => congrArg coi h

private abbrev fixture := model Bool coi company sameClass

-- Subject `false` has read the first oil file and nothing else has happened.
private def afterFirst : Bool → File → Bool
  | false, .oilA => true
  | _, _ => false

private theorem firstRead : fixture.2.Tr fixture.1 (false, .oilA, true) afterFirst := by
  refine ⟨⟨fun _ _ h => (by cases h), fun _ => rfl⟩, rfl, ?_⟩
  intro v c hne
  cases v <;> cases c <;> first | rfl | exact absurd rfl hne

private theorem reachable : fixture.2.CanReach fixture.1 afterFirst :=
  ⟨[(false, .oilA, true)], LTS.MTr.single fixture.2 firstRead⟩

-- The theorem's hypotheses hold together: a file of the other class is granted after the read.
example : ∃ N N', fixture.2.CanReach fixture.1 N ∧ N false .oilA = true ∧
    fixture.2.Tr N (false, .bank, true) N' := by
  refine ⟨afterFirst, fun v c => if (v, c) = (false, .bank) then true else afterFirst v c,
    reachable, rfl, ⟨⟨?_, fun _ => rfl⟩, ite_eq_left rfl, fun _ _ hne => ite_eq_right hne⟩⟩
  intro _ c _
  cases c <;> decide

-- Client use: right after the read, the competing oil file cannot be granted.
example (N' : Bool → File → Bool) : ¬ fixture.2.Tr afterFirst (false, .oilB, true) N' :=
  fun h => absurd (coi_ne_or_company_eq_of_canReach_of_granted (a := .oilA) reachable rfl h)
    (by decide)

end Cslib.Security.AccessControl.ChineseWall.AccessTests
