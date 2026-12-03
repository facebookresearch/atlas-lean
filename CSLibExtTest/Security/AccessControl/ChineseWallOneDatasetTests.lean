/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.AccessControl.ChineseWallOneDataset

/-! # Regressions for at most one company dataset per conflict class in the Chinese Wall model -/

namespace Cslib.Security.AccessControl.ChineseWall.OneDatasetTests

private inductive File where
  | oilAReport | oilASummary | oilBReport | bankReport
  deriving DecidableEq

private inductive Company where
  | oilA | oilB | bank
  deriving DecidableEq

private def company : File → Company
  | .oilAReport | .oilASummary => .oilA
  | .oilBReport => .oilB
  | .bankReport => .bank

-- The two oil companies share a conflict-of-interest class; the bank is in another.
private def coi (c : File) : Bool := company c == .bank

private theorem sameClass : coi.FactorsThrough company :=
  fun _ _ h => congrArg (fun d : Company => d == .bank) h

private abbrev fixture := model Bool coi company sameClass

private def history (seen : List (Bool × File)) (u : Bool) (c : File) : Bool :=
  decide ((u, c) ∈ seen)

private theorem history_cons_of_ne (seen : List (Bool × File)) {u v : Bool} {c r : File}
    (hne : (v, c) ≠ (u, r)) : history ((u, r) :: seen) v c = history seen v c := by
  simp only [history, List.mem_cons, hne, false_or]

private theorem eq_report_of_access {c : File} (h : history [(false, .oilAReport)] false c = true) :
    c = .oilAReport := by
  cases c <;> first | rfl | contradiction

-- Subject `false` reads the oil-A report and then the oil-A summary, from the same dataset.
private theorem firstRead :
    fixture.2.Tr fixture.1 (false, .oilAReport, true) (history [(false, .oilAReport)]) := by
  refine ⟨⟨?_, fun _ => rfl⟩, by decide, ?_⟩
  · intro _ _ h
    cases h
  · intro v c hne
    simpa only [history, List.not_mem_nil, decide_false, model] using history_cons_of_ne [] hne

private theorem secondRead :
    fixture.2.Tr (history [(false, .oilAReport)]) (false, .oilASummary, true)
      (history [(false, .oilASummary), (false, .oilAReport)]) :=
  ⟨⟨fun _ _ h => by obtain rfl := eq_report_of_access h; exact Or.inr rfl, fun _ => rfl⟩,
    by decide, fun _ _ => history_cons_of_ne [(false, .oilAReport)]⟩

private theorem reachable :
    fixture.2.CanReach fixture.1 (history [(false, .oilASummary), (false, .oilAReport)]) :=
  ⟨_, .stepL firstRead (LTS.MTr.single _ secondRead)⟩

-- The hypotheses hold together for two different objects of one class and one dataset.
example : ∃ N, fixture.2.CanReach fixture.1 N ∧ N false .oilAReport = true ∧
    N false .oilASummary = true ∧ coi .oilAReport = coi .oilASummary ∧
    File.oilAReport ≠ .oilASummary :=
  ⟨_, reachable, by decide, by decide, by decide, by decide⟩

example : company .oilAReport = company .oilASummary :=
  company_eq_of_canReach_of_coi_eq (u := false) reachable (by decide) (by decide) (by decide)

-- Client use: in every reachable history, no subject has read both oil reports.
example {N : Bool → File → Bool} (hN : fixture.2.CanReach fixture.1 N) (u : Bool) :
    ¬ (N u .oilAReport = true ∧ N u .oilBReport = true) :=
  fun ⟨ha, hb⟩ => absurd (company_eq_of_canReach_of_coi_eq hN ha hb (by decide)) (by decide)

-- Reachability is needed: a history in which one subject has read both oil reports breaks the
-- conclusion, so no run reaches it.
example : ¬ fixture.2.CanReach fixture.1 (history [(false, .oilAReport), (false, .oilBReport)]) :=
  fun h => absurd (company_eq_of_canReach_of_coi_eq (u := false) (a := .oilAReport)
    (b := .oilBReport) h (by decide) (by decide) (by decide)) (by decide)

end Cslib.Security.AccessControl.ChineseWall.OneDatasetTests
