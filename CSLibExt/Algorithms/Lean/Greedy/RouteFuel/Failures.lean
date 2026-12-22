/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.RouteFuel

/-!
# Failure witnesses in original route order

An invalid initial tank is distinguished from the first unusable station/leg row.
A row reports a negative price, a negative consumption or a leg exceeding the entire
tank, without treating the absence of a cheaper station as an infeasibility reason.
-/

public section
namespace Cslib.Algorithms.Lean.RouteFuel
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Reason an itinerary cannot be replayed as supplied.** The row index is zero-based
in the original input; an invalid initial tank has priority over bad rows.

Source: diagnostic convention defined here. -/
inductive Fault where
  /-- **Initial stock is negative or exceeds capacity.**

Source: initial tank constraint. -/
  | tank
  /-- **First station with invalid price, consumption, or excessive leg length.**

Source: fixed-route input row checks. -/
  | leg (index : ℕ)
  deriving DecidableEq, Repr

/-- **Validity of a station price and its outgoing leg.** `rowOK C (p, d)` holds when
`0 ≤ p`, `0 ≤ d` and `d ≤ C`, the row inequalities of `Valid`.

Source: defined here. -/
@[expose] def rowOK (C : K) (s : K × K) := 0 ≤ s.1 ∧ 0 ≤ s.2 ∧ s.2 ≤ C

private instance (C : K) (s : K × K) : Decidable (rowOK C s) := by unfold rowOK; infer_instance

/-- **Get the first offending original row, or identify a bad initial tank.**

Source: finite checks for this purchasing model. -/
def fault (C f : K) (r : List (K × K)) : Option Fault :=
  if 0 ≤ f ∧ f ≤ C then (r.findIdx? (fun s => decide (¬rowOK C s))).map Fault.leg else some .tank

omit [IsStrictOrderedRing K] in
/-- **Exact classification of all failure cases.** `fault C f r = none` if and only if
`Valid C f r`; `fault C f r = some .tank` if and only if `0 ≤ f ≤ C` fails; and for every
`i`, `fault C f r = some (.leg i)` if and only if `0 ≤ f ≤ C`, the row `r[i]` exists and
fails `rowOK C`, and every row `r[j]` with `j < i` satisfies `rowOK C`.

Source: proved here. -/
theorem fault_spec (C f : K) (r : List (K × K)) :
    (fault C f r = none ↔ Valid C f r) ∧
    (fault C f r = some .tank ↔ ¬(0 ≤ f ∧ f ≤ C)) ∧
    ∀ i, fault C f r = some (.leg i) ↔ (0 ≤ f ∧ f ≤ C) ∧
      ∃ h : i < r.length, ¬rowOK C r[i] ∧ ∀ j (lt : j < i), rowOK C (r[j]'(lt.trans h)) := by
  by_cases init : 0 ≤ f ∧ f ≤ C
  · simp only [fault,ite_eq_left init]
    constructor
    · simp [List.findIdx?_eq_none_iff,Valid,rowOK,init.1,init.2]
    · constructor
      · simp [init]
      · intro i; simp [List.findIdx?_eq_some_iff_getElem,init,Option.map_eq_some_iff]
  · simp [fault,init,Valid]; tauto

/-- **Return either the offending original input or the optimal priced purchases.**
The failure index can be checked with `fault_spec`; success has exactly the witness of
`solve`, not a separate approximate plan.

Source: diagnostic interface to the verified greedy solver here. -/
def plan (C f : K) (r : List (K × K)) : Except Fault (K × List K) :=
  match fault C f r with
  | some e => .error e
  | none => let qs := purchases C f r; .ok (bill r qs,qs)

/-- **Success agrees with `solve` and every diagnosed failure precludes a feasible
purchase list**, even if it were allowed any terminal stock.

Source: `trip_spec`, `fault_spec` and exact reconstruction, proved here. -/
theorem plan_spec (C f : K) (r : List (K × K)) :
    (∀ a, plan C f r = .ok a ↔ solve C f r = some a) ∧
    ∀ e, plan C f r = .error e → fault C f r = some e ∧ ¬∃ qs t, Trip C f r qs t := by
  cases h : fault C f r with
  | none =>
    have v := (fault_spec C f r).1.mp h; simp [plan,h,solve_of_valid v]
  | some e =>
    have no : ¬Valid C f r := fun v => by have := (fault_spec C f r).1.mpr v; simp_all
    have rej : solve C f r = none := by
      cases eq : solve C f r with
      | none => rfl
      | some a => exact (no ((solve_spec C f r).1.mp (Option.isSome_iff_exists.mpr ⟨_,eq⟩))).elim
    simp only [plan,h,rej]; constructor
    · simp
    · rintro z eq; cases eq; refine ⟨rfl,?_⟩; rintro ⟨qs,t,feas⟩; exact no (trip_spec feas).1

end Cslib.Algorithms.Lean.RouteFuel
