/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.Contracts.AdmissionsIncentives

/-! ### A worked market: one resident, one seat -/

@[expose] public section

namespace MatchingMarketsResidentTruthfulness

open MathlibExt.Order MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.CollegeAdmissions MathlibExt.GameTheory.Matching.Contracts.Admissions


section Example

/-- Accept the only college (or the only resident). -/
noncomputable abbrev exAccept : StrictTotalOrder (Option Unit) := orderOfList [()]

/-- Reject everything. -/
noncomputable abbrev exReject : StrictTotalOrder (Option Unit) := orderOfList []

/-- Truthful reports: the resident and the college accept each other; one seat. -/
noncomputable abbrev exTruth : Assignment Unit Unit (fun _ => 1) :=
  residentDA (fun _ => 1) (fun _ => exAccept) (fun _ => exAccept)

/-- The resident misreports by rejecting the college. -/
noncomputable abbrev exMisreport : Assignment Unit Unit (fun _ => 1) :=
  residentDA (fun _ => 1) (Function.update (fun _ => exAccept) () exReject) (fun _ => exAccept)

/-- Under truthful reports the resident gets the seat: otherwise the pair blocks by vacancy. -/
theorem ex_truthful_assign : exTruth.assign () = some () := by
  have hr := residentDA_stable (fun _ : Unit => 1) (fun _ : Unit => exAccept)
    (fun _ : Unit => exAccept)
  cases h : exTruth.assign () with
  | some u => rfl
  | none =>
    exfalso
    have hempty : roster exTruth.assign () = ∅ := by
      ext s
      cases s
      simp [mem_roster, h]
    apply hr.2.2 () ()
    refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [h]; exact orderOfList_lt_none_iff.2 (List.mem_singleton_self _)
    · rw [hempty]; simp
    · exact orderOfList_lt_none_iff.2 (List.mem_singleton_self _)

/-- After rejecting the college the resident is unmatched, by individual rationality. -/
theorem ex_misreport_assign : exMisreport.assign () = none := by
  have hr := residentDA_stable (fun _ : Unit => 1)
    (Function.update (fun _ => exAccept) () exReject) (fun _ : Unit => exAccept)
  cases h : exMisreport.assign () with
  | none => rfl
  | some u =>
    exfalso
    have hir := hr.1 ()
    rw [h, Function.update_self] at hir
    exact hir (lt_of_not_lt' _ (by simp) fun h' => by simpa using orderOfList_lt_none_iff.1 h')

/-- The true order strictly prefers the truthful outcome (consistent with `residentDA_truthful`,
which forbids the reverse). -/
theorem ex_true_order_prefers_truth :
    exAccept.lt (exTruth.assign ()) (exMisreport.assign ()) := by
  rw [ex_truthful_assign, ex_misreport_assign]
  exact orderOfList_lt_none_iff.2 (List.mem_singleton_self _)

/-- Negative test: evaluated with the *reported* order, the misreport outcome is strictly
preferred, so truthfulness cannot be stated with the reported order in place of the true one. -/
theorem ex_reported_order_prefers_misreport :
    exReject.lt (exMisreport.assign ()) (exTruth.assign ()) := by
  rw [ex_truthful_assign, ex_misreport_assign]
  exact lt_of_not_lt' _ (by simp) fun h' => by simpa using orderOfList_lt_none_iff.1 h'

/-- The theorem instantiated at the worked market. -/
example : ¬ exAccept.lt (exMisreport.assign ()) (exTruth.assign ()) :=
  residentDA_truthful (q := fun _ => 1) (sp := fun _ => exAccept) (cp := fun _ => exAccept) ()
    exReject

end Example

/-! ### Boundaries of list representation -/

/-- Every natural number is acceptable, in increasing order, with `none` ranked last. -/
private def allNaturals : StrictTotalOrder (Option ℕ) where
  lt a b := (show WithTop ℕ from a) < (show WithTop ℕ from b)
  irrefl a := lt_irrefl (show WithTop ℕ from a)
  trans hab hbc := lt_trans hab hbc
  total := fun {a b} h => lt_or_gt_of_ne (show (a : WithTop ℕ) ≠ (b : WithTop ℕ) from h)

/-- Uniqueness does not imply existence: a finite list must omit some acceptable option. -/
example : ¬ ∃ l, Represents allNaturals l := by
  rintro ⟨l, hl⟩
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset l.toFinset
  exact hn (List.mem_toFinset.2 ((hl.1 n).2 (WithTop.coe_lt_top n)))

example : ∃! l, Represents exAccept l := by
  obtain ⟨l, hl⟩ := exists_represents exAccept
  exact ⟨l, hl, fun l' hl' => hl'.eq hl⟩

private abbrev x : Unit × Unit := ((), ())
private noncomputable abbrev original :=
  admissionsMarket (fun _ : Unit => 1) (fun _ : Unit => exReject) (fun _ : Unit => exAccept)
private noncomputable abbrev repeated := original.withPref () [x, x] (by decide)
private noncomputable abbrev updated := admissionsMarket (fun _ : Unit => 1)
  (Function.update (fun _ : Unit => exReject) () exAccept) (fun _ : Unit => exAccept)

private theorem oneList : prefList exAccept = [()] :=
  (represents_prefList exAccept).eq (represents_orderOfList (by decide : [()].Nodup))

/-- Both reports choose `x` exactly when it is offered. -/
private theorem sameReportChoice (T : Finset (Unit × Unit)) :
    [x, x].find? (fun z => decide (z ∈ T)) =
      (contractList () exAccept).find? fun z => decide (z ∈ T) := by
  have hlist : contractList () exAccept = [x] := by rw [contractList, oneList]; rfl
  rw [hlist]
  by_cases hx : x ∈ T <;> simp [hx]

/-- The stored reports have different lengths despite agreeing on every menu. -/
example : repeated ≠ updated := by
  intro he
  have h := congrArg
    (fun m : MathlibExt.GameTheory.Matching.Contracts.Market Unit Unit (Unit × Unit) => m.dpref ())
    he
  have h1 : repeated.dpref () = [x, x] := by
    change Function.update original.dpref () [x, x] () = [x, x]
    rw [Function.update_self]
  have h2 : updated.dpref () = [x] := by
    change ((prefList ((Function.update (fun _ : Unit => exReject) () exAccept) ())).map _) = _
    rw [Function.update_self, oneList]
    rfl
  exact (by decide : [x, x] ≠ [x]) (h1.symm.trans (h.trans h2))

example : repeated.doctorOptimal = updated.doctorOptimal :=
  withPref_congr (s := ()) (o := exAccept) sameReportChoice

end MatchingMarketsResidentTruthfulness
