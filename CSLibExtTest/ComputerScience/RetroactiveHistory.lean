/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.ComputerScience.RetroactiveHistory
import Std.Data.TreeMap.Lemmas

/-!
# Tests for the reference retroactive-history machine specification

Concrete checks over natural-number timestamps, updates and states with capped-addition
updates: the two-entry history replays `0 → 3 → 7`, and `run_spec` is exercised on
insertion, deletion, present queries and historical queries, on both interfaces and in both
the success and the failure directions. A second two-entry history with reverse-subtraction
updates shows that deleting an occupied time fails when a later update becomes illegal.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.RetroactiveHistory

open Cslib.Algorithms.Lean.RetroactiveHistory

/-- Capped-addition step: adding `u` to `s` is legal exactly when `s + u ≤ 10`. -/
def testStep (s u : Nat) : Option Nat := if s + u ≤ 10 then some (s + u) else none

/-- Two-entry history; replays `0 → 3 → 7`. -/
def testHist : Std.TreeMap Nat Nat :=
  ((∅ : Std.TreeMap Nat Nat).insert 5 4).insert 1 3

/-- The empty history, for the boundary query test. -/
def testEmptyHist : Std.TreeMap Nat Nat := ∅

/-- Reverse-subtraction step: the update must cover the state, leaving the remainder. -/
def testSubStep (s u : Nat) : Option Nat := if s ≤ u then some (u - s) else none

/-- Two-entry history; replays `5 → 3 → 1` under `testSubStep`. -/
def testSubHist : Std.TreeMap Nat Nat :=
  ((∅ : Std.TreeMap Nat Nat).insert 5 4).insert 1 8

/-- Strict key order is asymmetric. -/
private theorem compare_lt_asymm {x y : Nat} (h1 : compare x y = .lt)
    (h2 : compare y x = .lt) : False :=
  Std.OrientedCmp.not_lt_of_lt h1 h2

/-- A tree map's list is pinned by a sorted permutation of it. -/
private theorem toList_eq_of_perm {t : Std.TreeMap Nat Nat} {l : List (Nat × Nat)}
    (hperm : t.toList.Perm l) (hsorted : l.Pairwise (fun a b => compare a.1 b.1 = .lt)) :
    t.toList = l :=
  List.Perm.eq_of_pairwise (le := fun a b => compare a.1 b.1 = .lt)
    (fun _a _b _ _ hab hba => (compare_lt_asymm hab hba).elim)
    Std.TreeMap.ordered_keys_toList hsorted hperm

/-- The one-entry prefix lists its single entry. -/
theorem toList_testHist1 :
    ((∅ : Std.TreeMap Nat Nat).insert 5 4).toList = [(5, 4)] := by
  have hperm := Std.TreeMap.toList_insert_perm
    (t := (∅ : Std.TreeMap Nat Nat)) (k := 5) (v := 4)
  have hempty : (∅ : Std.TreeMap Nat Nat).toList = [] := rfl
  rw [hempty, List.filter_nil] at hperm
  exact List.Perm.eq_singleton hperm

/-- The two-entry history lists its entries in key order. -/
theorem toList_testHist : testHist.toList = [(1, 3), (5, 4)] := by
  have hperm := Std.TreeMap.toList_insert_perm
    (t := (∅ : Std.TreeMap Nat Nat).insert 5 4) (k := 1) (v := 3)
  rw [toList_testHist1] at hperm
  have hfil : ([(5, 4)] : List (Nat × Nat)).filter (¬1 == ·.1) = [(5, 4)] := by decide
  rw [hfil] at hperm
  have hsorted : ([(1, 3), (5, 4)] : List (Nat × Nat)).Pairwise
      (fun a b => compare a.1 b.1 = .lt) := by decide
  unfold testHist
  exact toList_eq_of_perm hperm hsorted

/-- `1` is occupied. -/
theorem testContains1 : testHist.contains 1 = true := by
  simp only [testHist, Std.TreeMap.contains_insert, Std.TreeMap.contains_emptyc]
  decide

/-- `5` is occupied. -/
theorem testContains5 : testHist.contains 5 = true := by
  simp only [testHist, Std.TreeMap.contains_insert, Std.TreeMap.contains_emptyc]
  decide

/-- `0` is vacant. -/
theorem testContains0_absent : testHist.contains 0 = false := by
  simp only [testHist, Std.TreeMap.contains_insert, Std.TreeMap.contains_emptyc]
  decide

/-- `2` is vacant. -/
theorem testContains2_absent : testHist.contains 2 = false := by
  simp only [testHist, Std.TreeMap.contains_insert, Std.TreeMap.contains_emptyc]
  decide

/-- `7` is vacant. -/
theorem testContains7_absent : testHist.contains 7 = false := by
  simp only [testHist, Std.TreeMap.contains_insert, Std.TreeMap.contains_emptyc]
  decide

/-- The history is legal, ending at `7`. -/
theorem testLegal : testHist.toList.foldlM (fun s e ↦ testStep s e.2) 0 = some 7 := by
  rw [toList_testHist]
  decide

/-- The specification instantiated to the test history. -/
theorem testSpec :
    let replay := fun (entries : Std.TreeMap Nat Nat) (through : Option Nat) ↦
      (entries.toList.filter (fun entry ↦
        !through.any (fun cut ↦ compare entry.1 cut == .gt))).foldlM
          (fun state entry ↦ testStep state entry.2) 0
    (∀ (full : Bool) (time : Nat) (update : Nat) (edited : Std.TreeMap Nat Nat),
      run 0 testStep testHist (.insert (full := full) time update) =
          some (edited, PUnit.unit) ↔
        testHist.contains time = false ∧ edited = testHist.insert time update ∧
          ∃ state : Nat, replay edited none = some state) ∧
    (∀ (full : Bool) (time : Nat) (edited : Std.TreeMap Nat Nat),
      run 0 testStep testHist (.erase (full := full) time) = some (edited, PUnit.unit) ↔
        testHist.contains time = true ∧ edited = testHist.erase time ∧
          ∃ state : Nat, replay edited none = some state) ∧
    (∀ (full : Bool) (α : Type) (read : Nat → α),
      run 0 testStep testHist (.query (full := full) read) = some (testHist, read 7)) ∧
    (∀ (time : Nat) (α : Type) (read : Nat → α),
      ∃ state : Nat, replay testHist (some time) = some state ∧
        run 0 testStep testHist (.queryAt time read) = some (testHist, read state)) :=
  run_spec 0 testStep testHist 7 testLegal

/-- A present query reads the present state `7`. -/
theorem testQuery : run 0 testStep testHist (.query (full := false) id) = some (testHist, 7) :=
  testSpec.2.2.1 false Nat id

/-- A historical query before every entry reads the initial state `0`. -/
theorem testQueryAt_early :
    run 0 testStep testHist (.queryAt 0 id) = some (testHist, 0) := by
  obtain ⟨state, hstate, hrun⟩ := testSpec.2.2.2 0 Nat id
  have hrep : ((testHist.toList.filter
      (fun entry ↦ !(Option.some 0).any (fun cut ↦ compare entry.1 cut == .gt))).foldlM
      (fun s e ↦ testStep s e.2) 0) = some 0 := by
    rw [toList_testHist]
    decide
  have h0 : state = 0 := by simpa using hstate.symm.trans hrep
  subst h0
  exact hrun

/-- A historical query between the entries reads the intermediate state `3`. -/
theorem testQueryAt_middle :
    run 0 testStep testHist (.queryAt 3 id) = some (testHist, 3) := by
  obtain ⟨state, hstate, hrun⟩ := testSpec.2.2.2 3 Nat id
  have hrep : ((testHist.toList.filter
      (fun entry ↦ !(Option.some 3).any (fun cut ↦ compare entry.1 cut == .gt))).foldlM
      (fun s e ↦ testStep s e.2) 0) = some 3 := by
    rw [toList_testHist]
    decide
  have h3 : state = 3 := by simpa using hstate.symm.trans hrep
  subst h3
  exact hrun

/-- A historical query after every entry reads the present state `7`. -/
theorem testQueryAt_late :
    run 0 testStep testHist (.queryAt 9 id) = some (testHist, 7) := by
  obtain ⟨state, hstate, hrun⟩ := testSpec.2.2.2 9 Nat id
  have hrep : ((testHist.toList.filter
      (fun entry ↦ !(Option.some 9).any (fun cut ↦ compare entry.1 cut == .gt))).foldlM
      (fun s e ↦ testStep s e.2) 0) = some 7 := by
    rw [toList_testHist]
    decide
  have h7 : state = 7 := by simpa using hstate.symm.trans hrep
  subst h7
  exact hrun

/-- Inserting at the vacant time `0` lists the new entry first, before the two recorded entries. -/
theorem toList_testHist_insert0 :
    (testHist.insert 0 1).toList = [(0, 1), (1, 3), (5, 4)] := by
  have hperm := Std.TreeMap.toList_insert_perm (t := testHist) (k := 0) (v := 1)
  rw [toList_testHist] at hperm
  have hfil : ([(1, 3), (5, 4)] : List (Nat × Nat)).filter (¬0 == ·.1) =
      [(1, 3), (5, 4)] := by decide
  rw [hfil] at hperm
  have hsorted : ([(0, 1), (1, 3), (5, 4)] : List (Nat × Nat)).Pairwise
      (fun a b => compare a.1 b.1 = .lt) := by decide
  exact toList_eq_of_perm hperm hsorted

/-- An insertion at a vacant time with a legal edited history succeeds. -/
theorem testInsert_success :
    run 0 testStep testHist (.insert (full := true) 0 1) =
      some (testHist.insert 0 1, PUnit.unit) := by
  have hiff := testSpec.1 true 0 1 (testHist.insert 0 1)
  rw [hiff]
  refine ⟨?_, rfl, ?_⟩
  · exact testContains0_absent
  · have hrep : (((testHist.insert 0 1).toList.filter
        (fun entry ↦ !Option.none.any (fun cut ↦ compare entry.1 cut == .gt))).foldlM
        (fun s e ↦ testStep s e.2) 0) = some 8 := by
      rw [toList_testHist_insert0]
      decide
    exact ⟨8, hrep⟩

/-- Appending the latest entry lists it last. -/
theorem toList_testHist_insert7 :
    (testHist.insert 7 1).toList = [(1, 3), (5, 4), (7, 1)] := by
  have hperm := Std.TreeMap.toList_insert_perm (t := testHist) (k := 7) (v := 1)
  rw [toList_testHist] at hperm
  have hfil : ([(1, 3), (5, 4)] : List (Nat × Nat)).filter (¬7 == ·.1) =
      [(1, 3), (5, 4)] := by decide
  rw [hfil] at hperm
  have hreorder : ([(7, 1), (1, 3), (5, 4)] : List (Nat × Nat)).Perm
      [(1, 3), (5, 4), (7, 1)] := by decide
  have hsorted : ([(1, 3), (5, 4), (7, 1)] : List (Nat × Nat)).Pairwise
      (fun a b => compare a.1 b.1 = .lt) := by decide
  exact toList_eq_of_perm (hperm.trans hreorder) hsorted

/-- An ordinary present update, after all recorded times, succeeds. -/
theorem testInsert_present :
    run 0 testStep testHist (.insert (full := false) 7 1) =
      some (testHist.insert 7 1, PUnit.unit) := by
  have hiff := testSpec.1 false 7 1 (testHist.insert 7 1)
  rw [hiff]
  refine ⟨?_, rfl, ?_⟩
  · exact testContains7_absent
  · have hrep : (((testHist.insert 7 1).toList.filter
        (fun entry ↦ !Option.none.any (fun cut ↦ compare entry.1 cut == .gt))).foldlM
        (fun s e ↦ testStep s e.2) 0) = some 8 := by
      rw [toList_testHist_insert7]
      decide
    exact ⟨8, hrep⟩

/-- Inserting at an occupied time fails. -/
theorem testInsert_occupied_fails :
    run 0 testStep testHist (.insert (full := false) 1 99) = none := by
  cases hrun : run 0 testStep testHist (.insert (full := false) 1 99) with
  | none => exact hrun
  | some val =>
    obtain ⟨edited, resp⟩ := val
    cases resp
    have hiff := testSpec.1 false 1 99 edited
    have hcon := (hiff.mp hrun).1
    simp [testContains1] at hcon

/-- An insertion that breaks a later update fails. -/
theorem testInsert_illegal_fails :
    run 0 testStep testHist (.insert (full := false) 0 9) = none := by
  have hperm := Std.TreeMap.toList_insert_perm (t := testHist) (k := 0) (v := 9)
  rw [toList_testHist] at hperm
  have hfil : ([(1, 3), (5, 4)] : List (Nat × Nat)).filter (¬0 == ·.1) =
      [(1, 3), (5, 4)] := by decide
  rw [hfil] at hperm
  have hsorted : ([(0, 9), (1, 3), (5, 4)] : List (Nat × Nat)).Pairwise
      (fun a b => compare a.1 b.1 = .lt) := by decide
  have hpinned := toList_eq_of_perm hperm hsorted
  have hnone : (((testHist.insert 0 9).toList.filter
      (fun entry ↦ !Option.none.any (fun cut ↦ compare entry.1 cut == .gt))).foldlM
      (fun s e ↦ testStep s e.2) 0) = none := by
    rw [hpinned]
    decide
  cases hrun : run 0 testStep testHist (.insert (full := false) 0 9) with
  | none => exact hrun
  | some val =>
    obtain ⟨edited, resp⟩ := val
    cases resp
    have hiff := testSpec.1 false 0 9 edited
    obtain ⟨_, hedit, state, hstate⟩ := hiff.mp hrun
    subst hedit
    exact absurd (hstate.symm.trans hnone) (by simp)

/-- Deleting the last entry leaves the first. -/
theorem toList_testHist_erase5 : (testHist.erase 5).toList = [(1, 3)] := by
  have hlen : (testHist.erase 5).toList.length = 1 := by
    rw [Std.TreeMap.length_toList, Std.TreeMap.size_erase, testContains5]
    simp only [testHist, Std.TreeMap.size_insert, Std.TreeMap.contains_insert,
      Std.TreeMap.contains_emptyc]
    decide
  have hmem : (1, 3) ∈ (testHist.erase 5).toList := by
    rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.getElem?_erase]
    have h51 : compare (5 : Nat) 1 ≠ .eq := by decide
    rw [ite_eq_right h51]
    unfold testHist
    rw [Std.TreeMap.getElem?_insert]
    have h11 : compare (1 : Nat) 1 = .eq := Std.compare_self
    rw [ite_eq_left h11]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  rw [ha] at hmem
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact ha

/-- Deleting an occupied time with a legal edited history succeeds. -/
theorem testErase_success :
    run 0 testStep testHist (.erase (full := false) 5) =
      some (testHist.erase 5, PUnit.unit) := by
  have hiff := testSpec.2.1 false 5 (testHist.erase 5)
  rw [hiff]
  refine ⟨?_, rfl, ?_⟩
  · exact testContains5
  · have hrep : (((testHist.erase 5).toList.filter
        (fun entry ↦ !Option.none.any (fun cut ↦ compare entry.1 cut == .gt))).foldlM
        (fun s e ↦ testStep s e.2) 0) = some 3 := by
      rw [toList_testHist_erase5]
      decide
    exact ⟨3, hrep⟩

/-- Deleting a vacant time fails. -/
theorem testErase_vacant_fails :
    run 0 testStep testHist (.erase (full := false) 2) = none := by
  cases hrun : run 0 testStep testHist (.erase (full := false) 2) with
  | none => exact hrun
  | some val =>
    obtain ⟨edited, resp⟩ := val
    cases resp
    have hiff := testSpec.2.1 false 2 edited
    have hcon := (hiff.mp hrun).1
    simp [testContains2_absent] at hcon

/-- The reverse-subtraction history lists its entries in key order. -/
theorem toList_testSubHist : testSubHist.toList = [(1, 8), (5, 4)] := by
  have hperm := Std.TreeMap.toList_insert_perm
    (t := (∅ : Std.TreeMap Nat Nat).insert 5 4) (k := 1) (v := 8)
  rw [toList_testHist1] at hperm
  have hfil : ([(5, 4)] : List (Nat × Nat)).filter (¬1 == ·.1) = [(5, 4)] := by decide
  rw [hfil] at hperm
  have hsorted : ([(1, 8), (5, 4)] : List (Nat × Nat)).Pairwise
      (fun a b => compare a.1 b.1 = .lt) := by decide
  unfold testSubHist
  exact toList_eq_of_perm hperm hsorted

/-- `1` is occupied in the reverse-subtraction history. -/
theorem testSubContains1 : testSubHist.contains 1 = true := by
  simp only [testSubHist, Std.TreeMap.contains_insert, Std.TreeMap.contains_emptyc]
  decide

/-- The reverse-subtraction history is legal, ending at `1`. -/
theorem testSubLegal : testSubHist.toList.foldlM (fun s e ↦ testSubStep s e.2) 5 = some 1 := by
  rw [toList_testSubHist]
  decide

/-- Deleting the first entry leaves the second. -/
theorem toList_testSubHist_erase1 : (testSubHist.erase 1).toList = [(5, 4)] := by
  have hlen : (testSubHist.erase 1).toList.length = 1 := by
    rw [Std.TreeMap.length_toList, Std.TreeMap.size_erase, testSubContains1]
    simp only [testSubHist, Std.TreeMap.size_insert, Std.TreeMap.contains_insert,
      Std.TreeMap.contains_emptyc]
    decide
  have hmem : (5, 4) ∈ (testSubHist.erase 1).toList := by
    rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.getElem?_erase]
    have h15 : compare (1 : Nat) 5 ≠ .eq := by decide
    rw [ite_eq_right h15]
    unfold testSubHist
    rw [Std.TreeMap.getElem?_insert]
    rw [ite_eq_right h15]
    rw [Std.TreeMap.getElem?_insert]
    have h55 : compare (5 : Nat) 5 = .eq := Std.compare_self
    rw [ite_eq_left h55]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  rw [ha] at hmem
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact ha

/-- Deleting an occupied time fails when a later update becomes illegal without it. -/
theorem testErase_illegal_fails :
    run 5 testSubStep testSubHist (.erase (full := false) 1) = none := by
  have hspec := run_spec 5 testSubStep testSubHist 1 testSubLegal
  have hnone : ((((testSubHist.erase 1).toList.filter
      (fun entry ↦ !Option.none.any (fun cut ↦ compare entry.1 cut == .gt))).foldlM
      (fun s e ↦ testSubStep s e.2) 5)) = none := by
    rw [toList_testSubHist_erase1]
    decide
  cases hrun : run 5 testSubStep testSubHist (.erase (full := false) 1) with
  | none => exact hrun
  | some val =>
    obtain ⟨edited, resp⟩ := val
    cases resp
    have hiff := hspec.2.1 false 1 edited
    obtain ⟨_, hedit, state, hstate⟩ := hiff.mp hrun
    subst hedit
    exact absurd (hstate.symm.trans hnone) (by simp)

/-- The empty history is legal at the initial state. -/
theorem testEmptyLegal :
    testEmptyHist.toList.foldlM (fun s e ↦ testStep s e.2) 0 = some 0 := by
  have hempty : testEmptyHist.toList = [] := rfl
  rw [hempty]
  decide

/-- A present query on the empty history reads the initial state. -/
theorem testEmptyQuery :
    run 0 testStep testEmptyHist (.query (full := true) id) = some (testEmptyHist, 0) :=
  (run_spec 0 testStep testEmptyHist 0 testEmptyLegal).2.2.1 true Nat id

end CSLibExtTest.ComputerScience.RetroactiveHistory
