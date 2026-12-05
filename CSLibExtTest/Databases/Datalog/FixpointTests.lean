/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Datalog.Fixpoint

/-!
# Tests for the fixpoint semantics of Datalog

Transitive closure, `T(x, y) ← E(x, y)` and `T(x, z) ← E(x, y), T(y, z)` with `E = 0`, `T = 1`,
on the path `0 → 1 → 2 → 3`: the least fixpoint is the input plus `T(i, j)` for `i < j`, naive
iteration needs exactly three steps, and the stabilization bound is `16`. An unsafe rule derives
a fact outside the input and the possible intensional facts over `[0, 1, 2, 3]`.
-/

@[expose] public section

namespace Cslib.Databases.DatalogFixpointTests

open Cslib.Databases.ConjunctiveQueries.WithConstants Cslib.Databases.Datalog

/-- `T(x, y) ← E(x, y)`. -/
def tcBase : Rule := ⟨1, ⟨[.var 0, .var 1], [(0, [.var 0, .var 1])]⟩⟩

/-- `T(x, z) ← E(x, y), T(y, z)`. -/
def tcStep : Rule := ⟨1, ⟨[.var 0, .var 2], [(0, [.var 0, .var 1]), (1, [.var 1, .var 2])]⟩⟩

/-- The transitive closure program. -/
def tc : Program := [tcBase, tcStep]

/-- The path `0 → 1 → 2 → 3`: the facts `E(0, 1)`, `E(1, 2)` and `E(2, 3)`. -/
def path4 : Finset Fact := {(0, [0, 1]), (0, [1, 2]), (0, [2, 3])}

/-- The path together with its transitive closure `T(i, j)` for `0 ≤ i < j ≤ 3`. -/
def tcPath4 : Finset Fact :=
  path4 ∪ {(1, [0, 1]), (1, [1, 2]), (1, [2, 3]), (1, [0, 2]), (1, [1, 3]), (1, [0, 3])}

/-- A path fact is in the least fixpoint: the input is contained in it. -/
private theorem mem_lfp_of_mem_path4 (f : Fact) (hf : f ∈ (↑path4 : Set Fact)) :
    f ∈ (tc.immConseq ↑path4).lfp := by
  rw [← (tc.immConseq ↑path4).map_lfp]
  exact Set.mem_union_left _ hf

/-- A consequence of `tc` on the least fixpoint is in the least fixpoint. -/
private theorem mem_lfp_of_mem_conseq (f : Fact)
    (hf : f ∈ tc.conseq (tc.immConseq ↑path4).lfp) :
    f ∈ (tc.immConseq ↑path4).lfp := by
  rw [← (tc.immConseq ↑path4).map_lfp]
  exact Set.mem_union_right _ hf

/-- Every iterate from the input stays below the least fixpoint. -/
private theorem iterate_le_lfp (n : ℕ) :
    (tc.immConseq ↑path4)^[n] ↑path4 ⊆ (tc.immConseq ↑path4).lfp := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, ← (tc.immConseq ↑path4).map_lfp]
    exact Set.subset_union_left
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (tc.immConseq ↑path4).map_le_lfp ih

/-- The input stays inside every iterate from it. -/
private theorem path4_subset_iterate (n : ℕ) :
    (↑path4 : Set Fact) ⊆ (tc.immConseq ↑path4)^[n] ↑path4 := by
  induction n with
  | zero =>
    intro f hf
    exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Set.subset_union_left

/-- Each iterate from the input is contained in the next. -/
private theorem iterate_subset_succ (m : ℕ) :
    (tc.immConseq ↑path4)^[m] ↑path4 ⊆ (tc.immConseq ↑path4)^[m + 1] ↑path4 := by
  have hsucc : ∀ m, (tc.immConseq ↑path4)^[m + 1] (↑path4 : Set Fact) =
      (tc.immConseq ↑path4) ((tc.immConseq ↑path4)^[m] ↑path4) :=
    fun m => Function.iterate_succ_apply' _ m _
  induction m with
  | zero =>
    rw [hsucc]
    exact Set.subset_union_left
  | succ m ih =>
    rw [hsucc m] at ih
    rw [hsucc (m + 1), hsucc m]
    exact (tc.immConseq ↑path4).monotone ih

/-- A fact over relation `0` is never a consequence of `tc`: both rules head `1`. -/
private theorem not_mem_conseq_of_rel_zero (K : Set Fact) (t : List ℕ)
    (h : ((0, t) : Fact) ∈ tc.conseq K) : False := by
  obtain ⟨R, hR, _, _, hhead⟩ := h
  simp [tc] at hR
  rcases hR with rfl | rfl
  · simp [tcBase] at hhead
  · simp [tcStep] at hhead

/-- The transitive closure program is safe. -/
theorem tc_safe : tc.Safe := by
  intro R hR v hv
  simp [tc, tcBase, tcStep] at hR
  rcases hR with rfl | rfl <;> simp at hv ⊢ <;> omega

/-- The input mentions only the relation `E`, which heads no rule of `tc`. -/
theorem path4_edb : ∀ f ∈ (path4 : Set Fact), ¬ tc.IsIDB f.1 := by
  intro f hf hIDB
  obtain ⟨R, hR, hrel⟩ := hIDB
  simp [path4] at hf
  simp [tc, tcBase, tcStep] at hR
  rcases hf with rfl | rfl | rfl <;> rcases hR with rfl | rfl <;> simp at hrel

/-- The least fixpoint of the operator with input `path4` is the transitive closure. -/
theorem lfp_tc_path4 : (tc.immConseq ↑path4).lfp = ↑tcPath4 := by
  apply le_antisymm
  · apply OrderHom.lfp_le
    change (↑path4 ∪ tc.conseq ↑tcPath4) ⊆ ↑tcPath4
    rw [Set.union_subset_iff]
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_subset]
      decide
    · rintro f ⟨R, hR, σ, hb, rfl⟩
      simp [tc] at hR
      rcases hR with rfl | rfl
      · simp [tcBase, tcPath4, path4, BodyHolds] at hb ⊢
        rcases hb with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
      · simp [tcStep, tcPath4, path4, BodyHolds] at hb ⊢
        obtain ⟨h1, h2⟩ := hb
        rcases h1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
          rcases h2 with ⟨g0, g1⟩ | ⟨g0, g1⟩ | ⟨g0, g1⟩ |
            ⟨g0, g1⟩ | ⟨g0, g1⟩ | ⟨g0, g1⟩ <;>
          omega
  · have hE01 : ((0, [0, 1]) : Fact) ∈ (tc.immConseq ↑path4).lfp :=
      mem_lfp_of_mem_path4 _ (by rw [Finset.mem_coe]; decide)
    have hE12 : ((0, [1, 2]) : Fact) ∈ (tc.immConseq ↑path4).lfp :=
      mem_lfp_of_mem_path4 _ (by rw [Finset.mem_coe]; decide)
    have hE23 : ((0, [2, 3]) : Fact) ∈ (tc.immConseq ↑path4).lfp :=
      mem_lfp_of_mem_path4 _ (by rw [Finset.mem_coe]; decide)
    have hT01 : ((1, [0, 1]) : Fact) ∈ (tc.immConseq ↑path4).lfp := by
      apply mem_lfp_of_mem_conseq
      refine ⟨tcBase, by simp [tc], (fun v => [0, 1].getD v 0), ?_, rfl⟩
      simp [tcBase, BodyHolds]
      exact hE01
    have hT12 : ((1, [1, 2]) : Fact) ∈ (tc.immConseq ↑path4).lfp := by
      apply mem_lfp_of_mem_conseq
      refine ⟨tcBase, by simp [tc], (fun v => [1, 2].getD v 0), ?_, rfl⟩
      simp [tcBase, BodyHolds]
      exact hE12
    have hT23 : ((1, [2, 3]) : Fact) ∈ (tc.immConseq ↑path4).lfp := by
      apply mem_lfp_of_mem_conseq
      refine ⟨tcBase, by simp [tc], (fun v => [2, 3].getD v 0), ?_, rfl⟩
      simp [tcBase, BodyHolds]
      exact hE23
    have hT02 : ((1, [0, 2]) : Fact) ∈ (tc.immConseq ↑path4).lfp := by
      apply mem_lfp_of_mem_conseq
      refine ⟨tcStep, by simp [tc], (fun v => [0, 1, 2].getD v 0), ?_, rfl⟩
      simp [tcStep, BodyHolds]
      exact ⟨hE01, hT12⟩
    have hT13 : ((1, [1, 3]) : Fact) ∈ (tc.immConseq ↑path4).lfp := by
      apply mem_lfp_of_mem_conseq
      refine ⟨tcStep, by simp [tc], (fun v => [1, 2, 3].getD v 0), ?_, rfl⟩
      simp [tcStep, BodyHolds]
      exact ⟨hE12, hT23⟩
    have hT03 : ((1, [0, 3]) : Fact) ∈ (tc.immConseq ↑path4).lfp := by
      apply mem_lfp_of_mem_conseq
      refine ⟨tcStep, by simp [tc], (fun v => [0, 1, 3].getD v 0), ?_, rfl⟩
      simp [tcStep, BodyHolds]
      exact ⟨hE01, hT13⟩
    intro f hf
    rw [Finset.mem_coe] at hf
    simp only [tcPath4, path4, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hf
    rcases hf with (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hE01
    · exact hE12
    · exact hE23
    · exact hT01
    · exact hT12
    · exact hT23
    · exact hT02
    · exact hT13
    · exact hT03

/-- The minimum model of the program containing the path is the transitive closure. -/
theorem minModel_tc_path4 : tc.minModel ↑path4 = ↑tcPath4 := by
  rw [← Program.lfp_immConseq_eq_minModel, lfp_tc_path4]

/-- There is no path from `3` back to `0`. -/
theorem not_mem_lfp_tc_path4 : ((1, [3, 0]) : Fact) ∉ (tc.immConseq ↑path4).lfp := by
  rw [lfp_tc_path4, Finset.mem_coe]
  decide

/-- Three naive iterations from the input reach the transitive closure. -/
theorem iterate_three_tc_path4 : (tc.immConseq ↑path4)^[3] ↑path4 = ↑tcPath4 := by
  have hJ1 : (tc.immConseq ↑path4)^[1] (↑path4 : Set Fact) =
      (tc.immConseq ↑path4) ↑path4 := rfl
  have hJ2 : (tc.immConseq ↑path4)^[2] (↑path4 : Set Fact) =
      (tc.immConseq ↑path4) ((tc.immConseq ↑path4)^[1] ↑path4) := rfl
  have hJ3 : (tc.immConseq ↑path4)^[3] (↑path4 : Set Fact) =
      (tc.immConseq ↑path4) ((tc.immConseq ↑path4)^[2] ↑path4) := rfl
  have h13 : (tc.immConseq ↑path4)^[1] ↑path4 ⊆ (tc.immConseq ↑path4)^[3] ↑path4 :=
    (iterate_subset_succ 1).trans (iterate_subset_succ 2)
  have h23 : (tc.immConseq ↑path4)^[2] ↑path4 ⊆ (tc.immConseq ↑path4)^[3] ↑path4 :=
    iterate_subset_succ 2
  apply le_antisymm
  · rw [← lfp_tc_path4]
    exact iterate_le_lfp 3
  · have hT01 : ((1, [0, 1]) : Fact) ∈ (tc.immConseq ↑path4)^[1] ↑path4 := by
      rw [hJ1]
      refine Set.mem_union_right _ ⟨tcBase, by simp [tc],
        (fun v => [0, 1].getD v 0), ?_, rfl⟩
      simp [tcBase, BodyHolds]
      decide
    have hT12 : ((1, [1, 2]) : Fact) ∈ (tc.immConseq ↑path4)^[1] ↑path4 := by
      rw [hJ1]
      refine Set.mem_union_right _ ⟨tcBase, by simp [tc],
        (fun v => [1, 2].getD v 0), ?_, rfl⟩
      simp [tcBase, BodyHolds]
      decide
    have hT23 : ((1, [2, 3]) : Fact) ∈ (tc.immConseq ↑path4)^[1] ↑path4 := by
      rw [hJ1]
      refine Set.mem_union_right _ ⟨tcBase, by simp [tc],
        (fun v => [2, 3].getD v 0), ?_, rfl⟩
      simp [tcBase, BodyHolds]
      decide
    have hT02 : ((1, [0, 2]) : Fact) ∈ (tc.immConseq ↑path4)^[2] ↑path4 := by
      rw [hJ2]
      refine Set.mem_union_right _ ⟨tcStep, by simp [tc],
        (fun v => [0, 1, 2].getD v 0), ?_, rfl⟩
      simp [tcStep, BodyHolds]
      refine ⟨?_, ?_⟩
      · exact path4_subset_iterate 1 (by rw [Finset.mem_coe]; decide)
      · exact hT12
    have hT13 : ((1, [1, 3]) : Fact) ∈ (tc.immConseq ↑path4)^[2] ↑path4 := by
      rw [hJ2]
      refine Set.mem_union_right _ ⟨tcStep, by simp [tc],
        (fun v => [1, 2, 3].getD v 0), ?_, rfl⟩
      simp [tcStep, BodyHolds]
      refine ⟨?_, ?_⟩
      · exact path4_subset_iterate 1 (by rw [Finset.mem_coe]; decide)
      · exact hT23
    have hT03 : ((1, [0, 3]) : Fact) ∈ (tc.immConseq ↑path4)^[3] ↑path4 := by
      rw [hJ3]
      refine Set.mem_union_right _ ⟨tcStep, by simp [tc],
        (fun v => [0, 1, 3].getD v 0), ?_, rfl⟩
      simp [tcStep, BodyHolds]
      refine ⟨?_, ?_⟩
      · exact path4_subset_iterate 2 (by rw [Finset.mem_coe]; decide)
      · exact hT13
    intro f hf
    rw [Finset.mem_coe] at hf
    simp only [tcPath4, path4, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hf
    rcases hf with (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact path4_subset_iterate 3 (by rw [Finset.mem_coe]; decide)
    · exact path4_subset_iterate 3 (by rw [Finset.mem_coe]; decide)
    · exact path4_subset_iterate 3 (by rw [Finset.mem_coe]; decide)
    · exact h13 hT01
    · exact h13 hT12
    · exact h13 hT23
    · exact h23 hT02
    · exact h23 hT13
    · exact hT03

/-- Two naive iterations do not reach the transitive closure: the fact `T(0, 3)` needs
a path of length three. -/
theorem not_mem_iterate_two_tc_path4 :
    ((1, [0, 3]) : Fact) ∉ (tc.immConseq ↑path4)^[2] ↑path4 := by
  have hJ2 : (tc.immConseq ↑path4)^[2] (↑path4 : Set Fact) =
      (tc.immConseq ↑path4) ((tc.immConseq ↑path4)^[1] ↑path4) := rfl
  intro hmem
  rw [hJ2] at hmem
  obtain hpath | hconseq := hmem
  · rw [Finset.mem_coe] at hpath
    exact absurd hpath (by decide)
  · obtain ⟨R, hR, σ, hb, hhead⟩ := hconseq
    simp [tc] at hR
    rcases hR with rfl | rfl
    · simp [tcBase] at hhead
      simp [tcBase, BodyHolds] at hb
      obtain hbp | hbc := hb
      · simp [path4] at hbp
        rcases hbp with h | h | h <;> omega
      · exact not_mem_conseq_of_rel_zero _ _ hbc
    · simp [tcStep] at hhead
      simp [tcStep, BodyHolds] at hb
      obtain ⟨h1, h2⟩ := hb
      obtain h1p | h1c := h1
      · simp [path4] at h1p
        rcases h1p with hE | hE | hE
        · obtain h2p | h2c := h2
          · simp [path4] at h2p
          · obtain ⟨R2, hR2, σ2, hb2, hhead2⟩ := h2c
            simp [tc] at hR2
            rcases hR2 with rfl | rfl
            · simp [tcBase] at hhead2
              simp [tcBase, BodyHolds] at hb2
              simp [path4] at hb2
              rcases hb2 with h | h | h <;> omega
            · simp [tcStep] at hhead2
              simp [tcStep, BodyHolds] at hb2
              obtain ⟨hb2a, hb2b⟩ := hb2
              simp [path4] at hb2b
        · omega
        · omega
      · exact not_mem_conseq_of_rel_zero _ _ h1c

/-- The iterates of `T_P` from the input agree: three steps of `T_P` give the closure. -/
theorem iterate_T_three_tc_path4 : tc.T^[3] ↑path4 = ↑tcPath4 := by
  rw [Program.iterate_T_eq_iterate_immConseq _ path4_edb,
    iterate_three_tc_path4]

/-- Over the domain `[0, 1, 2, 3]` the program has `16` possible intensional facts. -/
theorem card_possibleIDB_tc : (tc.possibleIDB [0, 1, 2, 3]).card = 16 := by
  decide

/-- The stabilization theorem at the bound `16`. -/
theorem iterate_sixteen_tc_path4 :
    (tc.immConseq ↑path4)^[16] ↑path4 = (tc.immConseq ↑path4).lfp := by
  exact Program.iterate_immConseq_eq_lfp tc tc_safe path4 [0, 1, 2, 3]
    (by decide) (by decide) card_possibleIDB_tc.le

/-- `U(w) ← E(x, y)`, with `U = 2`: the head variable `w` does not occur in the body. -/
def unsafeRule : Rule := ⟨2, ⟨[.var 3], [(0, [.var 0, .var 1])]⟩⟩

/-- The program with the single rule `U(w) ← E(x, y)`. -/
def unsafeProg : Program := [unsafeRule]

/-- The program `U(w) ← E(x, y)` is not safe. -/
theorem not_safe_unsafeProg : ¬ unsafeProg.Safe := by
  intro h
  have hR := h unsafeRule (by simp [unsafeProg])
  have h3 := hR 3 (by simp [unsafeRule])
  simp [unsafeRule] at h3

/-- Without safety the conclusion of `Program.lfp_immConseq_subset` fails: from the path, the
unsafe rule derives `U(7)`, which lies neither in the input nor among the possible intensional
facts over `[0, 1, 2, 3]`. -/
theorem unsafe_lfp_not_subset :
    ((2, [7]) : Fact) ∈ (unsafeProg.immConseq ↑path4).lfp ∧
      ((2, [7]) : Fact) ∉ (↑path4 ∪ ↑(unsafeProg.possibleIDB [0, 1, 2, 3]) : Set Fact) := by
  constructor
  · rw [← (unsafeProg.immConseq ↑path4).map_lfp]
    refine Set.mem_union_right _ ⟨unsafeRule, by simp [unsafeProg],
      (fun v => if v = 3 then 7 else v), ?_, rfl⟩
    simp [unsafeRule, BodyHolds]
    rw [← (unsafeProg.immConseq ↑path4).map_lfp]
    refine Set.mem_union_left _ ?_
    rw [Finset.mem_coe]
    decide
  · intro h
    obtain h1 | h2 := h
    · rw [Finset.mem_coe] at h1
      exact absurd h1 (by decide)
    · rw [Finset.mem_coe] at h2
      exact absurd h2 (by decide)

/-- `Program.isLeast_minModel_fixedPoints_T` at the transitive-closure program and path
database: the minimum model is the least fixpoint of `tc.T` containing the path. -/
theorem isLeast_minModel_fixedPoints_T_tc_path4 :
    IsLeast {K | (↑path4 : Set Fact) ⊆ K ∧ tc.T K = K} (tc.minModel ↑path4) := by
  exact Program.isLeast_minModel_fixedPoints_T tc path4_edb

/-- `Program.minModel_eq_iSup_iterate_T` at the transitive-closure program and path database:
the minimum model is the union of the `T` iterates from the path. -/
theorem minModel_eq_iSup_iterate_T_tc_path4 :
    tc.minModel ↑path4 = ⨆ n, tc.T^[n] ↑path4 := by
  exact Program.minModel_eq_iSup_iterate_T tc path4_edb

/-- `Program.lfp_immConseq_eq_iSup_iterate` at the transitive-closure program and path
database: the least fixpoint is the union of the naive iterates from the path. -/
theorem lfp_immConseq_eq_iSup_iterate_tc_path4 :
    (tc.immConseq ↑path4).lfp = ⨆ n, (tc.immConseq ↑path4)^[n] ↑path4 := by
  exact Program.lfp_immConseq_eq_iSup_iterate tc ↑path4

/-- `S(x) ← E(x, 7)`, with `S = 3`: the body mentions the constant `7`. -/
def constBodyRule : Rule := ⟨3, ⟨[.var 0], [(0, [.var 0, .const 7])]⟩⟩

/-- The database with the facts `E(1, 7)` and `E(2, 9)`: the rule derives `S(1)` from the first
and, since `9` is not the constant `7`, nothing from the second. -/
def constDB : Cslib.Databases.ConjunctiveQueries.DB :=
  fun r => if r = 0 then {[1, 7], [2, 9]} else ∅

/-- On `constDB`, the rule derives `S(1)`: `(3, [1])` is an immediate consequence through
`Rule.conseq_ofDB` and `bodyHolds_ofDB`. -/
theorem mem_conseq_ofDB_constBody :
    ((3, [1]) : Fact) ∈ constBodyRule.conseq (ofDB constDB) := by
  rw [Rule.conseq_ofDB]
  refine ⟨rfl, ?_⟩
  rw [mem_answers]
  refine ⟨fun _ => 1, ?_, rfl⟩
  rw [← bodyHolds_ofDB]
  intro a ha
  simp [constBodyRule] at ha
  subst ha
  show ((0, [1, 7]) : Fact) ∈ ofDB constDB
  show [1, 7] ∈ constDB 0
  simp [constDB]

/-- On `constDB`, the rule does not derive `S(2)`: the only fact of `E` whose first entry is `2`
is `E(2, 9)`, and `9` is not the constant `7`, so the constant in the body is really checked. -/
theorem not_mem_conseq_ofDB_constBody :
    ((3, [2]) : Fact) ∉ constBodyRule.conseq (ofDB constDB) := by
  rw [Rule.conseq_ofDB]
  rintro ⟨-, h⟩
  rw [mem_answers] at h
  obtain ⟨σ, hσ, hhead⟩ := h
  have h0 := hσ (0, [.var 0, .const 7]) (by simp [constBodyRule])
  simp [constBodyRule, Term.eval] at hhead
  simp [constDB, Term.eval, hhead] at h0

/-- The singleton input `{T(0, 3)}`: an intensional fact with no `E` facts. -/
def tSingleton : Finset Fact := {(1, [0, 3])}

/-- The relation `T` heads a rule of `tc`. -/
private theorem tc_isIDB_one : tc.IsIDB 1 := ⟨tcBase, by simp [tc], rfl⟩

/-- No rule of `tc` fires on the singleton `{T(0, 3)}`: both rules need an `E` fact. -/
private theorem conseq_tSingleton_eq_empty : tc.conseq ↑tSingleton = ∅ := by
  ext f
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨R, hR, σ, hb, rfl⟩
  simp [tc] at hR
  rcases hR with rfl | rfl
  · have h := hb (0, [.var 0, .var 1]) (by simp [tcBase])
    rw [Finset.mem_coe, tSingleton, Finset.mem_singleton] at h
    simp at h
  · have h := hb (0, [.var 0, .var 1]) (by simp [tcStep])
    rw [Finset.mem_coe, tSingleton, Finset.mem_singleton] at h
    simp at h

/-- With input `{T(0, 3)}` and no `E` facts, `tc.T` is empty: the input fact is intensional,
so it is dropped, and no rule fires. -/
theorem T_tSingleton_eq_empty : tc.T ↑tSingleton = ∅ := by
  have hIDB : {f | f ∈ (↑tSingleton : Set Fact) ∧ ¬ tc.IsIDB f.1} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hf, hnIDB⟩
    rw [Finset.mem_coe, tSingleton, Finset.mem_singleton] at hf
    subst hf
    exact hnIDB tc_isIDB_one
  change ({f | f ∈ (↑tSingleton : Set Fact) ∧ ¬ tc.IsIDB f.1} ∪ tc.conseq ↑tSingleton) = ∅
  rw [hIDB, conseq_tSingleton_eq_empty, Set.empty_union]

/-- With input `{T(0, 3)}` and no `E` facts, the operator with input fixes the input: no rule
fires, so `I ∪ tc.conseq I = I`. -/
theorem immConseq_tSingleton_self : tc.immConseq ↑tSingleton ↑tSingleton = ↑tSingleton := by
  change (↑tSingleton ∪ tc.conseq ↑tSingleton) = ↑tSingleton
  rw [conseq_tSingleton_eq_empty, Set.union_empty]

/-- On the singleton fixture, every fact of the bounded construction is intensional: the
construction adds no non-head facts to the input. -/
theorem all_isIDB_union_tSingleton :
    ∀ e ∈ (↑tSingleton ∪ ↑(tc.possibleIDB [0, 3]) : Set Fact), tc.IsIDB e.1 := by
  intro e he
  obtain hI | hP := he
  · rw [Finset.mem_coe, tSingleton, Finset.mem_singleton] at hI
    subst hI
    exact tc_isIDB_one
  · rw [Finset.mem_coe] at hP
    exact Program.isIDB_of_mem_possibleIDB tc [0, 3] e hP

end Cslib.Databases.DatalogFixpointTests
