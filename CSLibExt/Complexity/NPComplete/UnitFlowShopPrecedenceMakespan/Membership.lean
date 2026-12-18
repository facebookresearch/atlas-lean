/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespanDefs

import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Verifier.BinaryOrder
import CSLibExt.Computability.Complexity.FramedCNF.Block
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.CookLevin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.BitOps
import MathlibExt.Computability.TuringMachine.Cleanup
import MathlibExt.Computability.TuringMachine.Program
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import MathlibExt.Computability.TuringMachine.StackEmbedding

/-!
# FLOW SHOP F|p_ij=1;prec|Cmax belongs to NP

This module proves `unitFlowShopPrecedenceMakespan_mem_NP`.

A certificate for a nonempty job list is the canonical encoding of the schedule rows, one list of
start times `σ 0 j, …, σ (m - 1) j` per job `j`, bounded in length by `3|x|(2|x| + 1)`.
Instances with an empty job list are decided directly by a finite-state scan on the raw framing
(`m > 0` and `A = []`, allowing `K = 0`). For nonempty job lists, the verifier combines:

* finite-state checks that the raw input has four canonical fields and every job entry decodes to
  `1` (`decodeNat bits = 1 ↔ bits = [true]`);
* `FlowShopScheduling.Verification.check` on the instance with the precedence field dropped,
  verifying `m > 0`, `K > 0`, row dimensions, machine-order constraints, non-overlap, and deadline;
* a linear-time multi-stack machine extracting the first and last start time of each schedule row,
  followed by finite-state normalization of each natural number payload;
* a polynomial-time multi-stack machine reusing `ListNatPair`, binary index decrement (`decBits`),
  and `BinaryOrder` to check `i < n`, `j < n`, and `last(row i) < first(row j)` for every arc
  `(i, j) ∈ A`.

Because a valid flow-shop schedule on `m > 0` machines forces `σ 0 i < σ 0 j` along every arc
`(i, j) ∈ A`, acyclicity of the precedence relation follows automatically from schedule existence.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan

section MathHelpers

open MetaMathlibExt.BitstringEncoding Computability
open Cslib.Complexity.FramedCNF

private theorem undelimit_lt {x p r : List Bool} (h : undelimit x = some (p, r)) :
    r.length < x.length := by
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h]
  simp only [List.length_append, length_delimit]
  omega

private theorem decodeNat_eq_one_iff (bits : List Bool) :
    decodeNat bits = 1 ↔ bits = [true] := by
  constructor
  · intro h
    have hn := normalizeNat_eq_encode_decode bits
    rw [h] at hn
    change normalizeNat bits = [true] at hn
    unfold normalizeNat at hn
    split_ifs at hn with hl
    · cases bits with
      | nil => simp at hl
      | cons b bs =>
        have hlen := congrArg List.length hn
        simp at hlen
    · exact hn
  · rintro rfl
    rfl

private theorem decodeNat_pos_iff (bits : List Bool) :
    0 < decodeNat bits ↔ bits ≠ [] := by
  constructor
  · intro h he
    subst he
    exact Nat.lt_irrefl 0 h
  · intro hne
    have hn := normalizeNat_eq_encode_decode bits
    have hne' : normalizeNat bits ≠ [] := by
      unfold normalizeNat
      split_ifs
      · simp
      · exact hne
    have hnz : decodeNat bits ≠ 0 := by
      intro hz
      rw [hz] at hn
      exact hne' hn
    omega

private theorem decode_list_eq_nil_iff {α : Type} [BitstringEncoding α] (x : List Bool) :
    bitDecode (α := List α) x = some [] ↔ x = [] := by
  constructor
  · intro hd
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some [] at hd
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hd
    have hr := List.mapM_eq_some_iff_forall₂.mp hm
    cases hr
    exact Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  · rintro rfl
    rfl

private theorem prec_acyclic_of_schedule {m n : ℕ} {A : List (ℕ × ℕ)}
    {σ : Fin m → Fin n → ℕ} (hm : 0 < m) (hσ : IsSchedule m n A σ) :
    ∀ j : Fin n, ¬ Relation.TransGen (Prec A) j j := by
  have hstep : ∀ {x y : Fin n}, Relation.TransGen (Prec A) x y →
      σ ⟨0, hm⟩ x < σ ⟨0, hm⟩ y := by
    intro x y h
    induction h with
    | single hxy =>
      have := hσ.2.2 _ _ hxy ⟨0, hm⟩ ⟨0, hm⟩
      omega
    | tail _ hyz ih =>
      have := hσ.2.2 _ _ hyz ⟨0, hm⟩ ⟨0, hm⟩
      omega
  intro j hj
  exact Nat.lt_irrefl _ (hstep hj)

private theorem getLastD_of_ne_nil {α : Type} {l : List α} (d : α) (h : l ≠ []) :
    l.getLastD d = l.getLast h := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
  rfl

private theorem headD_of_ne_nil {α : Type} {l : List α} (d : α) (h : l ≠ []) :
    l.headD d = l.head h := by
  cases l with
  | nil => exact (h rfl).elim
  | cons a as => rfl

private theorem schedule_mono_machine {m n : ℕ} {σ : Fin m → Fin n → ℕ}
    (hchain : ∀ (k : Fin m) (hk : k.1 + 1 < m) (j : Fin n),
      σ k j + 1 ≤ σ ⟨k.1 + 1, hk⟩ j) (j : Fin n) :
    ∀ (k₁ k₂ : Fin m), k₁.1 ≤ k₂.1 → σ k₁ j ≤ σ k₂ j := by
  intro k₁ ⟨k₂, hk₂⟩ hle
  dsimp only at hle
  induction k₂ with
  | zero =>
    have h1 : k₁ = ⟨0, hk₂⟩ := Fin.ext (Nat.eq_zero_of_le_zero hle)
    subst h1
    exact le_rfl
  | succ r ih =>
    by_cases he : k₁.1 = r + 1
    · have h1 : k₁ = ⟨r + 1, hk₂⟩ := Fin.ext he
      subst h1
      exact le_rfl
    · have hr : r < m := by omega
      have h1 := ih hr (by omega)
      have h2 := hchain ⟨r, hr⟩ hk₂ j
      dsimp only at h2
      omega

private theorem prec_iff_last_lt_first {m n : ℕ} {σ : Fin m → Fin n → ℕ}
    (hm : 0 < m)
    (hchain : ∀ (k : Fin m) (hk : k.1 + 1 < m) (j : Fin n),
      σ k j + 1 ≤ σ ⟨k.1 + 1, hk⟩ j) (i j : Fin n) :
    (∀ k k', σ k i + 1 ≤ σ k' j) ↔ σ ⟨m - 1, by omega⟩ i < σ ⟨0, hm⟩ j := by
  constructor
  · intro h
    have := h ⟨m - 1, by omega⟩ ⟨0, hm⟩
    omega
  · intro hlt k k'
    have h1 := schedule_mono_machine hchain i k ⟨m - 1, by omega⟩ (by dsimp only; omega)
    have h2 := schedule_mono_machine hchain j ⟨0, hm⟩ k' (Nat.zero_le _)
    omega

private theorem block_run_none_frame {K Λ : Type} [DecidableEq K] {Γ : K → Type}
    {M : Λ → Turing.TM2.Stmt Γ Λ Bool} {a b : K} {d : Γ a → Option Bool} {g : Bool → Γ b}
    {self good bad : Λ} (hM : M self = Block.read a b d g self good bad)
    (hab : a ≠ b) (ga : Bool → Γ a) (hga : ∀ c, d (ga c) = some c)
    (input : List Bool) (v : Bool) (S : ∀ k, List (Γ k))
    (hS : S a = input.map ga) (hn : undelimit input = none) :
    ∃ v' S', MetaMathlibExt.TM2Program.RunLe M (input.length + 1) ⟨some self, v, S⟩
      ⟨some bad, v', S'⟩ ∧ ∀ k, k ≠ a → k ≠ b → S' k = S k := by
  open MetaMathlibExt.TM2Program Turing Function in
  cases input with
  | nil =>
    refine ⟨false, S, ⟨1, by simp, Run.single ?_⟩, fun _ _ _ => rfl⟩
    simp [hM, Block.read, TM2.stepAux, isBit, bitOf, hS]
  | cons c input =>
    cases c with
    | false => simp [undelimit] at hn
    | true =>
      cases input with
      | nil =>
        refine ⟨false, update S a [], ⟨1, by simp, Run.single ?_⟩, fun k hka _ => by simp [hka]⟩
        simp [hM, Block.read, TM2.stepAux, isBit, bitOf, hS, hga]
      | cons c input =>
        let S₁ := update (update S a (input.map ga)) b (g c :: S b)
        have r₁ : Run M 1 ⟨some self, v, S⟩ ⟨some self, c, S₁⟩ := by
          apply Run.single
          simp [hM, Block.read, TM2.stepAux, isBit, bitOf, hS, hga, hab.symm, S₁]
        have hn' : undelimit input = none := by
          simpa [undelimit] using hn
        obtain ⟨v', S', hr, hfr⟩ := block_run_none_frame hM hab ga hga input c S₁
          (by simp [S₁, hab]) hn'
        refine ⟨v', S', ((r₁.le le_rfl).trans hr).mono (by simp; omega), fun k hka hkb => ?_⟩
        rw [hfr k hka hkb]
        simp [S₁, hka, hkb]
termination_by input.length

end MathHelpers

section StreamHelpers

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity Cslib.Complexity.FramedCNF
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan

private theorem polyHeadD : IsPolyTime (fun x : List Bool => x.headD false) :=
  isPolyTime_dup.comp (isPolyTime_heads fun b _ => b)

private theorem polyNot : IsPolyTime Bool.not :=
  isPolyTime_singleton.comp (isPolyTime_dup.comp (isPolyTime_heads fun b _ => !b))

private theorem polyIsEmpty : IsPolyTime (List.isEmpty : List Bool → Bool) := by
  let step (_ _ : Bool) : Bool × List Bool := (false, [])
  have he (x : List Bool) (q : Bool) : scan step (fun b => [b]) q x = [q && x.isEmpty] := by
    induction x generalizing q with
    | nil => simp [scan]
    | cons b x ih => simp [scan, step, ih]
  have ht := (polyScan step (fun b => [b]) true).comp polyHeadD
  simpa only [Function.comp_def, he, Bool.true_and, List.headD_cons] using ht

private theorem polyOrPair {f g : List Bool × List Bool → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun q => f q || g q) := by
  have h := (polyCombinePair (hf.comp polyNot) (hg.comp polyNot)).comp polyNot
  simpa only [Function.comp_def, Bool.not_and, Bool.not_not] using h

private def jobsOf (x : List Bool) : List Bool := field true false (field false true x)

private def arcsOf (x : List Bool) : List Bool :=
  field true false (field false true (field false true x))

private def tailK (x : List Bool) : List Bool :=
  field false true (field false true (field false true x))

private def dropArcs (x : List Bool) : List Bool :=
  delimit (field true false x) ++ delimit (jobsOf x) ++ tailK x

private def valid4 (x : List Bool) : Bool :=
  (undelimit x).isSome && (undelimit (field false true x)).isSome &&
    (undelimit (field false true (field false true x))).isSome

private def emptyYes (x : List Bool) : Bool :=
  valid4 x && !(field true false x).isEmpty && (jobsOf x).isEmpty && (arcsOf x).isEmpty

private theorem polyJobsOf : IsPolyTime jobsOf :=
  (polyField false true).comp (polyField true false)

private theorem polyArcsOf : IsPolyTime arcsOf :=
  ((polyField false true).comp (polyField false true)).comp (polyField true false)

private theorem polyTailK : IsPolyTime tailK :=
  ((polyField false true).comp (polyField false true)).comp (polyField false true)

private theorem polyDropArcs : IsPolyTime dropArcs :=
  polyAppend (polyAppend ((polyField true false).comp polyDelimit) (polyJobsOf.comp polyDelimit))
    polyTailK

private theorem polyValid4 : IsPolyTime valid4 :=
  IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and polyUndelimitIsSome
      ((polyField false true).comp polyUndelimitIsSome))
    (((polyField false true).comp (polyField false true)).comp polyUndelimitIsSome)

private theorem polyEmptyYes : IsPolyTime emptyYes :=
  IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and polyValid4
        (((polyField true false).comp polyIsEmpty).comp polyNot))
      (polyJobsOf.comp polyIsEmpty))
    (polyArcsOf.comp polyIsEmpty)

private theorem fields_of_four (M P_raw A_raw K_raw : List Bool) :
    let x := delimit M ++ delimit P_raw ++ delimit A_raw ++ K_raw
    field true false x = M ∧
    jobsOf x = P_raw ∧
    arcsOf x = A_raw ∧
    tailK x = K_raw ∧
    dropArcs x = delimit M ++ delimit P_raw ++ K_raw ∧
    valid4 x = true := by
  have h1 : field true false (delimit M ++ delimit P_raw ++ delimit A_raw ++ K_raw) = M := by
    rw [List.append_assoc, List.append_assoc, field_delimit]
    simp
  have h2 : field false true (delimit M ++ delimit P_raw ++ delimit A_raw ++ K_raw) =
      delimit P_raw ++ delimit A_raw ++ K_raw := by
    rw [List.append_assoc, List.append_assoc, field_delimit]
    simp [List.append_assoc]
  have h3 : field false true (delimit P_raw ++ delimit A_raw ++ K_raw) =
      delimit A_raw ++ K_raw := by
    rw [List.append_assoc, field_delimit]
    simp
  have hP : jobsOf (delimit M ++ delimit P_raw ++ delimit A_raw ++ K_raw) = P_raw := by
    unfold jobsOf
    rw [h2, List.append_assoc, field_delimit]
    simp
  have hA : arcsOf (delimit M ++ delimit P_raw ++ delimit A_raw ++ K_raw) = A_raw := by
    unfold arcsOf
    rw [h2, h3, field_delimit]
    simp
  have hK : tailK (delimit M ++ delimit P_raw ++ delimit A_raw ++ K_raw) = K_raw := by
    unfold tailK
    rw [h2, h3, field_delimit]
    simp
  refine ⟨h1, hP, hA, hK, ?_, ?_⟩
  · unfold dropArcs
    rw [h1, hP, hK]
  · unfold valid4
    rw [h2, h3]
    simp [List.append_assoc]

private theorem valid4_iff (x : List Bool) :
    valid4 x = true ↔ ∃ M P_raw A_raw K_raw,
      x = delimit M ++ delimit P_raw ++ delimit A_raw ++ K_raw := by
  constructor
  · intro hv
    simp only [valid4, Bool.and_eq_true] at hv
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    obtain ⟨⟨M, r1⟩, hu1⟩ := Option.isSome_iff_exists.mp h1
    have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu1
    subst x
    rw [field_delimit] at h2 h3
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at h2 h3
    obtain ⟨⟨P_raw, r2⟩, hu2⟩ := Option.isSome_iff_exists.mp h2
    have hr1 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu2
    subst r1
    rw [field_delimit] at h3
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at h3
    obtain ⟨⟨A_raw, K_raw⟩, hu3⟩ := Option.isSome_iff_exists.mp h3
    have hr2 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu3
    subst r2
    exact ⟨M, P_raw, A_raw, K_raw, by simp [List.append_assoc]⟩
  · rintro ⟨M, P_raw, A_raw, K_raw, rfl⟩
    exact (fields_of_four M P_raw A_raw K_raw).2.2.2.2.2

private theorem emptyYes_iff (x : List Bool) :
    emptyYes x = true ↔ ∃ M K_raw, M ≠ [] ∧
      x = delimit M ++ delimit [] ++ delimit [] ++ K_raw := by
  constructor
  · intro he
    simp only [emptyYes, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.isEmpty_iff] at he
    obtain ⟨⟨⟨hv, hM⟩, hP⟩, hA⟩ := he
    obtain ⟨M, P_raw, A_raw, K_raw, rfl⟩ := (valid4_iff x).mp hv
    obtain ⟨hfM, hfP, hfA, -, -, -⟩ := fields_of_four M P_raw A_raw K_raw
    rw [hfM] at hM
    rw [hfP] at hP
    rw [hfA] at hA
    subst hP hA
    exact ⟨M, K_raw, hM, rfl⟩
  · rintro ⟨M, K_raw, hM, rfl⟩
    obtain ⟨hfM, hfP, hfA, -, -, hvf⟩ := fields_of_four M [] [] K_raw
    rw [emptyYes, hvf, hfM, hfP, hfA]
    simp [hM]

private def unitStep : Fin 7 → Bool → Fin 7 × List Bool
  | 0, false => (0, [])
  | 0, true => (1, [])
  | 1, true => (2, [])
  | 2, true => (3, [])
  | 3, true => (4, [])
  | 4, true => (5, [])
  | 5, false => (0, [])
  | _, _ => (6, [])

private def unitScan (q : Fin 7) : List Bool → List Bool :=
  scan unitStep (fun s => [decide (s = 0)]) q

private def allUnitJobs (x : List Bool) : Bool :=
  (unitScan 0 x).headD false

private theorem polyAllUnitJobs : IsPolyTime allUnitJobs :=
  (polyScan unitStep (fun s => [decide (s = 0)]) (0 : Fin 7)).comp polyHeadD

private theorem unitScan_dead (x : List Bool) : unitScan 6 x = [false] := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b <;> simpa [unitScan, scan, unitStep] using ih

private theorem unitScan_delimit_row (cs : List (List Bool)) (rest : List Bool) :
    unitScan 0 (delimit (cs.map delimit).flatten ++ rest) =
      if ∀ c ∈ cs, c = [true] then unitScan 0 rest else [false] := by
  induction cs with
  | nil =>
    simp [delimit, unitScan, scan, unitStep]
  | cons c cs ih =>
    by_cases hc : c = [true]
    · subst hc
      have hstep : unitScan 0 (delimit (([true] :: cs).map delimit).flatten ++ rest) =
          unitScan 0 (delimit (cs.map delimit).flatten ++ rest) := by
        simp [delimit, unitScan, scan, unitStep]
      rw [hstep, ih]
      simp
    · have hfalse : ¬ (∀ x ∈ c :: cs, x = [true]) := fun h => hc (h c (by simp))
      simp only [hfalse, ↓reduceIte]
      cases c with
      | nil =>
        have h : unitScan 0 (delimit (([] :: cs).map delimit).flatten ++ rest) =
            unitScan 6 (delimit (cs.map delimit).flatten ++ rest) := by
          simp [delimit, unitScan, scan, unitStep]
        rw [h, unitScan_dead]
      | cons b bs =>
        cases b with
        | false =>
          have h : unitScan 0 (delimit (((false :: bs) :: cs).map delimit).flatten ++ rest) =
              unitScan 6 (delimit (delimit bs ++ (cs.map delimit).flatten) ++ rest) := by
            simp [delimit, unitScan, scan, unitStep]
          rw [h, unitScan_dead]
        | true =>
          cases bs with
          | nil => exact (hc rfl).elim
          | cons d ds =>
            have h : unitScan 0
                (delimit (((true :: d :: ds) :: cs).map delimit).flatten ++ rest) =
                unitScan 6 (delimit (delimit ds ++ (cs.map delimit).flatten) ++ rest) := by
              simp [delimit, unitScan, scan, unitStep]
            rw [h, unitScan_dead]

private theorem allUnitJobs_iff_of_decode {P_raw : List Bool} {P : List (List ℕ)}
    (hP : bitDecode (α := List (List ℕ)) P_raw = some P) :
    allUnitJobs P_raw = true ↔ ∀ job ∈ P, ∀ p ∈ job, p = 1 := by
  change (undelimitBlocks P_raw).bind (List.mapM bitDecode) = some P at hP
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hP
  rw [blocks_decode_sound hb]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hP hb hm
  suffices h : unitScan 0 (bs.map delimit).flatten = [decide (∀ job ∈ P, ∀ p ∈ job, p = 1)] by
    unfold allUnitJobs
    rw [h]
    simp
  induction hf with
  | nil => rfl
  | @cons b job bs jobs hjob hrest ih =>
    rw [decode_list_nat] at hjob
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hjob
    rw [blocks_decode_sound hcs]
    simp only [List.map_cons, List.flatten_cons]
    rw [unitScan_delimit_row cs (bs.map delimit).flatten]
    have hall : (∀ c ∈ cs, c = [true]) ↔ (∀ p ∈ cs.map decodeNat, p = 1) := by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact ⟨fun h c hc => (decodeNat_eq_one_iff c).mpr (h c hc),
        fun h c hc => (decodeNat_eq_one_iff c).mp (h c hc)⟩
    split_ifs with h1
    · rw [ih]
      have h1' : ∀ p ∈ cs.map decodeNat, p = 1 := hall.mp h1
      have hiff : (∀ job ∈ cs.map decodeNat :: jobs, ∀ p ∈ job, p = 1) ↔
          (∀ job ∈ jobs, ∀ p ∈ job, p = 1) := by
        constructor
        · intro h j hj
          exact h j (List.mem_cons_of_mem _ hj)
        · intro h j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact h1'
          · exact h j hj
      simp only [hiff]
    · have h1' : ¬ (∀ p ∈ cs.map decodeNat, p = 1) := fun h => h1 (hall.mpr h)
      have hnot : ¬ (∀ j ∈ cs.map decodeNat :: jobs, ∀ p ∈ j, p = 1) :=
        fun h => h1' (h _ (by simp))
      simp only [hnot, decide_false]

private def normList : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun o => if o = some false then [true, true, false] else [false])

private theorem polyNormList : IsPolyTime normList := polyBlocks _ _ _

private theorem delimit_eq_flatMap (p : List Bool) :
    delimit p = p.flatMap (fun b => [true, b]) ++ [false] := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, ih]

private theorem normList_delimit (p r : List Bool) :
    normList (delimit p ++ r) = delimit (normalizeNat p) ++ normList r := by
  unfold normList
  rw [blocks_frame, List.nil_append, delimit_eq_flatMap]
  unfold normalizeNat
  split_ifs with h <;> simp

private theorem normList_frames (ps : List (List Bool)) :
    normList (ps.map delimit).flatten = bitEncode (ps.map decodeNat) := by
  induction ps with
  | nil =>
    change normList [] = []
    exact blocks_nil _ _ _
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [normList_delimit, ih, normalizeNat_eq_encode_decode]
    rfl

end StreamHelpers

/-! ### Machine 1: extracting first and last raw entries from each schedule row -/

namespace ExtractEnds

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open Cslib.Complexity Cslib.Complexity.FramedCNF Cslib.Complexity.PolynomialEncoding

private def rowEndsAux (first last row : List Bool) : Option (List Bool × List Bool) :=
  if row = [] then some (last, first)
  else match _h : undelimit row with
    | none => none
    | some (p, rest) => rowEndsAux first p rest
termination_by row.length
decreasing_by exact undelimit_lt _h

private def rowEnds (row : List Bool) : Option (List Bool × List Bool) :=
  match undelimit row with
  | none => none
  | some (p, rest) => rowEndsAux p p rest

private def extractEndsAux (w : List Bool) : Option (List Bool × List Bool) :=
  if w = [] then some ([], [])
  else match _h : undelimit w with
    | none => none
    | some (row, rest) =>
      match rowEnds row, extractEndsAux rest with
      | some (l, f), some (ls, fs) => some (delimit l ++ ls, delimit f ++ fs)
      | _, _ => none
termination_by w.length
decreasing_by exact undelimit_lt _h

private def extractEnds (w : List Bool) : List Bool :=
  match extractEndsAux w with
  | some (ls, fs) => delimit ls ++ fs
  | none => [true]

private theorem rowEndsAux_length {first last row l f : List Bool}
    (h : rowEndsAux first last row = some (l, f)) :
    l.length ≤ max last.length row.length ∧ f = first := by
  induction hr : row.length using Nat.strong_induction_on generalizing last row with
  | _ n ih =>
    subst hr
    rw [rowEndsAux] at h
    split_ifs at h with hnil
    · subst hnil
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨le_max_left _ _, rfl⟩
    · split at h
      · cases h
      · rename_i p rest hu
        have hlt := undelimit_lt hu
        obtain ⟨hl, hf⟩ := ih rest.length hlt h rfl
        have hlen := congrArg List.length ((Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu)
        simp only [List.length_append, length_delimit] at hlen
        exact ⟨by omega, hf⟩

private theorem rowEnds_length {row l f : List Bool} (h : rowEnds row = some (l, f)) :
    (delimit l).length ≤ row.length ∧ (delimit f).length ≤ row.length := by
  unfold rowEnds at h
  cases hu : undelimit row with
  | none => simp [hu] at h
  | some pr =>
    obtain ⟨p, rest⟩ := pr
    simp only [hu] at h
    obtain ⟨hl, hf⟩ := rowEndsAux_length h
    subst hf
    have hlen := congrArg List.length ((Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu)
    simp only [List.length_append, length_delimit] at hlen ⊢
    have hsharp : ∀ (a r : List Bool), rowEndsAux f a r = some (l, f) →
        (delimit l).length ≤ max (delimit a).length r.length := by
      intro a r hr
      induction hrl : r.length using Nat.strong_induction_on generalizing a r with
      | _ m ih =>
        subst hrl
        rw [rowEndsAux] at hr
        split_ifs at hr with hnil
        · subst hnil
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, -⟩ := hr
          exact le_max_left _ _
        · split at hr
          · cases hr
          · rename_i q r' hq
            have hlt := undelimit_lt hq
            have h1 := ih r'.length hlt q r' hr rfl
            have h2 := congrArg List.length ((Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hq)
            simp only [List.length_append, length_delimit] at h1 h2 ⊢
            omega
    have hs := hsharp f rest h
    simp only [length_delimit] at hs
    omega

private theorem extractEndsAux_length {w ls fs : List Bool}
    (h : extractEndsAux w = some (ls, fs)) :
    ls.length ≤ w.length ∧ fs.length ≤ w.length := by
  induction hw : w.length using Nat.strong_induction_on generalizing w ls fs with
  | _ n ih =>
    subst hw
    rw [extractEndsAux] at h
    split_ifs at h with hnil
    · subst hnil
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨le_rfl, le_rfl⟩
    · split at h
      · cases h
      · rename_i row rest hu
        cases hr : rowEnds row with
        | none => simp [hr] at h
        | some lf =>
          obtain ⟨l, f⟩ := lf
          cases ht : extractEndsAux rest with
          | none => simp [hr, ht] at h
          | some lfs =>
            obtain ⟨ls', fs'⟩ := lfs
            simp only [hr, ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hl1, hf1⟩ := rowEnds_length hr
            obtain ⟨hl2, hf2⟩ := ih rest.length (undelimit_lt hu) ht rfl
            have hlen := congrArg List.length
              ((Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu)
            simp only [List.length_append, length_delimit] at hlen
            simp only [List.length_append]
            omega

private theorem rowEndsAux_frames (first last : List Bool) (bs : List (List Bool)) :
    rowEndsAux first last (bs.map delimit).flatten =
      some ((last :: bs).getLast (List.cons_ne_nil _ _), first) := by
  induction bs generalizing last with
  | nil =>
    rw [rowEndsAux]
    simp
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons]
    have hne : delimit b ++ (bs.map delimit).flatten ≠ [] := by
      cases b <;> simp [delimit]
    rw [rowEndsAux]
    simp only [hne, ↓reduceIte]
    split
    · rename_i heq
      rw [undelimit_delimit] at heq
      cases heq
    · rename_i p rest heq
      rw [undelimit_delimit] at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
      simpa [List.getLast_cons (List.cons_ne_nil _ _)] using ih b

private theorem extractEndsAux_of_decode {w : List Bool} {sched : List (List ℕ)}
    (hw : bitDecode (α := List (List ℕ)) w = some sched)
    (hne : ∀ row ∈ sched, row ≠ []) :
    ∃ (ls : List Bool) (bsL : List (List Bool)) (fs : List Bool) (bsF : List (List Bool)),
      extractEndsAux w = some (ls, fs) ∧
      ls = (bsL.map delimit).flatten ∧ bsL.map Computability.decodeNat = sched.map (·.getLastD 0) ∧
      fs = (bsF.map delimit).flatten ∧ bsF.map Computability.decodeNat = sched.map (·.headD 0) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some sched at hw
  obtain ⟨rows, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hb]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hw hb hm
  induction hf with
  | nil =>
    refine ⟨[], [], [], [], ?_, rfl, rfl, rfl, rfl⟩
    rw [extractEndsAux]
    simp
  | @cons r row rows sched hr hrest ih =>
    rw [decode_list_nat] at hr
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hr
    have hcs_ne : cs ≠ [] := by
      intro hc
      subst hc
      exact hne [] (by simp) rfl
    cases cs with
    | nil => exact (hcs_ne rfl).elim
    | cons c cs =>
      obtain ⟨ls', bsL', fs', bsF', hex, hls', hmL', hfs', hmF'⟩ :=
        ih (fun x hx => hne x (by simp [hx]))
      rw [blocks_decode_sound hcs]
      have hre : rowEnds ((c :: cs).map delimit).flatten =
          some ((c :: cs).getLast (List.cons_ne_nil _ _), c) := by
        simp only [List.map_cons, List.flatten_cons, rowEnds, undelimit_delimit]
        exact rowEndsAux_frames c c cs
      have hne_w : delimit ((c :: cs).map delimit).flatten ++ (rows.map delimit).flatten ≠ [] := by
        cases ((c :: cs).map delimit).flatten <;> simp [delimit]
      have hex' : extractEndsAux
          (delimit ((c :: cs).map delimit).flatten ++ (rows.map delimit).flatten) =
          some (delimit ((c :: cs).getLast (List.cons_ne_nil _ _)) ++ ls', delimit c ++ fs') := by
        rw [extractEndsAux]
        simp only [hne_w, ↓reduceIte]
        split
        · rename_i heq
          rw [undelimit_delimit] at heq
          cases heq
        · rename_i row' rest' heq
          rw [undelimit_delimit] at heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
          simp only [hre, hex]
      refine ⟨delimit ((c :: cs).getLast (List.cons_ne_nil _ _)) ++ ls',
        (c :: cs).getLast (List.cons_ne_nil _ _) :: bsL',
        delimit c ++ fs', c :: bsF', hex', ?_, ?_, ?_, ?_⟩
      · simp [hls']
      · simp only [List.map_cons, List.cons.injEq]
        refine ⟨?_, hmL'⟩
        rw [getLastD_of_ne_nil _ (by simp)]
        exact (List.getLast_map (f := Computability.decodeNat) (l := c :: cs) (by simp)).symm
      · simp [hfs']
      · simp [hmF']

private inductive K | inp | row | tmp | last | accL | accF | out
  deriving DecidableEq

private instance instFintypeK : Fintype K where
  elems := ⟨↑[K.inp, .row, .tmp, .last, .accL, .accF, .out], by decide⟩
  complete k := by cases k <;> decide

private inductive Lab
  | outer | readRow | revRow | checkNonempty
  | readFirst | copyFirst | emitFirst
  | innerLoop | clearLast | readNext | revNext | emitLast
  | fin1 | fin2 | fin3 | fin4 | bad | done
  deriving DecidableEq

private instance instFintypeLab : Fintype Lab where
  elems := ⟨↑[Lab.outer, .readRow, .revRow, .checkNonempty, .readFirst, .copyFirst, .emitFirst,
    .innerLoop, .clearLast, .readNext, .revNext, .emitLast, .fin1, .fin2, .fin3, .fin4,
    .bad, .done], by decide⟩
  complete l := by cases l <;> decide

private def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .outer => .peek .inp (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .readRow) (.goto fun _ => .fin1)
  | .readRow => Block.read .inp .tmp some id .readRow .revRow .bad
  | .revRow => moveB .tmp .row some id .revRow .checkNonempty
  | .checkNonempty => .peek .row (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .readFirst) (.goto fun _ => .bad)
  | .readFirst => Block.read .row .tmp some id .readFirst .copyFirst .bad
  | .copyFirst => splitB .tmp .last .out some id id .copyFirst .emitFirst
  | .emitFirst => emitFrame .out .accF some id .emitFirst .innerLoop
  | .innerLoop => .peek .row (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .clearLast) (.goto fun _ => .emitLast)
  | .clearLast => cleanS [.last] .clearLast .readNext
  | .readNext => Block.read .row .tmp some id .readNext .revNext .bad
  | .revNext => moveB .tmp .last some id .revNext .innerLoop
  | .emitLast => emitFrame .last .accL some id .emitLast .outer
  | .fin1 => moveB .accF .out some id .fin1 .fin2
  | .fin2 => moveB .accL .tmp some id .fin2 .fin3
  | .fin3 => emitFrame .tmp .accL some id .fin3 .fin4
  | .fin4 => moveB .accL .out some id .fin4 .done
  | .bad => .push .out (fun _ => true) (.goto fun _ => .done)
  | .done => .halt

private def st (inp row tmp last accL accF out : List Bool) : K → List Bool
  | .inp => inp | .row => row | .tmp => tmp | .last => last
  | .accL => accL | .accF => accF | .out => out

private theorem bad_step (S : K → List Bool) (v : Bool) (ho : S .out = []) :
    ∃ v' S', Run prog 1 ⟨some .bad, v, S⟩ ⟨some .done, v', S'⟩ ∧ S' .out = [true] := by
  refine ⟨v, update S .out [true], Run.single ?_, by simp⟩
  simp [prog, TM2.stepAux, ho]

private theorem inner_run (inp first accL accF : List Bool) :
    ∀ (row cur : List Bool) (v : Bool),
      match rowEndsAux first cur row with
      | some (l, _) =>
        ∃ v', RunLe prog (cur.length + 4 * row.length + 1)
          ⟨some .innerLoop, v, st inp row [] cur accL accF []⟩
          ⟨some .emitLast, v', st inp [] [] l accL accF []⟩
      | none =>
        ∃ v' S, RunLe prog (cur.length + 4 * row.length + 1)
          ⟨some .innerLoop, v, st inp row [] cur accL accF []⟩
          ⟨some .bad, v', S⟩ ∧ S .out = [] := by
  intro row
  induction hlen : row.length using Nat.strong_induction_on generalizing row with
  | _ n ih =>
    subst hlen
    intro cur v
    rw [rowEndsAux]
    by_cases hnil : row = []
    · subst hnil
      simp only [↓reduceIte]
      refine ⟨false, (Run.single ?_).le (by simp)⟩
      simp [prog, TM2.stepAux, st]
    · simp only [hnil, ↓reduceIte]
      have h1 : Run prog 1 ⟨some .innerLoop, v, st inp row [] cur accL accF []⟩
          ⟨some .clearLast, true, st inp row [] cur accL accF []⟩ := by
        apply Run.single
        cases row with
        | nil => exact (hnil rfl).elim
        | cons _ _ => simp [prog, TM2.stepAux, st]
      have h2 := clean_run (M := prog) (ks := [K.last]) (self := .clearLast) (next := .readNext)
        rfl (by simp) cur.length true (st inp row [] cur accL accF [])
        (by intro k hk; simp only [List.mem_singleton] at hk; subst hk; simp [st])
      have h2e : (fun k => if k ∈ [K.last] then [] else st inp row [] cur accL accF [] k) =
          st inp row [] [] accL accF [] := by
        funext k; cases k <;> simp [st]
      rw [h2e] at h2
      have h12 : RunLe prog (cur.length + 2)
          ⟨some .innerLoop, v, st inp row [] cur accL accF []⟩
          ⟨some .readNext, false, st inp row [] [] accL accF []⟩ :=
        ((h1.le le_rfl).trans h2).mono (by omega)
      cases hu : undelimit row with
      | none =>
        obtain ⟨v', S, h3, hfr⟩ := block_run_none_frame (M := prog) (a := K.row) (b := K.tmp)
          (d := some) (g := id) (self := .readNext) (good := .revNext) (bad := .bad)
          rfl (by decide) id (fun _ => rfl) row false (st inp row [] [] accL accF [])
          (by simp [st]) hu
        have hrpos : 1 ≤ row.length := by
          cases row with
          | nil => exact (hnil rfl).elim
          | cons _ _ => simp
        refine ⟨v', S, (h12.trans h3).mono (by omega), ?_⟩
        rw [hfr .out (by decide) (by decide)]
        rfl
      | some pr =>
        obtain ⟨p, rest⟩ := pr
        dsimp only
        have hrow := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        obtain ⟨S₃, h3, hr₃, ht₃, hk₃⟩ := Block.run_delimit (M := prog) (a := K.row) (b := K.tmp)
          (d := some) (g := id) (self := .readNext) (good := .revNext) (bad := .bad)
          rfl (by decide) id (fun _ => rfl) p rest false (st inp row [] [] accL accF [])
          (by simp [st, hrow])
        have hS₃ : S₃ = st inp rest p.reverse [] accL accF [] := by
          funext k
          cases k with
          | row => exact hr₃
          | tmp => simpa [st] using ht₃
          | inp | last | accL | accF | out => exact hk₃ _ (by decide) (by decide)
        rw [hS₃] at h3
        obtain ⟨v₄, S₄, h4, ht₄, hl₄, hk₄⟩ := moveB_run (M := prog) (a := K.tmp) (b := K.last)
          (d := some) (g := id) (self := .revNext) (next := .innerLoop)
          rfl (by decide) p.reverse p.reverse [] false (st inp rest p.reverse [] accL accF [])
          (by simp [st]) rfl rfl
        have hS₄ : S₄ = st inp rest [] p accL accF [] := by
          funext k
          cases k with
          | tmp => exact ht₄
          | last => simpa [st] using hl₄
          | inp | row | accL | accF | out => exact hk₄ _ (by decide) (by decide)
        rw [hS₄] at h4
        have h34 : RunLe prog (2 * p.length + 2)
            ⟨some .readNext, false, st inp row [] [] accL accF []⟩
            ⟨some .innerLoop, v₄, st inp rest [] p accL accF []⟩ :=
          (h3.trans h4).le (by simp; omega)
        have hstep : RunLe prog (cur.length + 2 * p.length + 4)
            ⟨some .innerLoop, v, st inp row [] cur accL accF []⟩
            ⟨some .innerLoop, v₄, st inp rest [] p accL accF []⟩ :=
          (h12.trans h34).mono (by omega)
        have hlt := undelimit_lt hu
        have hrl : row.length = 2 * p.length + 1 + rest.length := by
          rw [hrow, List.length_append, length_delimit]
        have hrec := ih rest.length hlt rest rfl p v₄
        cases he : rowEndsAux first p rest with
        | none =>
          rw [he] at hrec
          obtain ⟨v', S, h5, ho⟩ := hrec
          exact ⟨v', S, (hstep.trans h5).mono (by omega), ho⟩
        | some lf =>
          obtain ⟨l, f⟩ := lf
          rw [he] at hrec
          obtain ⟨v', h5⟩ := hrec
          exact ⟨v', (hstep.trans h5).mono (by omega)⟩

private theorem one_row_run (row rest accL accF : List Bool) (v : Bool) :
    match rowEnds row with
    | some (l, f) =>
      ∃ v', RunLe prog (9 * (delimit row).length)
        ⟨some .outer, v, st (delimit row ++ rest) [] [] [] accL accF []⟩
        ⟨some .outer, v', st rest [] [] [] ((delimit l).reverse ++ accL)
          ((delimit f).reverse ++ accF) []⟩
    | none =>
      ∃ v' S, RunLe prog (9 * (delimit row).length)
        ⟨some .outer, v, st (delimit row ++ rest) [] [] [] accL accF []⟩
        ⟨some .bad, v', S⟩ ∧ S .out = [] := by
  have h1 : Run prog 1 ⟨some .outer, v, st (delimit row ++ rest) [] [] [] accL accF []⟩
      ⟨some .readRow, true, st (delimit row ++ rest) [] [] [] accL accF []⟩ := by
    apply Run.single
    cases row <;> simp [prog, TM2.stepAux, st, delimit]
  obtain ⟨S₂, h2, hi₂, ht₂, hk₂⟩ := Block.run_delimit (M := prog) (a := K.inp) (b := K.tmp)
    (d := some) (g := id) (self := .readRow) (good := .revRow) (bad := .bad)
    rfl (by decide) id (fun _ => rfl) row rest true
    (st (delimit row ++ rest) [] [] [] accL accF []) (by simp [st])
  have hS₂ : S₂ = st rest [] row.reverse [] accL accF [] := by
    funext k
    cases k with
    | inp => exact hi₂
    | tmp => simpa [st] using ht₂
    | row | last | accL | accF | out => exact hk₂ _ (by decide) (by decide)
  rw [hS₂] at h2
  obtain ⟨v₃, S₃, h3, ht₃, hr₃, hk₃⟩ := moveB_run (M := prog) (a := K.tmp) (b := K.row)
    (d := some) (g := id) (self := .revRow) (next := .checkNonempty)
    rfl (by decide) row.reverse row.reverse [] false (st rest [] row.reverse [] accL accF [])
    (by simp [st]) rfl rfl
  have hS₃ : S₃ = st rest row [] [] accL accF [] := by
    funext k
    cases k with
    | tmp => exact ht₃
    | row => simpa [st] using hr₃
    | inp | last | accL | accF | out => exact hk₃ _ (by decide) (by decide)
  rw [hS₃] at h3
  have h123 : RunLe prog (2 * row.length + 3)
      ⟨some .outer, v, st (delimit row ++ rest) [] [] [] accL accF []⟩
      ⟨some .checkNonempty, v₃, st rest row [] [] accL accF []⟩ :=
    ((h1.trans h2).trans h3).le (by simp; omega)
  cases row with
  | nil =>
    have h4 : Run prog 1 ⟨some .checkNonempty, v₃, st rest [] [] [] accL accF []⟩
        ⟨some .bad, false, st rest [] [] [] accL accF []⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st])
    simp only [rowEnds, undelimit]
    exact ⟨false, st rest [] [] [] accL accF [],
      (h123.trans (h4.le le_rfl)).mono (by simp [length_delimit]), rfl⟩
  | cons b row' =>
    have h4 : Run prog 1 ⟨some .checkNonempty, v₃, st rest (b :: row') [] [] accL accF []⟩
        ⟨some .readFirst, true, st rest (b :: row') [] [] accL accF []⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st])
    have h1234 : RunLe prog (2 * (b :: row').length + 4)
        ⟨some .outer, v, st (delimit (b :: row') ++ rest) [] [] [] accL accF []⟩
        ⟨some .readFirst, true, st rest (b :: row') [] [] accL accF []⟩ :=
      (h123.trans (h4.le le_rfl)).mono (by omega)
    unfold rowEnds
    cases hu : undelimit (b :: row') with
    | none =>
      obtain ⟨v', S, h5, hfr⟩ := block_run_none_frame (M := prog) (a := K.row) (b := K.tmp)
        (d := some) (g := id) (self := .readFirst) (good := .copyFirst) (bad := .bad)
        rfl (by decide) id (fun _ => rfl) (b :: row') true
        (st rest (b :: row') [] [] accL accF []) (by simp [st]) hu
      refine ⟨v', S, (h1234.trans h5).mono (by simp [length_delimit]; omega), ?_⟩
      rw [hfr .out (by decide) (by decide)]
      rfl
    | some pr =>
      obtain ⟨p₀, rem⟩ := pr
      dsimp only
      have hrow := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      have hrl : (b :: row').length = 2 * p₀.length + 1 + rem.length := by
        rw [hrow, List.length_append, length_delimit]
      obtain ⟨S₅, h5, hr₅, ht₅, hk₅⟩ := Block.run_delimit (M := prog) (a := K.row) (b := K.tmp)
        (d := some) (g := id) (self := .readFirst) (good := .copyFirst) (bad := .bad)
        rfl (by decide) id (fun _ => rfl) p₀ rem true (st rest (b :: row') [] [] accL accF [])
        (by simp [st, hrow])
      have hS₅ : S₅ = st rest rem p₀.reverse [] accL accF [] := by
        funext k
        cases k with
        | row => exact hr₅
        | tmp => simpa [st] using ht₅
        | inp | last | accL | accF | out => exact hk₅ _ (by decide) (by decide)
      rw [hS₅] at h5
      obtain ⟨S₆, h6, ht₆, hl₆, ho₆, hk₆⟩ := splitB_run (M := prog) (a := K.tmp) (b := K.last)
        (c := K.out) (d := some) (gb := id) (gc := id) (self := .copyFirst) (next := .emitFirst)
        rfl (by decide) (by decide) (by decide) id (fun _ => rfl) p₀.reverse [] false
        (st rest rem p₀.reverse [] accL accF []) rfl (by simp [st])
      have hS₆ : S₆ = st rest rem [] p₀ accL accF p₀ := by
        funext k
        cases k with
        | tmp => exact ht₆
        | last => simpa [st] using hl₆
        | out => simpa [st] using ho₆
        | inp | row | accL | accF => exact hk₆ _ (by decide) (by decide) (by decide)
      rw [hS₆] at h6
      obtain ⟨S₇, h7, ho₇, hf₇, hk₇⟩ := emitFrame_run (M := prog) (a := K.out) (b := K.accF)
        (d := some) (g := id) (self := .emitFirst) (next := .innerLoop)
        rfl (by decide) id (fun _ => rfl) p₀ [] false (st rest rem [] p₀ accL accF p₀)
        rfl (by simp [st])
      have hS₇ : S₇ = st rest rem [] p₀ accL ((delimit p₀).reverse ++ accF) [] := by
        funext k
        cases k with
        | out => exact ho₇
        | accF => simpa [st] using hf₇
        | inp | row | tmp | last | accL => exact hk₇ _ (by decide) (by decide)
      rw [hS₇] at h7
      have h567 : RunLe prog (3 * p₀.length + 3)
          ⟨some .readFirst, true, st rest (b :: row') [] [] accL accF []⟩
          ⟨some .innerLoop, false, st rest rem [] p₀ accL ((delimit p₀).reverse ++ accF) []⟩ :=
        ((h5.trans h6).trans h7).le (by simp; omega)
      have hpre : RunLe prog (2 * (b :: row').length + 3 * p₀.length + 7)
          ⟨some .outer, v, st (delimit (b :: row') ++ rest) [] [] [] accL accF []⟩
          ⟨some .innerLoop, false, st rest rem [] p₀ accL ((delimit p₀).reverse ++ accF) []⟩ :=
        (h1234.trans h567).mono (by omega)
      have hin := inner_run rest p₀ accL ((delimit p₀).reverse ++ accF) rem p₀ false
      cases he : rowEndsAux p₀ p₀ rem with
      | none =>
        rw [he] at hin
        obtain ⟨v', S, h8, ho⟩ := hin
        refine ⟨v', S, (hpre.trans h8).mono ?_, ho⟩
        simp only [length_delimit, List.length_cons] at hrl ⊢
        omega
      | some lf =>
        obtain ⟨l, f⟩ := lf
        rw [he] at hin
        obtain ⟨hl, hf⟩ := rowEndsAux_length he
        subst hf
        obtain ⟨v₈, h8⟩ := hin
        obtain ⟨S₉, h9, hl₉, ha₉, hk₉⟩ := emitFrame_run (M := prog) (a := K.last) (b := K.accL)
          (d := some) (g := id) (self := .emitLast) (next := .outer)
          rfl (by decide) id (fun _ => rfl) l [] v₈
          (st rest [] [] l accL ((delimit f).reverse ++ accF) []) rfl (by simp [st])
        have hS₉ : S₉ = st rest [] [] [] ((delimit l).reverse ++ accL)
            ((delimit f).reverse ++ accF) [] := by
          funext k
          cases k with
          | last => exact hl₉
          | accL => simpa [st] using ha₉
          | inp | row | tmp | accF | out => exact hk₉ _ (by decide) (by decide)
        rw [hS₉] at h9
        refine ⟨false, ((hpre.trans h8).trans (h9.le le_rfl)).mono ?_⟩
        simp only [length_delimit, List.length_cons] at hrl ⊢
        omega

private theorem finish_run (ls fs : List Bool) (v : Bool) :
    ∃ v', RunLe prog (fs.length + 4 * ls.length + 6)
      ⟨some .outer, v, st [] [] [] [] ls.reverse fs.reverse []⟩
      ⟨some .done, v', st [] [] [] [] [] [] (delimit ls ++ fs)⟩ := by
  have h1 : Run prog 1 ⟨some .outer, v, st [] [] [] [] ls.reverse fs.reverse []⟩
      ⟨some .fin1, false, st [] [] [] [] ls.reverse fs.reverse []⟩ :=
    Run.single (by simp [prog, TM2.stepAux, st])
  obtain ⟨v₂, S₂, h2, hf₂, ho₂, hk₂⟩ := moveB_run (M := prog) (a := K.accF) (b := K.out)
    (d := some) (g := id) (self := .fin1) (next := .fin2)
    rfl (by decide) fs.reverse fs.reverse [] false (st [] [] [] [] ls.reverse fs.reverse [])
    (by simp [st]) rfl rfl
  have hS₂ : S₂ = st [] [] [] [] ls.reverse [] fs := by
    funext k
    cases k with
    | accF => exact hf₂
    | out => simpa [st] using ho₂
    | inp | row | tmp | last | accL => exact hk₂ _ (by decide) (by decide)
  rw [hS₂] at h2
  obtain ⟨v₃, S₃, h3, hl₃, ht₃, hk₃⟩ := moveB_run (M := prog) (a := K.accL) (b := K.tmp)
    (d := some) (g := id) (self := .fin2) (next := .fin3)
    rfl (by decide) ls.reverse ls.reverse [] v₂ (st [] [] [] [] ls.reverse [] fs)
    (by simp [st]) rfl rfl
  have hS₃ : S₃ = st [] [] ls [] [] [] fs := by
    funext k
    cases k with
    | accL => exact hl₃
    | tmp => simpa [st] using ht₃
    | inp | row | last | accF | out => exact hk₃ _ (by decide) (by decide)
  rw [hS₃] at h3
  obtain ⟨S₄, h4, ht₄, hl₄, hk₄⟩ := emitFrame_run (M := prog) (a := K.tmp) (b := K.accL)
    (d := some) (g := id) (self := .fin3) (next := .fin4)
    rfl (by decide) id (fun _ => rfl) ls [] v₃ (st [] [] ls [] [] [] fs) rfl (by simp [st])
  have hS₄ : S₄ = st [] [] [] [] (delimit ls).reverse [] fs := by
    funext k
    cases k with
    | tmp => exact ht₄
    | accL => simpa [st] using hl₄
    | inp | row | last | accF | out => exact hk₄ _ (by decide) (by decide)
  rw [hS₄] at h4
  obtain ⟨v₅, S₅, h5, hl₅, ho₅, hk₅⟩ := moveB_run (M := prog) (a := K.accL) (b := K.out)
    (d := some) (g := id) (self := .fin4) (next := .done)
    rfl (by decide) (delimit ls).reverse (delimit ls).reverse [] false
    (st [] [] [] [] (delimit ls).reverse [] fs) (by simp [st]) rfl rfl
  have hS₅ : S₅ = st [] [] [] [] [] [] (delimit ls ++ fs) := by
    funext k
    cases k with
    | accL => exact hl₅
    | out => simpa [st] using ho₅
    | inp | row | tmp | last | accF => exact hk₅ _ (by decide) (by decide)
  rw [hS₅] at h5
  refine ⟨v₅, ((((h1.trans h2).trans h3).trans h4).trans h5).le ?_⟩
  simp only [List.length_reverse, length_delimit]
  omega

private theorem outer_run :
    ∀ (w accL accF : List Bool) (v : Bool),
      match extractEndsAux w with
      | some (ls, fs) =>
        ∃ v', RunLe prog (9 * w.length)
          ⟨some .outer, v, st w [] [] [] accL accF []⟩
          ⟨some .outer, v', st [] [] [] [] (ls.reverse ++ accL) (fs.reverse ++ accF) []⟩
      | none =>
        ∃ v' S, RunLe prog (9 * w.length + 2)
          ⟨some .outer, v, st w [] [] [] accL accF []⟩
          ⟨some .bad, v', S⟩ ∧ S .out = [] := by
  intro w
  induction hw : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hw
    intro accL accF v
    rw [extractEndsAux]
    by_cases hnil : w = []
    · subst hnil
      simp only [↓reduceIte, List.reverse_nil, List.nil_append]
      exact ⟨v, (Run.zero _).le (by simp)⟩
    · simp only [hnil, ↓reduceIte]
      cases hu : undelimit w with
      | none =>
        have h1 : Run prog 1 ⟨some .outer, v, st w [] [] [] accL accF []⟩
            ⟨some .readRow, true, st w [] [] [] accL accF []⟩ := by
          apply Run.single
          cases w with
          | nil => exact (hnil rfl).elim
          | cons _ _ => simp [prog, TM2.stepAux, st]
        obtain ⟨v', S, h2, hfr⟩ := block_run_none_frame (M := prog) (a := K.inp) (b := K.tmp)
          (d := some) (g := id) (self := .readRow) (good := .revRow) (bad := .bad)
          rfl (by decide) id (fun _ => rfl) w true (st w [] [] [] accL accF [])
          (by simp [st]) hu
        refine ⟨v', S, ((h1.le le_rfl).trans h2).mono (by omega), ?_⟩
        rw [hfr .out (by decide) (by decide)]
        rfl
      | some pr =>
        obtain ⟨row, rest⟩ := pr
        dsimp only
        have hweq := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        have hwl : w.length = (delimit row).length + rest.length := by
          rw [hweq, List.length_append]
        have hor := one_row_run row rest accL accF v
        cases hr : rowEnds row with
        | none =>
          rw [hr] at hor
          obtain ⟨v', S, h1, ho⟩ := hor
          rw [hweq]
          exact ⟨v', S, h1.mono (by rw [← hweq]; omega), ho⟩
        | some lf =>
          obtain ⟨l, f⟩ := lf
          rw [hr] at hor
          obtain ⟨v₁, h1⟩ := hor
          have hrec := ih rest.length (undelimit_lt hu) rest rfl
            ((delimit l).reverse ++ accL) ((delimit f).reverse ++ accF) v₁
          cases ht : extractEndsAux rest with
          | none =>
            rw [ht] at hrec
            obtain ⟨v', S, h2, ho⟩ := hrec
            rw [hweq]
            exact ⟨v', S, (h1.trans h2).mono (by rw [← hweq]; omega), ho⟩
          | some lfs =>
            obtain ⟨ls, fs⟩ := lfs
            rw [ht] at hrec
            obtain ⟨v', h2⟩ := hrec
            rw [hweq]
            refine ⟨v', ?_⟩
            simpa only [List.reverse_append, List.append_assoc] using
              (h1.trans h2).mono (by rw [← hweq]; omega)

private abbrev comp : Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := [.inp, .row, .tmp, .last, .accL, .accF, .out]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

private theorem polyExtractEnds : ComplexityTheory.IsPolyTime extractEnds := by
  apply Host.isPolyTime_reduction (c := comp) (cX := .inp) (cO := .out) (gX := id)
    (start := .outer) (done := .done) (Equiv.refl Bool) extractEnds
    (Polynomial.C 14 * Polynomial.X + Polynomial.C 10) rfl
  intro w
  have hi : update (fun _ : K => ([] : List Bool)) .inp (w.map id) = st w [] [] [] [] [] [] := by
    funext k
    cases k <;> simp [st]
  rw [hi]
  have ho := outer_run w [] [] false
  unfold extractEnds
  cases hex : extractEndsAux w with
  | none =>
    rw [hex] at ho
    obtain ⟨v₁, S₁, h1, ho1⟩ := ho
    obtain ⟨v₂, S₂, h2, ho2⟩ := bad_step S₁ v₁ ho1
    refine ⟨v₂, S₂, (h1.trans (h2.le le_rfl)).mono ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · simpa [comp] using ho2
  | some lfs =>
    obtain ⟨ls, fs⟩ := lfs
    rw [hex] at ho
    obtain ⟨v₁, h1⟩ := ho
    simp only [List.append_nil] at h1
    obtain ⟨v₂, h2⟩ := finish_run ls fs v₁
    obtain ⟨hls, hfs⟩ := extractEndsAux_length hex
    refine ⟨v₂, st [] [] [] [] [] [] (delimit ls ++ fs), (h1.trans h2).mono ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · simp [st, comp]

end ExtractEnds

/-! ### Machine 2: verifying every precedence arc against the endpoint tables -/

namespace ArcVerify

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Computability
open Cslib.Complexity Cslib.Complexity.FramedCNF Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.Karp

private def lookupRaw (tbl : List Bool) (k : ℕ) : Option (List Bool) :=
  match _h : undelimit tbl with
  | none => none
  | some (e, rest) =>
    match k with
    | 0 => some e
    | k' + 1 => lookupRaw rest k'
termination_by tbl.length
decreasing_by exact undelimit_lt _h

private def arcLoop (L F : List Bool) : List (ℕ × ℕ) → Bool
  | [] => true
  | (i, j) :: arcs =>
    match lookupRaw L i, lookupRaw F j with
    | some a, some b => decide (TM2Recursive.bitsVal a < TM2Recursive.bitsVal b) && arcLoop L F arcs
    | _, _ => false

private def arcVerify (x w : List Bool) : Bool :=
  match bitDecode (α := List (ℕ × ℕ)) x, undelimit w with
  | some arcs, some (L, F) => arcLoop L F arcs
  | _, _ => false

private theorem lookupRaw_bitEncode (ns : List ℕ) (k : ℕ) :
    lookupRaw (bitEncode ns) k =
      if h : k < ns.length then some (encodeNat (ns[k])) else none := by
  induction ns generalizing k with
  | nil =>
    have hnil : bitEncode ([] : List ℕ) = [] := rfl
    rw [hnil, lookupRaw]
    split
    · simp
    · rename_i e rest heq
      cases heq
  | cons a ns ih =>
    change lookupRaw (delimit (encodeNat a) ++ bitEncode ns) k = _
    rw [lookupRaw]
    split
    · rename_i heq
      rw [undelimit_delimit] at heq
      cases heq
    · rename_i e rest heq
      rw [undelimit_delimit] at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
      cases k with
      | zero => simp
      | succ k' =>
        simpa using ih k'

private theorem arcLoop_bitEncode (lasts firsts : List ℕ) (arcs : List (ℕ × ℕ)) :
    arcLoop (bitEncode lasts) (bitEncode firsts) arcs = true ↔
      ∀ a ∈ arcs, a.1 < lasts.length ∧ a.2 < firsts.length ∧
        lasts.getD a.1 0 < firsts.getD a.2 0 := by
  induction arcs with
  | nil => simp [arcLoop]
  | cons a arcs ih =>
    obtain ⟨i, j⟩ := a
    simp only [arcLoop, lookupRaw_bitEncode, List.mem_cons, forall_eq_or_imp]
    split_ifs with hi hj
    · simp only [Bool.and_eq_true, decide_eq_true_eq, TM2Recursive.bitsVal_encodeNat, ih]
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      tauto
    · simp [hi, hj]
    · simp [hi]

private theorem arcVerify_canonical (A_raw : List Bool) (lasts firsts : List ℕ) :
    arcVerify A_raw (delimit (bitEncode lasts) ++ bitEncode firsts) = true ↔
      ∃ arcs, bitDecode (α := List (ℕ × ℕ)) A_raw = some arcs ∧
        ∀ a ∈ arcs, a.1 < lasts.length ∧ a.2 < firsts.length ∧
          lasts.getD a.1 0 < firsts.getD a.2 0 := by
  unfold arcVerify
  rw [undelimit_delimit]
  cases hd : bitDecode (α := List (ℕ × ℕ)) A_raw with
  | none => simp
  | some arcs =>
    simp [arcLoop_bitEncode]

private inductive K
  | pair (k : ListNatPair.K)
  | cmp (k : BinaryOrder.K)
  | lasts | firsts | idx | tmp | val | save
  deriving DecidableEq

private def allKs : List K :=
  ListNatPair.component.ks.map K.pair ++
    [.cmp .a, .cmp .b, .lasts, .firsts, .idx, .tmp, .val, .save]

private theorem allKs_nodup : allKs.Nodup := by
  have hp : (ListNatPair.component.ks.map K.pair).Nodup :=
    ListNatPair.component.ks_nodup.map fun _ _ h => K.pair.inj h
  rw [allKs, List.nodup_append]
  refine ⟨hp, by decide, ?_⟩
  intro x hx y hy
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem mem_allKs (k : K) : k ∈ allKs := by
  rw [allKs, List.mem_append]
  cases k with
  | pair j => exact Or.inl (List.mem_map.mpr ⟨j, ListNatPair.component.mem_ks j, rfl⟩)
  | cmp j => cases j <;> exact Or.inr (by decide)
  | lasts | firsts | idx | tmp | val | save => exact Or.inr (by decide)

private instance instFintypeK : Fintype K := Fintype.ofList allKs mem_allKs

private inductive Lab
  | pair (l : ListNatPair.Lab)
  | splitEnds | revLasts | arcLoop
  | readIdx (s : Bool) | revIdx (s : Bool)
  | walkLoop (s : Bool) | walkRead (s : Bool) | walkTest (s : Bool)
  | walkCopy (s : Bool) | walkSaveFound (s : Bool) | walkRestore (s : Bool)
  | walkUnrev (s : Bool) | walkSaveSkip (s : Bool)
  | dec (s : Bool) | decFix (s : Bool) | decRev (s : Bool)
  | cmp (l : BinaryOrder.Lab)
  | yes | no
  deriving DecidableEq

private def labEquiv :
    Lab ≃ ListNatPair.Lab ⊕ BinaryOrder.Lab ⊕ Fin 5 ⊕ (Bool × Fin 13) where
  toFun
    | .pair l => .inl l
    | .cmp l => .inr (.inl l)
    | .splitEnds => .inr (.inr (.inl 0))
    | .revLasts => .inr (.inr (.inl 1))
    | .arcLoop => .inr (.inr (.inl 2))
    | .yes => .inr (.inr (.inl 3))
    | .no => .inr (.inr (.inl 4))
    | .readIdx s => .inr (.inr (.inr (s, 0)))
    | .revIdx s => .inr (.inr (.inr (s, 1)))
    | .walkLoop s => .inr (.inr (.inr (s, 2)))
    | .walkRead s => .inr (.inr (.inr (s, 3)))
    | .walkTest s => .inr (.inr (.inr (s, 4)))
    | .walkCopy s => .inr (.inr (.inr (s, 5)))
    | .walkSaveFound s => .inr (.inr (.inr (s, 6)))
    | .walkRestore s => .inr (.inr (.inr (s, 7)))
    | .walkUnrev s => .inr (.inr (.inr (s, 8)))
    | .walkSaveSkip s => .inr (.inr (.inr (s, 9)))
    | .dec s => .inr (.inr (.inr (s, 10)))
    | .decFix s => .inr (.inr (.inr (s, 11)))
    | .decRev s => .inr (.inr (.inr (s, 12)))
  invFun
    | .inl l => .pair l
    | .inr (.inl l) => .cmp l
    | .inr (.inr (.inl 0)) => .splitEnds
    | .inr (.inr (.inl 1)) => .revLasts
    | .inr (.inr (.inl 2)) => .arcLoop
    | .inr (.inr (.inl 3)) => .yes
    | .inr (.inr (.inl 4)) => .no
    | .inr (.inr (.inr (s, 0))) => .readIdx s
    | .inr (.inr (.inr (s, 1))) => .revIdx s
    | .inr (.inr (.inr (s, 2))) => .walkLoop s
    | .inr (.inr (.inr (s, 3))) => .walkRead s
    | .inr (.inr (.inr (s, 4))) => .walkTest s
    | .inr (.inr (.inr (s, 5))) => .walkCopy s
    | .inr (.inr (.inr (s, 6))) => .walkSaveFound s
    | .inr (.inr (.inr (s, 7))) => .walkRestore s
    | .inr (.inr (.inr (s, 8))) => .walkUnrev s
    | .inr (.inr (.inr (s, 9))) => .walkSaveSkip s
    | .inr (.inr (.inr (s, 10))) => .dec s
    | .inr (.inr (.inr (s, 11))) => .decFix s
    | .inr (.inr (.inr (s, 12))) => .decRev s
  left_inv l := by cases l <;> rfl
  right_inv x := by
    rcases x with l | l | i | ⟨s, i⟩
    · rfl
    · rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl

private instance instFintypeLab : Fintype Lab := Fintype.ofEquiv _ labEquiv.symm

private def pairEmb : SEmb (fun _ : ListNatPair.K => Bool) (fun _ : K => Bool) where
  e := K.pair
  inj _ _ h := K.pair.inj h
  ι _ := Equiv.refl Bool

private def pairLabel : ListNatPair.Lab → Lab
  | .good => .splitEnds
  | .bad => .no
  | l => .pair l

private def cmpEmb : SEmb (fun _ : BinaryOrder.K => Bool) (fun _ : K => Bool) where
  e := K.cmp
  inj _ _ h := K.cmp.inj h
  ι _ := Equiv.refl Bool

private def cmpLabel : BinaryOrder.Lab → Lab
  | .done .lt => .arcLoop
  | .done .eq => .no
  | .done .gt => .no
  | l => .cmp l

private def idxSrc (s : Bool) : K :=
  if s then .pair (.output true) else .pair (.output false)

private def tblSrc (s : Bool) : K :=
  if s then .firsts else .lasts

private def cmpDst (s : Bool) : K :=
  if s then .cmp .b else .cmp .a

private def afterWalk (s : Bool) : Lab :=
  if s then .cmp (.scan .eq) else .readIdx true

private def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .pair l => mapS pairEmb pairLabel (ListNatPair.prog l)
  | .splitEnds => Block.read .firsts .tmp some id .splitEnds .revLasts .no
  | .revLasts => moveB .tmp .lasts some id .revLasts .arcLoop
  | .arcLoop => .peek (.pair (.output false)) (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .readIdx false) (.goto fun _ => .yes)
  | .readIdx s => Block.read (idxSrc s) .tmp some id (.readIdx s) (.revIdx s) .no
  | .revIdx s => moveB .tmp .idx some id (.revIdx s) (.walkLoop s)
  | .walkLoop s => .peek (tblSrc s) (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .walkRead s) (.goto fun _ => .no)
  | .walkRead s => Block.read (tblSrc s) .tmp some id (.walkRead s) (.walkTest s) .no
  | .walkTest s => .peek .idx (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .walkCopy s) (.goto fun _ => .walkUnrev s)
  | .walkCopy s => splitB .tmp (cmpDst s) .val some id id (.walkCopy s) (.walkSaveFound s)
  | .walkSaveFound s => emitFrame .val .save some id (.walkSaveFound s) (.walkRestore s)
  | .walkRestore s => moveB .save (tblSrc s) some id (.walkRestore s) (afterWalk s)
  | .walkUnrev s => moveB .tmp .val some id (.walkUnrev s) (.walkSaveSkip s)
  | .walkSaveSkip s => emitFrame .val .save some id (.walkSaveSkip s) (.dec s)
  | .dec s => .pop .idx (fun _ o => o.getD true) <| .branch id
      (.goto fun _ => .decFix s) (.push .val (fun _ => true) (.goto fun _ => .dec s))
  | .decFix s => .peek .idx (fun _ o => o.isSome) <| .branch id
      (.push .idx (fun _ => false) (.goto fun _ => .decRev s)) (.goto fun _ => .decRev s)
  | .decRev s => moveB .val .idx some id (.decRev s) (.walkLoop s)
  | .cmp l => mapS cmpEmb cmpLabel (BinaryOrder.prog l)
  | .yes | .no => .halt

private theorem embeds_pair : Embeds pairEmb pairLabel ListNatPair.prog prog := by
  intro l
  cases l with
  | good | bad => exact Or.inr rfl
  | loop | block | back | pair _ | emit _ | finish _ => exact Or.inl rfl

private theorem embeds_cmp : Embeds cmpEmb cmpLabel BinaryOrder.prog prog := by
  intro l
  cases l with
  | done o => cases o <;> exact Or.inr rfl
  | scan o => exact Or.inl rfl

private theorem dec_run (s : Bool) (p a : List Bool) (v : Bool) (S : K → List Bool)
    (hi : S .idx = p) (hv : S .val = a) :
    ∃ v' T, RunLe prog (2 * p.length + a.length + 3)
      ⟨some (.dec s), v, S⟩ ⟨some (.walkLoop s), v', T⟩ ∧
      T .idx = a.reverse ++ CspVerify.decBits p ∧
      T .val = [] ∧
      ∀ k, k ≠ .idx → k ≠ .val → T k = S k := by
  induction p generalizing a v S with
  | nil =>
    have h1 : Run prog 1 ⟨some (.dec s), v, S⟩ ⟨some (.decFix s), true, update S .idx []⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, hi]
    have h2 : Run prog 1 ⟨some (.decFix s), true, update S .idx []⟩
        ⟨some (.decRev s), false, update S .idx []⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux]
    obtain ⟨v', T, h3, htv, hti, htk⟩ := moveB_run (M := prog) (a := K.val) (b := K.idx)
      (d := some) (g := id) (self := .decRev s) (next := .walkLoop s)
      rfl (by decide) a a [] false (update S .idx []) (by simp [hv]) rfl rfl
    refine ⟨v', T, ((h1.trans h2).trans h3).le (by simp; omega), ?_, htv, ?_⟩
    · simpa [CspVerify.decBits] using hti
    · intro k hki hkv
      rw [htk k hkv hki]
      simp [hki]
  | cons b p ih =>
    cases b with
    | false =>
      let S₁ := update (update S .idx p) .val (true :: a)
      have h1 : Run prog 1 ⟨some (.dec s), v, S⟩ ⟨some (.dec s), false, S₁⟩ := by
        apply Run.single
        simp [prog, TM2.stepAux, hi, hv, S₁]
      obtain ⟨v', T, h2, hti, htv, htk⟩ := ih (true :: a) false S₁ (by simp [S₁]) (by simp [S₁])
      refine ⟨v', T, ((h1.le le_rfl).trans h2).mono (by simp; omega), ?_, htv, ?_⟩
      · simpa [CspVerify.decBits, List.reverse_cons, List.append_assoc] using hti
      · intro k hki hkv
        rw [htk k hki hkv]
        simp [S₁, hki, hkv]
    | true =>
      let q := if p = [] then [] else false :: p
      let S₁ := update S .idx p
      let S₂ := update S₁ .idx q
      have h1 : Run prog 1 ⟨some (.dec s), v, S⟩ ⟨some (.decFix s), true, S₁⟩ := by
        apply Run.single
        simp [prog, TM2.stepAux, hi, S₁]
      have h2 : Run prog 1 ⟨some (.decFix s), true, S₁⟩
          ⟨some (.decRev s), p.isEmpty.not, S₂⟩ := by
        apply Run.single
        cases p <;> simp [prog, TM2.stepAux, S₁, S₂, q]
      obtain ⟨v', T, h3, htv, hti, htk⟩ := moveB_run (M := prog) (a := K.val) (b := K.idx)
        (d := some) (g := id) (self := .decRev s) (next := .walkLoop s)
        rfl (by decide) a a [] p.isEmpty.not S₂ (by simp [S₂, S₁, hv]) rfl rfl
      refine ⟨v', T, ((h1.trans h2).trans h3).le (by simp; omega), ?_, htv, ?_⟩
      · simpa [S₂, q, CspVerify.decBits] using hti
      · intro k hki hkv
        rw [htk k hkv hki]
        simp [S₂, S₁, hki]

private theorem walk_run (s : Bool) (B Tlen : ℕ) :
    ∀ (rem pref : List Bool) (k : ℕ) (v : Bool) (S : K → List Bool),
      pref.length + rem.length ≤ Tlen →
      k.size ≤ B →
      S (tblSrc s) = rem →
      S .idx = encodeNat k →
      S .tmp = [] →
      S .val = [] →
      S .save = pref.reverse →
      S (cmpDst s) = [] →
      match lookupRaw rem k with
      | none =>
        ∃ v' T, RunLe prog (rem.length * (2 * B + 8) + 3 * Tlen + 7)
          ⟨some (.walkLoop s), v, S⟩ ⟨some .no, v', T⟩
      | some e =>
        ∃ v' T, RunLe prog (rem.length * (2 * B + 8) + 3 * Tlen + 7)
          ⟨some (.walkLoop s), v, S⟩ ⟨some (afterWalk s), v', T⟩ ∧
          e.length ≤ rem.length ∧
          T (tblSrc s) = pref ++ rem ∧
          T (cmpDst s) = e ∧
          T .idx = [] ∧ T .tmp = [] ∧ T .val = [] ∧ T .save = [] ∧
          ∀ j, j ≠ tblSrc s → j ≠ cmpDst s → j ≠ .idx → j ≠ .tmp → j ≠ .val → j ≠ .save →
            T j = S j := by
  have hne_st : tblSrc s ≠ .tmp := by cases s <;> decide
  have hne_sd : tblSrc s ≠ cmpDst s := by cases s <;> decide
  have hne_si : tblSrc s ≠ .idx := by cases s <;> decide
  have hne_sv : tblSrc s ≠ .val := by cases s <;> decide
  have hne_ss : tblSrc s ≠ .save := by cases s <;> decide
  have hne_dt : cmpDst s ≠ .tmp := by cases s <;> decide
  have hne_di : cmpDst s ≠ .idx := by cases s <;> decide
  have hne_dv : cmpDst s ≠ .val := by cases s <;> decide
  have hne_ds : cmpDst s ≠ .save := by cases s <;> decide
  intro rem
  induction hrl : rem.length using Nat.strong_induction_on generalizing rem with
  | _ m ih =>
    subst hrl
    intro pref k v S hTlen hkB hsrc hidx htmp hval hsave hdst
    rw [lookupRaw]
    cases hu : undelimit rem with
    | none =>
      cases rem with
      | nil =>
        refine ⟨false, S, (Run.single ?_).le (by omega)⟩
        simp [prog, TM2.stepAux, hsrc]
      | cons b rem' =>
        have h1 : Run prog 1 ⟨some (.walkLoop s), v, S⟩ ⟨some (.walkRead s), true, S⟩ := by
          apply Run.single
          simp [prog, TM2.stepAux, hsrc]
        obtain ⟨v', T, h2⟩ := Block.run_none (M := prog) (a := tblSrc s) (b := K.tmp)
          (d := some) (g := id) (self := .walkRead s) (good := .walkTest s) (bad := .no)
          rfl hne_st id (fun _ => rfl) (b :: rem') true S (by simpa using hsrc) hu
        have hmul : (b :: rem').length ≤ (b :: rem').length * (2 * B + 8) :=
          Nat.le_mul_of_pos_right _ (by omega)
        exact ⟨v', T, ((h1.le le_rfl).trans h2).mono (by omega)⟩
    | some pr =>
      obtain ⟨e, rem'⟩ := pr
      have hrem := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      have hrem_ne : rem ≠ [] := by rw [hrem]; cases e <;> simp [delimit]
      have h1 : Run prog 1 ⟨some (.walkLoop s), v, S⟩ ⟨some (.walkRead s), true, S⟩ := by
        apply Run.single
        cases hrc : rem with
        | nil => exact (hrem_ne hrc).elim
        | cons _ _ => simp [prog, TM2.stepAux, hsrc, hrc]
      obtain ⟨S₂, h2, h2s, h2t, h2k⟩ := Block.run_delimit (M := prog) (a := tblSrc s) (b := K.tmp)
        (d := some) (g := id) (self := .walkRead s) (good := .walkTest s) (bad := .no)
        rfl hne_st id (fun _ => rfl) e rem' true S (by simpa [hrem] using hsrc)
      have h2t' : S₂ .tmp = e.reverse := by simpa [htmp] using h2t
      have h2i : S₂ .idx = encodeNat k := (h2k .idx hne_si.symm (by decide)).trans hidx
      have h2v : S₂ .val = [] := (h2k .val hne_sv.symm (by decide)).trans hval
      have h2sv : S₂ .save = pref.reverse := (h2k .save hne_ss.symm (by decide)).trans hsave
      have h2d : S₂ (cmpDst s) = [] := (h2k (cmpDst s) hne_sd.symm hne_dt).trans hdst
      have hlen_rem : rem.length = 2 * e.length + 1 + rem'.length := by
        rw [hrem, List.length_append, length_delimit]
      cases k with
      | zero =>
        have he0 : encodeNat 0 = [] := rfl
        have h3 : Run prog 1 ⟨some (.walkTest s), false, S₂⟩ ⟨some (.walkCopy s), true, S₂⟩ := by
          apply Run.single
          simp [prog, TM2.stepAux, h2i, he0]
        obtain ⟨S₄, h4, h4t, h4d, h4v, h4k⟩ := splitB_run (M := prog) (a := K.tmp) (b := cmpDst s)
          (c := K.val) (d := some) (gb := id) (gc := id) (self := .walkCopy s)
          (next := .walkSaveFound s) rfl hne_dt.symm (by decide) hne_dv id (fun _ => rfl)
          e.reverse [] true S₂ rfl (by simpa using h2t')
        have h4d' : S₄ (cmpDst s) = e := by simpa [h2d] using h4d
        have h4v' : S₄ .val = e := by simpa [h2v] using h4v
        have h4sv : S₄ .save = pref.reverse :=
          (h4k .save (by decide) hne_ds.symm (by decide)).trans h2sv
        have h4s : S₄ (tblSrc s) = rem' :=
          (h4k (tblSrc s) hne_st hne_sd hne_sv).trans h2s
        obtain ⟨S₅, h5, h5v, h5sv, h5k⟩ := emitFrame_run (M := prog) (a := K.val) (b := K.save)
          (d := some) (g := id) (self := .walkSaveFound s) (next := .walkRestore s)
          rfl (by decide) id (fun _ => rfl) e [] false S₄ rfl (by simpa using h4v')
        have h5sv' : S₅ .save = (pref ++ delimit e).reverse := by
          simpa [h4sv, List.reverse_append] using h5sv
        have h5s : S₅ (tblSrc s) = rem' := (h5k (tblSrc s) hne_sv hne_ss).trans h4s
        obtain ⟨v₆, S₆, h6, h6sv, h6s, h6k⟩ := moveB_run (M := prog) (a := K.save) (b := tblSrc s)
          (d := some) (g := id) (self := .walkRestore s) (next := afterWalk s)
          rfl hne_ss.symm (pref ++ delimit e).reverse (pref ++ delimit e).reverse [] false S₅
          (by simpa using h5sv') rfl rfl
        have h6s' : S₆ (tblSrc s) = pref ++ rem := by
          simpa [h5s, hrem, List.append_assoc] using h6s
        refine ⟨v₆, S₆, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).le ?_,
          by omega, h6s', ?_, ?_, ?_, ?_, h6sv, ?_⟩
        · simp only [List.length_reverse, List.length_append, length_delimit]
          omega
        · rw [h6k (cmpDst s) hne_ds hne_sd.symm, h5k (cmpDst s) hne_dv hne_ds, h4d']
        · rw [h6k .idx (by decide) hne_si.symm, h5k .idx (by decide) (by decide),
            h4k .idx (by decide) hne_di.symm (by decide), h2i, he0]
        · rw [h6k .tmp (by decide) hne_st.symm, h5k .tmp (by decide) (by decide), h4t]
        · rw [h6k .val (by decide) hne_sv.symm, h5v]
        · intro j hjs hjd hji hjt hjv hjsv
          rw [h6k j hjsv hjs, h5k j hjv hjsv, h4k j hjt hjd hjv, h2k j hjs hjt]
      | succ k' =>
        have hne_enc : encodeNat (k' + 1) ≠ [] := by
          intro h
          have := congrArg List.length h
          simp only [BinaryNatEncoding.length_encodeNat, List.length_nil] at this
          have hpos : 0 < (k' + 1).size := Nat.size_pos.mpr (Nat.succ_pos k')
          omega
        have h3 : Run prog 1 ⟨some (.walkTest s), false, S₂⟩ ⟨some (.walkUnrev s), false, S₂⟩ := by
          apply Run.single
          cases he : encodeNat (k' + 1) with
          | nil => exact (hne_enc he).elim
          | cons _ _ => simp [prog, TM2.stepAux, h2i, he]
        obtain ⟨v₄, S₄, h4, h4t, h4v, h4k⟩ := moveB_run (M := prog) (a := K.tmp) (b := K.val)
          (d := some) (g := id) (self := .walkUnrev s) (next := .walkSaveSkip s)
          rfl (by decide) e.reverse e.reverse [] false S₂ (by simpa using h2t') rfl rfl
        have h4v' : S₄ .val = e := by simpa [h2v] using h4v
        have h4sv : S₄ .save = pref.reverse := (h4k .save (by decide) (by decide)).trans h2sv
        obtain ⟨S₅, h5, h5v, h5sv, h5k⟩ := emitFrame_run (M := prog) (a := K.val) (b := K.save)
          (d := some) (g := id) (self := .walkSaveSkip s) (next := .dec s)
          rfl (by decide) id (fun _ => rfl) e [] v₄ S₄ rfl (by simpa using h4v')
        have h5sv' : S₅ .save = (pref ++ delimit e).reverse := by
          simpa [h4sv, List.reverse_append] using h5sv
        have h5i : S₅ .idx = encodeNat (k' + 1) :=
          (h5k .idx (by decide) (by decide)).trans
            ((h4k .idx (by decide) (by decide)).trans h2i)
        obtain ⟨v₆, S₆, h6, h6i, h6v, h6k⟩ := dec_run s (encodeNat (k' + 1)) [] false S₅ h5i h5v
        rw [List.reverse_nil, List.nil_append, CspVerify.decBits_encodeNat] at h6i
        have h6s : S₆ (tblSrc s) = rem' :=
          (h6k (tblSrc s) hne_si hne_sv).trans
            ((h5k (tblSrc s) hne_sv hne_ss).trans ((h4k (tblSrc s) hne_st hne_sv).trans h2s))
        have h6t : S₆ .tmp = [] :=
          (h6k .tmp (by decide) (by decide)).trans ((h5k .tmp (by decide) (by decide)).trans h4t)
        have h6sv : S₆ .save = (pref ++ delimit e).reverse :=
          (h6k .save (by decide) (by decide)).trans h5sv'
        have h6d : S₆ (cmpDst s) = [] :=
          (h6k (cmpDst s) hne_di hne_dv).trans
            ((h5k (cmpDst s) hne_dv hne_ds).trans ((h4k (cmpDst s) hne_dt hne_dv).trans h2d))
        have h15 : RunLe prog (3 * e.length + 5)
            ⟨some (.walkLoop s), v, S⟩ ⟨some (.dec s), false, S₅⟩ :=
          ((((h1.trans h2).trans h3).trans h4).trans h5).le (by simp; omega)
        have hpre : RunLe prog (3 * e.length + 2 * B + 8)
            ⟨some (.walkLoop s), v, S⟩ ⟨some (.walkLoop s), v₆, S₆⟩ := by
          have hl : (encodeNat (k' + 1)).length ≤ B := by
            rw [BinaryNatEncoding.length_encodeNat]; exact hkB
          exact (h15.trans h6).mono (by simp; omega)
        have hTlen' : (pref ++ delimit e).length + rem'.length ≤ Tlen := by
          simp only [List.length_append, length_delimit]
          omega
        have hkB' : k'.size ≤ B := (Nat.size_le_size (Nat.le_succ k')).trans hkB
        have hrec := ih rem'.length (undelimit_lt hu) rem' rfl (pref ++ delimit e) k' v₆ S₆
          hTlen' hkB' h6s h6i h6t h6v h6sv h6d
        have hstep_le : 3 * e.length + 2 * B + 8 +
            (rem'.length * (2 * B + 8) + 3 * Tlen + 7) ≤
            rem.length * (2 * B + 8) + 3 * Tlen + 7 := by
          rw [hlen_rem, Nat.add_mul, Nat.add_mul, Nat.one_mul]
          have : 3 * e.length ≤ 2 * e.length * (2 * B + 8) := by
            have := Nat.mul_le_mul_left (2 * e.length) (show 8 ≤ 2 * B + 8 by omega)
            omega
          omega
        dsimp only
        cases hlu : lookupRaw rem' k' with
        | none =>
          rw [hlu] at hrec
          obtain ⟨v', T, h7⟩ := hrec
          exact ⟨v', T, (hpre.trans h7).mono hstep_le⟩
        | some e' =>
          rw [hlu] at hrec
          obtain ⟨v', T, h7, hel', hTs, hTd, hTi, hTt, hTv, hTsv, hTf⟩ := hrec
          refine ⟨v', T, (hpre.trans h7).mono hstep_le, by omega,
            by simpa [hrem, List.append_assoc] using hTs, hTd, hTi, hTt, hTv, hTsv, ?_⟩
          intro j hjs hjd hji hjt hjv hjsv
          rw [hTf j hjs hjd hji hjt hjv hjsv, h6k j hji hjv, h5k j hjv hjsv,
            h4k j hjt hjv, h2k j hjs hjt]

private theorem readIdx_run (s : Bool) (k : ℕ) (rest : List Bool) (v : Bool) (S : K → List Bool)
    (hs : S (idxSrc s) = delimit (encodeNat k) ++ rest) (ht : S .tmp = []) (hi : S .idx = []) :
    ∃ v' T, RunLe prog (2 * k.size + 2)
      ⟨some (.readIdx s), v, S⟩ ⟨some (.walkLoop s), v', T⟩ ∧
      T (idxSrc s) = rest ∧ T .tmp = [] ∧ T .idx = encodeNat k ∧
      ∀ j, j ≠ idxSrc s → j ≠ .tmp → j ≠ .idx → T j = S j := by
  have hne_it : idxSrc s ≠ .tmp := by cases s <;> decide
  have hne_ii : idxSrc s ≠ .idx := by cases s <;> decide
  obtain ⟨S₁, h1, h1s, h1t, h1k⟩ := Block.run_delimit (M := prog) (a := idxSrc s) (b := K.tmp)
    (d := some) (g := id) (self := .readIdx s) (good := .revIdx s) (bad := .no)
    rfl hne_it id (fun _ => rfl) (encodeNat k) rest v S (by simpa using hs)
  have h1t' : S₁ .tmp = (encodeNat k).reverse := by simpa [ht] using h1t
  have h1i : S₁ .idx = [] := (h1k .idx hne_ii.symm (by decide)).trans hi
  obtain ⟨v₂, S₂, h2, h2t, h2i, h2k⟩ := moveB_run (M := prog) (a := K.tmp) (b := K.idx)
    (d := some) (g := id) (self := .revIdx s) (next := .walkLoop s)
    rfl (by decide) (encodeNat k).reverse (encodeNat k).reverse [] false S₁
    (by simpa using h1t') rfl rfl
  refine ⟨v₂, S₂, (h1.trans h2).le (by simp; omega),
    (h2k (idxSrc s) hne_it hne_ii).trans h1s, h2t, by simpa [h1i] using h2i, ?_⟩
  intro j hjs hjt hji
  rw [h2k j hjt hji, h1k j hjs hjt]

private theorem cmp_run (a b : List Bool) (v : Bool) (S : K → List Bool)
    (ha : S (.cmp .a) = a) (hb : S (.cmp .b) = b) :
    ∃ v' T, RunLe prog (a.length + b.length + 1)
      ⟨some (.cmp (.scan .eq)), v, S⟩
      ⟨some (if TM2Recursive.bitsVal a < TM2Recursive.bitsVal b then .arcLoop else .no), v', T⟩ ∧
      T (.cmp .a) = [] ∧ T (.cmp .b) = [] ∧
      ∀ j, j ≠ .cmp .a → j ≠ .cmp .b → T j = S j := by
  obtain ⟨v', hr⟩ := BinaryOrder.run a b .eq v
  have hmeq (o : Ordering) : BinaryOrder.mergeOrder .eq o = o := by cases o <;> rfl
  rw [hmeq] at hr
  have hag : Agree cmpEmb (BinaryOrder.st a b) S := by
    intro k; cases k <;> simp [cmpEmb, BinaryOrder.st, ha, hb]
  obtain ⟨T, ht, ha', hfr⟩ := runLe_embed cmpLabel embeds_cmp hr hag
  have hlbl : cmpLabel (.done (compare (TM2Recursive.bitsVal a) (TM2Recursive.bitsVal b))) =
      if TM2Recursive.bitsVal a < TM2Recursive.bitsVal b then .arcLoop else .no := by
    cases hc : compare (TM2Recursive.bitsVal a) (TM2Recursive.bitsVal b) with
    | lt =>
      have hlt := Nat.compare_eq_lt.mp hc
      simp [cmpLabel, hlt]
    | eq =>
      have heq := Nat.compare_eq_eq.mp hc
      simp [cmpLabel, heq]
    | gt =>
      have hgt := Nat.compare_eq_gt.mp hc
      have hnot : ¬ TM2Recursive.bitsVal a < TM2Recursive.bitsVal b := by omega
      simp [cmpLabel, hnot]
  rw [hlbl] at ht
  refine ⟨v', T, ht, by simpa [cmpEmb, BinaryOrder.st] using ha' .a,
    by simpa [cmpEmb, BinaryOrder.st] using ha' .b, ?_⟩
  intro j hja hjb
  apply hfr j
  intro k
  cases k <;> simp [cmpEmb, hja.symm, hjb.symm]

private theorem arcs_run (N : ℕ) (L F : List Bool) (hL : L.length ≤ N) (hF : F.length ≤ N) :
    ∀ (arcs : List (ℕ × ℕ)) (v : Bool) (S : K → List Bool),
      (∀ a ∈ arcs, a.1.size ≤ 4 * N ∧ a.2.size ≤ 4 * N) →
      S (.pair (.output false)) = bitEncode (arcs.map Prod.fst) →
      S (.pair (.output true)) = bitEncode (arcs.map Prod.snd) →
      S .lasts = L → S .firsts = F →
      S .idx = [] → S .tmp = [] → S .val = [] → S .save = [] →
      S (.cmp .a) = [] → S (.cmp .b) = [] →
      ∃ v' T, RunLe prog (arcs.length * (40 * (N + 1) ^ 2) + 1)
        ⟨some .arcLoop, v, S⟩ ⟨some (if arcLoop L F arcs then .yes else .no), v', T⟩ := by
  intro arcs
  induction arcs with
  | nil =>
    intro v S _ hI _ _ _ _ _ _ _ _ _
    refine ⟨false, S, (Run.single ?_).le (by simp)⟩
    have hI' : S (.pair (.output false)) = [] := hI
    simp [prog, TM2.stepAux, hI', arcLoop]
  | cons a arcs ih =>
    obtain ⟨i, j⟩ := a
    intro v S hsz hI hJ hSl hSf hSi hSt hSv hSsv hSca hScb
    obtain ⟨hiB, hjB⟩ := hsz (i, j) (by simp)
    have hI' : S (.pair (.output false)) =
        delimit (encodeNat i) ++ bitEncode (arcs.map Prod.fst) := hI
    have hJ' : S (.pair (.output true)) =
        delimit (encodeNat j) ++ bitEncode (arcs.map Prod.snd) := hJ
    have h1 : Run prog 1 ⟨some .arcLoop, v, S⟩ ⟨some (.readIdx false), true, S⟩ := by
      apply Run.single
      cases he : encodeNat i <;> simp [prog, TM2.stepAux, hI', he, delimit]
    obtain ⟨v₂, S₂, h2, h2I, h2t, h2i, h2f⟩ := readIdx_run false i (bitEncode (arcs.map Prod.fst))
      true S hI' hSt hSi
    have h2J : S₂ (.pair (.output true)) =
        delimit (encodeNat j) ++ bitEncode (arcs.map Prod.snd) :=
      (h2f _ (by decide) (by decide) (by decide)).trans hJ'
    have h2l : S₂ .lasts = L := (h2f _ (by decide) (by decide) (by decide)).trans hSl
    have h2fr : S₂ .firsts = F := (h2f _ (by decide) (by decide) (by decide)).trans hSf
    have h2v : S₂ .val = [] := (h2f _ (by decide) (by decide) (by decide)).trans hSv
    have h2sv : S₂ .save = [] := (h2f _ (by decide) (by decide) (by decide)).trans hSsv
    have h2ca : S₂ (.cmp .a) = [] := (h2f _ (by decide) (by decide) (by decide)).trans hSca
    have h2cb : S₂ (.cmp .b) = [] := (h2f _ (by decide) (by decide) (by decide)).trans hScb
    have hper : (1 + (2 * i.size + 2)) + (L.length * (2 * (4 * N) + 8) + 3 * N + 7) +
        (2 * j.size + 2) + (F.length * (2 * (4 * N) + 8) + 3 * N + 7) + (L.length + F.length + 1) ≤
        40 * (N + 1) ^ 2 := by
      have hL1 : L.length * (8 * N + 8) ≤ N * (8 * N + 8) := Nat.mul_le_mul_right _ hL
      have hF1 : F.length * (8 * N + 8) ≤ N * (8 * N + 8) := Nat.mul_le_mul_right _ hF
      nlinarith
    cases hli : lookupRaw L i with
    | none =>
      rw [arcLoop, hli]
      have h3 := walk_run false (4 * N) N L [] i v₂ S₂ (by simpa using hL) hiB h2l h2i h2t h2v h2sv
        h2ca
      rw [hli] at h3
      obtain ⟨v', T, h3'⟩ := h3
      refine ⟨v', T, (((h1.le le_rfl).trans h2).trans h3').mono ?_⟩
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    | some ea =>
      have h3 := walk_run false (4 * N) N L [] i v₂ S₂ (by simpa using hL) hiB h2l h2i h2t h2v h2sv
        h2ca
      rw [hli] at h3
      obtain ⟨v₃, S₃, h3', hea, h3l, h3ca, h3i, h3t, h3v, h3sv, h3f⟩ := h3
      have h3I : S₃ (.pair (.output false)) = bitEncode (arcs.map Prod.fst) :=
        (h3f _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2I
      have h3J : S₃ (.pair (.output true)) =
          delimit (encodeNat j) ++ bitEncode (arcs.map Prod.snd) :=
        (h3f _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2J
      have h3fr : S₃ .firsts = F :=
        (h3f _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2fr
      have h3cb : S₃ (.cmp .b) = [] :=
        (h3f _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2cb
      obtain ⟨v₄, S₄, h4, h4J, h4t, h4i, h4f⟩ := readIdx_run true j (bitEncode (arcs.map Prod.snd))
        v₃ S₃ h3J h3t h3i
      have h4I : S₄ (.pair (.output false)) = bitEncode (arcs.map Prod.fst) :=
        (h4f _ (by decide) (by decide) (by decide)).trans h3I
      have h4l : S₄ .lasts = L := (h4f _ (by decide) (by decide) (by decide)).trans h3l
      have h4fr : S₄ .firsts = F := (h4f _ (by decide) (by decide) (by decide)).trans h3fr
      have h4v : S₄ .val = [] := (h4f _ (by decide) (by decide) (by decide)).trans h3v
      have h4sv : S₄ .save = [] := (h4f _ (by decide) (by decide) (by decide)).trans h3sv
      have h4ca : S₄ (.cmp .a) = ea := (h4f _ (by decide) (by decide) (by decide)).trans h3ca
      have h4cb : S₄ (.cmp .b) = [] := (h4f _ (by decide) (by decide) (by decide)).trans h3cb
      cases hlj : lookupRaw F j with
      | none =>
        rw [arcLoop, hli, hlj]
        have h5 := walk_run true (4 * N) N F [] j v₄ S₄ (by simpa using hF) hjB h4fr h4i h4t h4v
          h4sv h4cb
        rw [hlj] at h5
        obtain ⟨v', T, h5'⟩ := h5
        refine ⟨v', T, (((((h1.le le_rfl).trans h2).trans h3').trans h4).trans h5').mono ?_⟩
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      | some eb =>
        rw [arcLoop, hli, hlj]
        have h5 := walk_run true (4 * N) N F [] j v₄ S₄ (by simpa using hF) hjB h4fr h4i h4t h4v
          h4sv h4cb
        rw [hlj] at h5
        obtain ⟨v₅, S₅, h5', heb, h5fr, h5cb, h5i, h5t, h5v, h5sv, h5f⟩ := h5
        have h5I : S₅ (.pair (.output false)) = bitEncode (arcs.map Prod.fst) :=
          (h5f _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4I
        have h5J : S₅ (.pair (.output true)) = bitEncode (arcs.map Prod.snd) :=
          (h5f _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4J
        have h5l : S₅ .lasts = L :=
          (h5f _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4l
        have h5ca : S₅ (.cmp .a) = ea :=
          (h5f _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4ca
        obtain ⟨v₆, S₆, h6, h6ca, h6cb, h6f⟩ := cmp_run ea eb v₅ S₅ h5ca h5cb
        have hstep : RunLe prog (40 * (N + 1) ^ 2) ⟨some .arcLoop, v, S⟩
            ⟨some (if TM2Recursive.bitsVal ea < TM2Recursive.bitsVal eb then .arcLoop else .no),
              v₆, S₆⟩ :=
          ((((((h1.le le_rfl).trans h2).trans h3').trans h4).trans h5').trans h6).mono (by omega)
        by_cases hlt : TM2Recursive.bitsVal ea < TM2Recursive.bitsVal eb
        · simp only [hlt, ↓reduceIte, decide_true, Bool.true_and] at hstep ⊢
          obtain ⟨v', T, h7⟩ := ih v₆ S₆ (fun x hx => hsz x (by simp [hx]))
            ((h6f _ (by decide) (by decide)).trans h5I)
            ((h6f _ (by decide) (by decide)).trans h5J)
            ((h6f _ (by decide) (by decide)).trans h5l)
            ((h6f _ (by decide) (by decide)).trans h5fr)
            ((h6f _ (by decide) (by decide)).trans h5i)
            ((h6f _ (by decide) (by decide)).trans h5t)
            ((h6f _ (by decide) (by decide)).trans h5v)
            ((h6f _ (by decide) (by decide)).trans h5sv)
            h6ca h6cb
          refine ⟨v', T, (hstep.trans h7).mono ?_⟩
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
        · simp only [hlt, ↓reduceIte, decide_false, Bool.false_and] at hstep ⊢
          refine ⟨v₆, S₆, hstep.mono ?_⟩
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          omega

private theorem mem_nat_size_le_bitEncode {ns : List ℕ} {a : ℕ} (ha : a ∈ ns) :
    a.size ≤ (bitEncode ns).length := by
  induction ns with
  | nil => simp at ha
  | cons b ns ih =>
    change a.size ≤ (delimit (encodeNat b) ++ bitEncode ns).length
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · have := ih ha; omega

private abbrev comp : Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := allKs
  ks_nodup := allKs_nodup
  mem_ks := mem_allKs

private theorem polyArcVerify :
    ComplexityTheory.IsPolyTime (fun q : List Bool × List Bool => arcVerify q.1 q.2) := by
  apply Host.isPolyTime_verifier (c := comp) (cX := .pair .input) (cW := .firsts)
    (gX := id) (gW := id) (start := .pair .loop) (yes := .yes) (no := .no) arcVerify
    (Polynomial.C 60 * (Polynomial.X + 1) ^ 3) (by decide) (by decide) rfl rfl
  intro x w
  let S₀ : K → List Bool :=
    update (update (fun _ => []) (.pair .input) (x.map id)) .firsts (w.map id)
  set N := x.length + w.length with hN
  have hS₀ : Agree pairEmb (ListNatPair.st x [] [] [] [] (NatPair.st [] [] [] [] [] [])) S₀ := by
    intro k
    cases k with
    | input => simp [pairEmb, ListNatPair.st, S₀]
    | acc b | output b => cases b <;> simp [pairEmb, ListNatPair.st, S₀]
    | pair k =>
      cases k with
      | pair k => cases k <;> simp [pairEmb, ListNatPair.st, NatPair.st, S₀]
      | buffer | left | right => simp [pairEmb, ListNatPair.st, NatPair.st, S₀]
  obtain ⟨v₁, S₁, h1, hfr₁, hag₁⟩ := ListNatPair.run_embedded pairEmb pairLabel embeds_pair
    x false S₀ hS₀
  unfold arcVerify
  cases hx : bitDecode (α := List (ℕ × ℕ)) x with
  | none =>
    simp only [hx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pairLabel] at h1 ⊢
    refine ⟨v₁, S₁, h1.mono ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have h1x : x.length ≤ N := by omega
    have h2 : N + 1 ≤ (N + 1) ^ 3 := Nat.le_self_pow (by decide) (N + 1)
    nlinarith
  | some arcs =>
    simp only [hx, Option.isSome_some, ↓reduceIte, pairLabel] at h1 ⊢
    have hag := hag₁ arcs hx
    have h1I : S₁ (.pair (.output false)) = bitEncode (arcs.map Prod.fst) := by
      simpa [pairEmb, ListNatPair.st] using hag (.output false)
    have h1J : S₁ (.pair (.output true)) = bitEncode (arcs.map Prod.snd) := by
      simpa [pairEmb, ListNatPair.st] using hag (.output true)
    have h1f : S₁ .firsts = w := by
      rw [hfr₁ .firsts (by intro k; simp [pairEmb])]
      simp [S₀]
    have h1zero : ∀ k : K, (∀ j, K.pair j ≠ k) → k ≠ .firsts → S₁ k = [] := by
      intro k hk hkf
      rw [hfr₁ k hk]
      have hki : k ≠ .pair .input := (hk .input).symm
      simp [S₀, hkf, hki]
    cases hw : undelimit w with
    | none =>
      obtain ⟨v₂, S₂, h2⟩ := Block.run_none (M := prog) (a := K.firsts) (b := K.tmp)
        (d := some) (g := id) (self := .splitEnds) (good := .revLasts) (bad := .no)
        rfl (by decide) id (fun _ => rfl) w v₁ S₁ (by simpa using h1f) hw
      refine ⟨v₂, S₂, (h1.trans h2).mono ?_⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have h2 : N + 1 ≤ (N + 1) ^ 3 := Nat.le_self_pow (by decide) (N + 1)
      nlinarith
    | some pr =>
      obtain ⟨L, F⟩ := pr
      have hweq := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hw
      have hwl : L.length ≤ N ∧ F.length ≤ N := by
        have := congrArg List.length hweq
        simp only [List.length_append, length_delimit] at this
        omega
      obtain ⟨S₂, h2, h2f, h2t, h2k⟩ := Block.run_delimit (M := prog) (a := K.firsts) (b := K.tmp)
        (d := some) (g := id) (self := .splitEnds) (good := .revLasts) (bad := .no)
        rfl (by decide) id (fun _ => rfl) L F v₁ S₁ (by simpa [hweq] using h1f)
      have h2t' : S₂ .tmp = L.reverse := by
        simpa [h1zero .tmp (by intro j; simp) (by decide)] using h2t
      have h2l : S₂ .lasts = [] :=
        (h2k .lasts (by decide) (by decide)).trans (h1zero .lasts (by intro j; simp) (by decide))
      obtain ⟨v₃, S₃, h3, h3t, h3l, h3k⟩ := moveB_run (M := prog) (a := K.tmp) (b := K.lasts)
        (d := some) (g := id) (self := .revLasts) (next := .arcLoop)
        rfl (by decide) L.reverse L.reverse [] false S₂ (by simpa using h2t') rfl rfl
      have h3l' : S₃ .lasts = L := by simpa [h2l] using h3l
      have hproj := ListNatPair.projection_length_le hx
      have hlen_arcs : arcs.length ≤ x.length := decoded_list_length_le hx
      have hsz : ∀ a ∈ arcs, a.1.size ≤ 4 * N ∧ a.2.size ≤ 4 * N := by
        intro a ha
        have h1s : a.1.size ≤ (bitEncode (arcs.map Prod.fst)).length :=
          mem_nat_size_le_bitEncode (List.mem_map.mpr ⟨a, ha, rfl⟩)
        have h2s : a.2.size ≤ (bitEncode (arcs.map Prod.snd)).length :=
          mem_nat_size_le_bitEncode (List.mem_map.mpr ⟨a, ha, rfl⟩)
        omega
      obtain ⟨v₄, S₄, h4⟩ := arcs_run N L F hwl.1 hwl.2 arcs v₃ S₃ hsz
        ((h3k _ (by decide) (by decide)).trans ((h2k _ (by decide) (by decide)).trans h1I))
        ((h3k _ (by decide) (by decide)).trans ((h2k _ (by decide) (by decide)).trans h1J))
        h3l'
        ((h3k _ (by decide) (by decide)).trans h2f)
        ((h3k _ (by decide) (by decide)).trans
          ((h2k _ (by decide) (by decide)).trans (h1zero .idx (by intro j; simp) (by decide))))
        h3t
        ((h3k _ (by decide) (by decide)).trans
          ((h2k _ (by decide) (by decide)).trans (h1zero .val (by intro j; simp) (by decide))))
        ((h3k _ (by decide) (by decide)).trans
          ((h2k _ (by decide) (by decide)).trans (h1zero .save (by intro j; simp) (by decide))))
        ((h3k _ (by decide) (by decide)).trans
          ((h2k _ (by decide) (by decide)).trans (h1zero (.cmp .a) (by intro j; simp) (by decide))))
        ((h3k _ (by decide) (by decide)).trans
          ((h2k _ (by decide) (by decide)).trans (h1zero (.cmp .b) (by intro j; simp) (by decide))))
      have h23 : RunLe prog (2 * L.length + 2)
          ⟨some .splitEnds, v₁, S₁⟩ ⟨some .arcLoop, v₃, S₃⟩ :=
        (h2.trans h3).le (by simp; omega)
      refine ⟨v₄, S₄, ((h1.trans h23).trans h4).mono ?_⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have hN1 : arcs.length * (40 * (N + 1) ^ 2) ≤ N * (40 * (N + 1) ^ 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have hcube : (N + 1) ^ 3 = (N + 1) * (N + 1) ^ 2 := by ring
      have hlin : N + 1 ≤ (N + 1) ^ 2 := by nlinarith
      nlinarith

end ArcVerify

section Membership

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity Cslib.Complexity.FramedCNF
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open FlowShopScheduling (FlowShopSchedulingInstance)
open FlowShopScheduling.Verification (check isPolyTime_check check_iff outerD_iff localD_iff
  pairD_iff)

private def validEnds (w : List Bool) : Bool :=
  (undelimit (ExtractEnds.extractEnds w)).isSome

private def normEnds (w : List Bool) : List Bool :=
  delimit (normList (field true false (ExtractEnds.extractEnds w))) ++
    normList (field false true (ExtractEnds.extractEnds w))

private def verify (q : List Bool × List Bool) : Bool :=
  emptyYes q.1 ||
    (valid4 q.1 && !(jobsOf q.1).isEmpty && allUnitJobs (jobsOf q.1) &&
      check (dropArcs q.1) q.2 && validEnds q.2 &&
      ArcVerify.arcVerify (arcsOf q.1) (normEnds q.2))

private theorem polyMapSnd {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun p : List Bool × List Bool => (p.1, f p.2)) :=
  (isPolyTime_swap.comp hf.map_fst).comp isPolyTime_swap

private theorem polyValidEnds : IsPolyTime validEnds :=
  ExtractEnds.polyExtractEnds.comp polyUndelimitIsSome

private theorem polyNormEnds : IsPolyTime normEnds :=
  polyAppend
    (((ExtractEnds.polyExtractEnds.comp (polyField true false)).comp polyNormList).comp polyDelimit)
    ((ExtractEnds.polyExtractEnds.comp (polyField false true)).comp polyNormList)

private theorem polyVerify : IsPolyTime verify := by
  have hEmpty : IsPolyTime (fun q : List Bool × List Bool => emptyYes q.1) :=
    isPolyTime_fst.comp polyEmptyYes
  have h1 : IsPolyTime (fun q : List Bool × List Bool => valid4 q.1) :=
    isPolyTime_fst.comp polyValid4
  have h2 : IsPolyTime (fun q : List Bool × List Bool => !(jobsOf q.1).isEmpty) :=
    isPolyTime_fst.comp ((polyJobsOf.comp polyIsEmpty).comp polyNot)
  have h3 : IsPolyTime (fun q : List Bool × List Bool => allUnitJobs (jobsOf q.1)) :=
    isPolyTime_fst.comp (polyJobsOf.comp polyAllUnitJobs)
  have h4 : IsPolyTime (fun q : List Bool × List Bool => check (dropArcs q.1) q.2) :=
    polyDropArcs.map_fst.comp isPolyTime_check
  have h5 : IsPolyTime (fun q : List Bool × List Bool => validEnds q.2) :=
    (isPolyTime_swap.comp isPolyTime_fst).comp polyValidEnds
  have h6 : IsPolyTime (fun q : List Bool × List Bool =>
      ArcVerify.arcVerify (arcsOf q.1) (normEnds q.2)) :=
    (polyArcsOf.map_fst.comp (polyMapSnd polyNormEnds)).comp ArcVerify.polyArcVerify
  exact polyOrPair hEmpty
    (polyCombinePair (polyCombinePair (polyCombinePair (polyCombinePair (polyCombinePair h1 h2) h3)
      h4) h5) h6)

private theorem decode_pair_delimit {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (p r : List Bool) :
    bitDecode (α := α × β) (delimit p ++ r) =
      (bitDecode (α := α) p).bind fun a => (bitDecode (α := β) r).map fun b => (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (b, s) => match bitDecode (α := α) b, bitDecode (α := β) s with
      | some a, some c => some (a, c) | _, _ => none) = _
  rw [undelimit_delimit]
  dsimp only
  cases bitDecode (α := α) p <;> cases bitDecode (α := β) r <;> rfl

private theorem decode_instance_four (M P_raw A_raw K_raw : List Bool) :
    bitDecode (α := UnitFlowShopPrecedenceMakespanInstance)
        (delimit M ++ delimit P_raw ++ delimit A_raw ++ K_raw) =
      (bitDecode (α := List (List ℕ)) P_raw).bind fun P =>
        (bitDecode (α := List (ℕ × ℕ)) A_raw).map fun A =>
          (decodeNat M, P, A, decodeNat K_raw) := by
  rw [List.append_assoc, List.append_assoc, decode_pair_delimit]
  change (some (decodeNat M)).bind _ = _
  simp only [Option.bind_some]
  rw [decode_pair_delimit]
  cases hP : bitDecode (α := List (List ℕ)) P_raw with
  | none => rfl
  | some P =>
    simp only [Option.bind_some]
    rw [decode_pair_delimit]
    cases hA : bitDecode (α := List (ℕ × ℕ)) A_raw with
    | none => rfl
    | some A =>
      have hK : bitDecode (α := ℕ) K_raw = some (decodeNat K_raw) := rfl
      simp only [hK, Option.bind_some, Option.map_some]

private theorem decode_fs_three (M P_raw K_raw : List Bool) :
    bitDecode (α := FlowShopSchedulingInstance) (delimit M ++ delimit P_raw ++ K_raw) =
      (bitDecode (α := List (List ℕ)) P_raw).map fun P =>
        (decodeNat M, P, decodeNat K_raw) := by
  rw [List.append_assoc, decode_pair_delimit]
  change (some (decodeNat M)).bind _ = _
  simp only [Option.bind_some]
  rw [decode_pair_delimit]
  cases bitDecode (α := List (List ℕ)) P_raw with
  | none => rfl
  | some P =>
    change ((some (decodeNat K_raw)).map fun k => (P, k)).map _ = _
    rfl

private theorem decode_instance_none_of_not_valid4 {x : List Bool} (hv : valid4 x = false) :
    bitDecode (α := UnitFlowShopPrecedenceMakespanInstance) x = none := by
  by_contra h
  obtain ⟨⟨m, P, A, K⟩, hd⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨M, r1, rfl, -, hr1⟩ := decoded_pair_parts hd
  obtain ⟨P_raw, r2, rfl, -, hr2⟩ := decoded_pair_parts hr1
  obtain ⟨A_raw, K_raw, rfl, -, -⟩ := decoded_pair_parts hr2
  have hv' : valid4 (delimit M ++ (delimit P_raw ++ (delimit A_raw ++ K_raw))) = true := by
    have := (valid4_iff (delimit M ++ delimit P_raw ++ delimit A_raw ++ K_raw)).mpr
      ⟨M, P_raw, A_raw, K_raw, rfl⟩
    simpa [List.append_assoc] using this
  rw [hv'] at hv
  cases hv

private theorem normEnds_of_decode {w : List Bool} {sched : List (List ℕ)}
    (hw : bitDecode (α := List (List ℕ)) w = some sched)
    (hne : ∀ row ∈ sched, row ≠ []) :
    validEnds w = true ∧
      normEnds w = delimit (bitEncode (sched.map (·.getLastD 0))) ++
        bitEncode (sched.map (·.headD 0)) := by
  obtain ⟨ls, bsL, fs, bsF, hex, hls, hmL, hfs, hmF⟩ := ExtractEnds.extractEndsAux_of_decode hw hne
  have heq : ExtractEnds.extractEnds w = delimit ls ++ fs := by
    simp [ExtractEnds.extractEnds, hex]
  refine ⟨by simp [validEnds, heq], ?_⟩
  rw [normEnds, heq, field_delimit, field_delimit]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append,
    hls, hfs, normList_frames, hmL, hmF]

private def scheduleRows (m n : ℕ) (σ : Fin m → Fin n → ℕ) : List (List ℕ) :=
  List.ofFn fun j => List.ofFn fun k => σ k j

private theorem scheduleRows_getD (m n : ℕ) (σ : Fin m → Fin n → ℕ) (k : Fin m) (j : Fin n) :
    ((scheduleRows m n σ).getD j []).getD k 0 = σ k j := by
  simp [scheduleRows, k.isLt, j.isLt]

private theorem rows_encode_length_le (rows : List (List ℕ)) (m s : ℕ)
    (hrows : ∀ row ∈ rows, row.length = m)
    (h : ∀ row ∈ rows, ∀ t ∈ row, t.size ≤ s) :
    (bitEncode rows).length ≤ rows.length * (2 * (m * (2 * s + 1)) + 1) := by
  induction rows with
  | nil => change 0 ≤ 0 * _; simp
  | cons row rows ih =>
    have hr := list_nat_encode_length_le row s (h row (by simp))
    rw [hrows row (by simp)] at hr
    have ht := ih (fun r hr => hrows r (by simp [hr])) (fun r hr => h r (by simp [hr]))
    change (delimit (bitEncode row) ++ bitEncode rows).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem rows_encode_length_lower (rows : List (List ℕ)) (m : ℕ)
    (h : ∀ row ∈ rows, row.length = m) :
    rows.length * (2 * m + 1) ≤ (bitEncode rows).length := by
  induction rows with
  | nil => change 0 * _ ≤ 0; simp
  | cons row rows ih =>
    have hr : m ≤ (bitEncode row).length := by
      rw [← h row (by simp)]
      exact decoded_list_length_le (bitDecode_bitEncode row)
    have ht := ih (fun r hr => h r (by simp [hr]))
    change (rows.length + 1) * (2 * m + 1) ≤
      (delimit (bitEncode row) ++ bitEncode rows).length
    simp only [List.length_append, length_delimit, Nat.add_mul, Nat.one_mul]
    omega

private theorem decoded_rows_encode_length_le {x : List Bool} {rows : List (List ℕ)}
    (h : bitDecode x = some rows) : (bitEncode rows).length ≤ 3 * x.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = _ at h
  obtain ⟨blocks, hb, hr⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  clear h hb
  induction blocks generalizing rows with
  | nil =>
    have he : rows = [] := by simpa using hr.symm
    subst rows
    change 0 ≤ 3 * 0
    simp
  | cons p blocks ih =>
    cases hp : bitDecode (α := List ℕ) p with
    | none => simp [List.mapM_cons, hp] at hr
    | some row =>
      cases ht : blocks.mapM (bitDecode (α := List ℕ)) with
      | none => simp [List.mapM_cons, hp, ht] at hr
      | some tail =>
        have he : row :: tail = rows := by simpa [List.mapM_cons, hp, ht] using hr
        subst rows
        have h1 := decoded_list_nat_encode_length_le hp
        have h2 := ih ht
        change (delimit (bitEncode row) ++ bitEncode tail).length ≤ _
        simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
        omega

private theorem scheduleRows_poly_bound {x : List Bool} {M P_raw A_raw K_raw : List Bool}
    {m K : ℕ} {P : List (List ℕ)}
    (hx : x = delimit M ++ delimit P_raw ++ delimit A_raw ++ K_raw)
    (hP : bitDecode (α := List (List ℕ)) P_raw = some P)
    (hK : decodeNat K_raw = K)
    (hunit : UnitJobs m P)
    (σ : Fin m → Fin P.length → ℕ)
    (hσ : ∀ k j, σ k j + 1 ≤ K) :
    (bitEncode (scheduleRows m P.length σ)).length ≤ 3 * x.length * (2 * x.length + 1) := by
  have hlen : (scheduleRows m P.length σ).length = P.length := List.length_ofFn
  have h1 : (bitEncode (scheduleRows m P.length σ)).length ≤
      P.length * (2 * (m * (2 * K.size + 1)) + 1) := by
    have h0 := rows_encode_length_le (scheduleRows m P.length σ) m K.size
      (fun row hr => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
        exact List.length_ofFn)
      (fun row hr t ht => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
        apply Nat.size_le_size
        have := hσ k j
        omega)
    rwa [hlen] at h0
  have hc : 2 * (m * (2 * K.size + 1)) + 1 ≤ (2 * m + 1) * (2 * K.size + 1) := by
    ring_nf
    omega
  have hr := rows_encode_length_lower P m (fun job hj => (hunit job hj).1)
  have hPenc : (bitEncode P).length ≤ 3 * x.length := by
    have := decoded_rows_encode_length_le hP
    rw [hx]
    simp only [List.length_append, length_delimit]
    omega
  have hKs : K.size ≤ x.length := by
    have hs := length_normalizeNat_le K_raw
    rw [normalizeNat_eq_encode_decode, hK, BinaryNatEncoding.length_encodeNat] at hs
    rw [hx]
    simp only [List.length_append, length_delimit]
    omega
  calc (bitEncode (scheduleRows m P.length σ)).length
      ≤ P.length * (2 * (m * (2 * K.size + 1)) + 1) := h1
    _ ≤ P.length * ((2 * m + 1) * (2 * K.size + 1)) := Nat.mul_le_mul_left _ hc
    _ = (P.length * (2 * m + 1)) * (2 * K.size + 1) := (Nat.mul_assoc _ _ _).symm
    _ ≤ (bitEncode P).length * (2 * K.size + 1) := Nat.mul_le_mul_right _ hr
    _ ≤ (3 * x.length) * (2 * x.length + 1) := Nat.mul_le_mul hPenc (by omega)

private theorem getD_mem {α : Type} {l : List α} {i : ℕ} {d : α} (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

private theorem verifies (x : List Bool) :
    unitFlowShopPrecedenceMakespanDec x = true ↔
      ∃ w : List Bool, w.length ≤ 3 * x.length * (2 * x.length + 1) ∧ verify (x, w) = true := by
  classical
  by_cases hv : valid4 x = true
  · obtain ⟨M, P_raw, A_raw, K_raw, rfl⟩ := (valid4_iff x).mp hv
    obtain ⟨hfM, hfP, hfA, hfK, hfDrop, hvf⟩ := fields_of_four M P_raw A_raw K_raw
    constructor
    · intro hdec
      unfold unitFlowShopPrecedenceMakespanDec at hdec
      rw [decode_instance_four] at hdec
      cases hP : bitDecode (α := List (List ℕ)) P_raw with
      | none => simp [hP] at hdec
      | some P =>
        cases hA : bitDecode (α := List (ℕ × ℕ)) A_raw with
        | none => simp [hP, hA] at hdec
        | some A =>
          simp only [hP, hA, Option.bind_some, Option.map_some, decide_eq_true_eq] at hdec
          obtain ⟨⟨hm, hunit, hA_bnd, _⟩, ⟨σ, hsched, hK⟩⟩ := hdec
          dsimp only at hm hunit hA_bnd σ hsched hK
          by_cases hPemp : P = []
          · subst hPemp
            have hPnil : P_raw = [] := (decode_list_eq_nil_iff P_raw).mp hP
            have hAnil : A = [] := by
              cases A with
              | nil => rfl
              | cons a _ => exact absurd (hA_bnd a (by simp)).1 (by simp)
            subst hAnil
            have hAraw : A_raw = [] := (decode_list_eq_nil_iff A_raw).mp hA
            have hMne : M ≠ [] := (decodeNat_pos_iff M).mp hm
            refine ⟨[], Nat.zero_le _, ?_⟩
            rw [verify, emptyYes, hvf, hfM, hfP, hfA, hPnil, hAraw]
            simp [hMne]
          · have hPne : P_raw ≠ [] := by
              intro h
              have := (decode_list_eq_nil_iff (α := List ℕ) P_raw).mpr h
              rw [hP] at this
              exact hPemp (Option.some.inj this)
            have hPpos : 0 < P.length := List.length_pos_of_ne_nil hPemp
            have hKpos : 0 < decodeNat K_raw := by
              have := hK ⟨0, hm⟩ ⟨0, hPpos⟩
              omega
            let s := scheduleRows (decodeNat M) P.length σ
            let w := bitEncode s
            have hsl_len : s.length = P.length := List.length_ofFn
            have hsrow_len : ∀ j (hj : j < P.length), (s.getD j []).length = decodeNat M := by
              intro j hj
              rw [List.getD_eq_getElem _ _ (by omega)]
              simp [s, scheduleRows]
            refine ⟨w, scheduleRows_poly_bound rfl hP rfl hunit σ hK, ?_⟩
            have hcheck : check (dropArcs (delimit M ++ delimit P_raw ++ delimit A_raw ++ K_raw))
                w = true := by
              rw [hfDrop, check_iff]
              have hdecFS : bitDecode (α := FlowShopSchedulingInstance)
                  (delimit M ++ delimit P_raw ++ K_raw) =
                  some (decodeNat M, P, decodeNat K_raw) := by
                rw [decode_fs_three, hP]
                rfl
              refine ⟨decodeNat M, P, decodeNat K_raw, s, hdecFS, bitDecode_bitEncode s, hm,
                hKpos, ?_⟩
              rw [outerD_iff]
              refine ⟨hsl_len, ?_, ?_⟩
              · intro j hj
                rw [localD_iff]
                have hjl : (P.getD j []).length = decodeNat M := (hunit _ (getD_mem hj)).1
                have hjp : ∀ p < decodeNat M, (P.getD j []).getD p 0 = 1 := fun p hp =>
                  (hunit _ (getD_mem hj)).2 _ (getD_mem (by omega))
                refine ⟨hjl, hsrow_len j hj, ?_, ?_, fun _ h => by cases h⟩
                · intro p hp
                  rw [hjp p hp, scheduleRows_getD _ _ σ ⟨p, hp⟩ ⟨j, hj⟩]
                  exact hK ⟨p, hp⟩ ⟨j, hj⟩
                · intro p hp
                  rw [hjp p (by omega), scheduleRows_getD _ _ σ ⟨p, by omega⟩ ⟨j, hj⟩,
                    scheduleRows_getD _ _ σ ⟨p + 1, hp⟩ ⟨j, hj⟩]
                  exact hsched.2.1 ⟨p, by omega⟩ hp ⟨j, hj⟩
              · intro j k hjk hk
                rw [pairD_iff]
                have hjlt : j < P.length := by omega
                have hjl : (P.getD j []).length = decodeNat M := (hunit _ (getD_mem hjlt)).1
                have hkl : (P.getD k []).length = decodeNat M := (hunit _ (getD_mem hk)).1
                have hsjl := hsrow_len j hjlt
                have hskl := hsrow_len k hk
                refine ⟨by omega, by omega, by omega, ?_⟩
                intro p hp
                rw [hjl] at hp
                have hjp : (P.getD j []).getD p 0 = 1 :=
                  (hunit _ (getD_mem hjlt)).2 _ (getD_mem (by omega))
                have hkp : (P.getD k []).getD p 0 = 1 :=
                  (hunit _ (getD_mem hk)).2 _ (getD_mem (by omega))
                rw [hjp, hkp, scheduleRows_getD _ _ σ ⟨p, hp⟩ ⟨j, hjlt⟩,
                  scheduleRows_getD _ _ σ ⟨p, hp⟩ ⟨k, hk⟩]
                have hne_val : σ ⟨p, hp⟩ ⟨j, hjlt⟩ ≠ σ ⟨p, hp⟩ ⟨k, hk⟩ := fun he => by
                  have := congrArg Fin.val (hsched.1 ⟨p, hp⟩ he)
                  simp at this
                  omega
                omega
            have hne_rows : ∀ row ∈ s, row ≠ [] := by
              intro row hr
              obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
              intro he
              have := congrArg List.length he
              simp at this
              omega
            obtain ⟨hve, hne_norm⟩ := normEnds_of_decode (bitDecode_bitEncode s) hne_rows
            have harc : ArcVerify.arcVerify A_raw (normEnds w) = true := by
              rw [hne_norm, ArcVerify.arcVerify_canonical]
              refine ⟨A, hA, ?_⟩
              intro a ha
              obtain ⟨ha1, ha2⟩ := hA_bnd a ha
              refine ⟨by simp [hsl_len, ha1], by simp [hsl_len, ha2], ?_⟩
              have hlast : (s.map (·.getLastD 0)).getD a.1 0 =
                  σ ⟨decodeNat M - 1, by omega⟩ ⟨a.1, ha1⟩ := by
                rw [List.getD_eq_getElem _ _ (by simp [hsl_len, ha1]), List.getElem_map]
                have hrow_ne : s[a.1]'(by omega) ≠ [] := hne_rows _ (List.getElem_mem _)
                rw [getLastD_of_ne_nil _ hrow_ne, List.getLast_eq_getElem]
                simp [s, scheduleRows]
              have hfirst : (s.map (·.headD 0)).getD a.2 0 =
                  σ ⟨0, hm⟩ ⟨a.2, ha2⟩ := by
                rw [List.getD_eq_getElem _ _ (by simp [hsl_len, ha2]), List.getElem_map]
                have hrow_ne : s[a.2]'(by omega) ≠ [] := hne_rows _ (List.getElem_mem _)
                rw [headD_of_ne_nil _ hrow_ne, List.head_eq_getElem]
                simp [s, scheduleRows]
              rw [hlast, hfirst]
              exact (prec_iff_last_lt_first hm hsched.2.1 ⟨a.1, ha1⟩ ⟨a.2, ha2⟩).mp
                (hsched.2.2 ⟨a.1, ha1⟩ ⟨a.2, ha2⟩ ha)
            have hunits : allUnitJobs P_raw = true :=
              (allUnitJobs_iff_of_decode hP).mpr (fun job hj => (hunit job hj).2)
            rw [verify, hvf, hfP, hfA, hunits, hcheck, hve, harc]
            simp [hPne]
    · rintro ⟨w, -, hverify⟩
      simp only [verify, Bool.or_eq_true] at hverify
      rcases hverify with hEmp | hMain
      · obtain ⟨M', K', hM', heq⟩ := (emptyYes_iff _).mp hEmp
        have hM_eq : M = M' := by
          have := (fields_of_four M' [] [] K').1
          rw [← heq, hfM] at this
          exact this
        have hP_eq : P_raw = [] := by
          have := (fields_of_four M' [] [] K').2.1
          rw [← heq, hfP] at this
          exact this
        have hA_eq : A_raw = [] := by
          have := (fields_of_four M' [] [] K').2.2.1
          rw [← heq, hfA] at this
          exact this
        subst hM_eq hP_eq hA_eq
        unfold unitFlowShopPrecedenceMakespanDec
        rw [decode_instance_four]
        change decide (WellFormed (decodeNat M, [], [], decodeNat K_raw) ∧
          UnitFlowShopPrecedenceMakespanFeasible (decodeNat M, [], [], decodeNat K_raw)) = true
        rw [decide_eq_true_eq]
        refine ⟨⟨(decodeNat_pos_iff M).mpr hM', fun _ h => by simp at h,
          fun _ h => by simp at h, fun j => Fin.elim0 j⟩,
          ⟨fun _ j => Fin.elim0 j, ⟨fun _ j => Fin.elim0 j, fun _ _ j => Fin.elim0 j,
            fun i => Fin.elim0 i⟩, fun _ j => Fin.elim0 j⟩⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hMain
        obtain ⟨⟨⟨⟨⟨-, -⟩, hunits⟩, hcheck⟩, -⟩, harc⟩ := hMain
        rw [hfP] at hunits
        rw [hfDrop, check_iff] at hcheck
        obtain ⟨m, P, K, sched, hdecFS, hdecW, hm, _, ho⟩ := hcheck
        rw [decode_fs_three] at hdecFS
        obtain ⟨P', hP, hEq⟩ := Option.map_eq_some_iff.mp hdecFS
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hEq
        rw [outerD_iff] at ho
        obtain ⟨hlen, hloc, hpair⟩ := ho
        have hloc' := fun j hj => (localD_iff (decodeNat K_raw) none _ _ (decodeNat M)).mp
          (hloc j hj)
        have hunit_ones := (allUnitJobs_iff_of_decode hP).mp hunits
        have hunit : UnitJobs (decodeNat M) P := by
          intro job hj
          obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hj
          have hl := (hloc' j hj').1
          rw [List.getD_eq_getElem _ _ hj'] at hl
          exact ⟨hl, hunit_ones _ (List.getElem_mem hj')⟩
        have hne_rows : ∀ row ∈ sched, row ≠ [] := by
          intro row hr
          obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hr
          have hl := (hloc' j (by omega)).2.1
          rw [List.getD_eq_getElem _ _ hj'] at hl
          intro he
          rw [he] at hl
          simp at hl
          omega
        obtain ⟨-, hne_norm⟩ := normEnds_of_decode hdecW hne_rows
        rw [hfA, hne_norm, ArcVerify.arcVerify_canonical] at harc
        obtain ⟨A, hA, hA_ok⟩ := harc
        let σ : Fin (decodeNat M) → Fin P.length → ℕ := fun k j => (sched.getD j []).getD k 0
        have hchain : ∀ (k : Fin (decodeNat M)) (hk : k.1 + 1 < decodeNat M) (j : Fin P.length),
            σ k j + 1 ≤ σ ⟨k.1 + 1, hk⟩ j := by
          intro k hk j
          have h1 := (hloc' j j.isLt).2.2.2.1 k.1 hk
          have hjp : (P.getD j []).getD k 0 = 1 :=
            (hunit _ (getD_mem j.isLt)).2 _
              (getD_mem (by rw [(hunit _ (getD_mem j.isLt)).1]; exact k.isLt))
          rw [hjp] at h1
          exact h1
        have hdead : ∀ k j, σ k j + 1 ≤ decodeNat K_raw := by
          intro k j
          have h1 := (hloc' j j.isLt).2.2.1 k.1 k.isLt
          have hjp : (P.getD j []).getD k 0 = 1 :=
            (hunit _ (getD_mem j.isLt)).2 _
              (getD_mem (by rw [(hunit _ (getD_mem j.isLt)).1]; exact k.isLt))
          rw [hjp] at h1
          exact h1
        have hinj : ∀ k, Function.Injective (σ k) := by
          intro k j₁ j₂ heq
          by_contra hne
          have hne' : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
          · have hp := (pairD_iff _ _ _ _).mp (hpair j₁ j₂ hlt j₂.isLt)
            have h1 := hp.2.2.2 k.1 (by rw [(hunit _ (getD_mem j₁.isLt)).1]; exact k.isLt)
            have hj1 : (P.getD j₁ []).getD k 0 = 1 :=
              (hunit _ (getD_mem j₁.isLt)).2 _
                (getD_mem (by rw [(hunit _ (getD_mem j₁.isLt)).1]; exact k.isLt))
            have hj2 : (P.getD j₂ []).getD k 0 = 1 :=
              (hunit _ (getD_mem j₂.isLt)).2 _
                (getD_mem (by rw [(hunit _ (getD_mem j₂.isLt)).1]; exact k.isLt))
            simp only [hj1, hj2] at h1
            change (sched.getD j₁ []).getD k 0 = (sched.getD j₂ []).getD k 0 at heq
            omega
          · have hp := (pairD_iff _ _ _ _).mp (hpair j₂ j₁ hgt j₁.isLt)
            have h1 := hp.2.2.2 k.1 (by rw [(hunit _ (getD_mem j₂.isLt)).1]; exact k.isLt)
            have hj1 : (P.getD j₁ []).getD k 0 = 1 :=
              (hunit _ (getD_mem j₁.isLt)).2 _
                (getD_mem (by rw [(hunit _ (getD_mem j₁.isLt)).1]; exact k.isLt))
            have hj2 : (P.getD j₂ []).getD k 0 = 1 :=
              (hunit _ (getD_mem j₂.isLt)).2 _
                (getD_mem (by rw [(hunit _ (getD_mem j₂.isLt)).1]; exact k.isLt))
            simp only [hj1, hj2] at h1
            change (sched.getD j₁ []).getD k 0 = (sched.getD j₂ []).getD k 0 at heq
            omega
        have hprec : ∀ i j : Fin P.length, Prec A i j → ∀ k k', σ k i + 1 ≤ σ k' j := by
          intro i j hij
          rw [prec_iff_last_lt_first hm hchain i j]
          obtain ⟨hi, hj, hlt⟩ := hA_ok (i.1, j.1) hij
          have hlast : (sched.map (·.getLastD 0)).getD i.1 0 =
              σ ⟨decodeNat M - 1, by omega⟩ i := by
            rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
            have hrow_ne : sched[i.1]'(by simpa using hi) ≠ [] :=
              hne_rows _ (List.getElem_mem _)
            have hrow_len : (sched[i.1]'(by simpa using hi)).length = decodeNat M := by
              have := (hloc' i.1 i.isLt).2.1
              rwa [List.getD_eq_getElem _ _ (by omega)] at this
            rw [getLastD_of_ne_nil _ hrow_ne, List.getLast_eq_getElem]
            simp only [σ, List.getD_eq_getElem _ _ (show i.1 < sched.length by omega)]
            rw [List.getD_eq_getElem _ _ (by omega)]
            congr 1
            omega
          have hfirst : (sched.map (·.headD 0)).getD j.1 0 = σ ⟨0, hm⟩ j := by
            rw [List.getD_eq_getElem _ _ hj, List.getElem_map]
            have hrow_ne : sched[j.1]'(by simpa using hj) ≠ [] :=
              hne_rows _ (List.getElem_mem _)
            have hrow_len : (sched[j.1]'(by simpa using hj)).length = decodeNat M := by
              have := (hloc' j.1 j.isLt).2.1
              rwa [List.getD_eq_getElem _ _ (by omega)] at this
            rw [headD_of_ne_nil _ hrow_ne, List.head_eq_getElem]
            simp only [σ, List.getD_eq_getElem _ _ (show j.1 < sched.length by omega)]
            rw [List.getD_eq_getElem _ _ (by omega)]
          rw [← hlast, ← hfirst]
          exact hlt
        have hsched : IsSchedule (decodeNat M) P.length A σ := ⟨hinj, hchain, hprec⟩
        have hA_bnd : ∀ a ∈ A, a.1 < P.length ∧ a.2 < P.length := by
          intro a ha
          obtain ⟨h1, h2, -⟩ := hA_ok a ha
          simp only [List.length_map, hlen] at h1 h2
          exact ⟨h1, h2⟩
        unfold unitFlowShopPrecedenceMakespanDec
        rw [decode_instance_four, hP, hA]
        simp only [Option.bind_some, Option.map_some, decide_eq_true_eq]
        exact ⟨⟨hm, hunit, hA_bnd, prec_acyclic_of_schedule hm hsched⟩, ⟨σ, hsched, hdead⟩⟩
  · have hvf : valid4 x = false := Bool.eq_false_iff.mpr hv
    have hd := decode_instance_none_of_not_valid4 hvf
    have hEmp : emptyYes x = false := by
      simp [emptyYes, hvf]
    simp [unitFlowShopPrecedenceMakespanDec, hd, verify, hEmp, hvf]

/-- **FLOW SHOP F|p_ij=1;prec|Cmax belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem unitFlowShopPrecedenceMakespan_mem_NP :
    unitFlowShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 3 * Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1),
    verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_one]
  exact verifies x

end Membership

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
