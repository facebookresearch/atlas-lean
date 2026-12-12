/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationPatternShape
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationSupportList
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Eligibility of a valid complete permutation pattern -/

namespace Cslib.Complexity.PermutationPatternEligibility

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Equiv Equiv.Perm Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch
open PermutationOrbitMinimum (table unary)
open PermutationPatternShape.Wiring
open PermutationSupportList (supportValues)

/- The threshold test is exactly the parent's orbit-based shape specification. -/
theorem shape_eq_spec {k : ℕ} (a : Perm (Fin k)) (b : Bool) :
    PermutationPatternShape.shapeCheck b a = shapeCheck b a := by
  cases b
  · rfl
  · apply Bool.eq_iff_iff.mpr
    exact (PermutationPatternShape.shapeCheck_block a).trans (hasOneOrbit_iff _).symm

/- Exact complete-pattern predicate: all labels moved, within the radius, and correct shape. -/
noncomputable def eligible {k : ℕ} (block : Bool) (a : Perm (Fin k)) (rad : ℕ) : Bool :=
  ((List.finRange k).all fun i => decide (a i ≠ i)) &&
    decide (executableMoveCount a ≤ rad) && shapeCheck block a

/- A support list has no more than one entry per slot. -/
theorem support_length_le {k : ℕ} (a : Perm (Fin k)) : (supportValues a).length ≤ k := by
  unfold supportValues
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

/- The exact all-moved flag can be tested by comparing the support's unary length to `k`. -/
theorem all_moved_eq {k : ℕ} (a : Perm (Fin k)) :
    ((List.finRange k).all fun i => decide (a i ≠ i)) = decide (k ≤ (supportValues a).length) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, decide_eq_true_eq]
  have he : (supportValues a).length = k ↔
      ∀ i ∈ List.finRange k, decide (a i ≠ i) = true := by
    have h := List.length_filter_eq_length_iff
      (p := fun i : Fin k => decide (a i ≠ i)) (l := List.finRange k)
    simpa only [supportValues, List.length_map, List.length_finRange] using h
  exact he.symm.trans ⟨fun h => h.ge, fun h => Nat.le_antisymm (support_length_le a) h⟩

private theorem support_bits_le {k : ℕ} (a : Perm (Fin k)) :
    (bitEncode (supportValues a)).length ≤ k * (2 * k + 1) := by
  let xs := (List.finRange k).filter fun i => decide (a i ≠ i)
  have hs : xs.length ≤ k := (List.length_filter_le _ _).trans_eq List.length_finRange
  exact (PermutationTableCompose.encodeRow_length_le xs).trans (Nat.mul_le_mul_right _ hs)

/- Input wires and the intermediate support count and move count. -/
inductive Wire | row | degree | radius | support | supportCount | moves
  deriving DecidableEq

instance : Fintype Wire := Fintype.ofList [.row, .degree, .radius, .support, .supportCount, .moves]
  (by intro j; cases j <;> decide)

/- Separate scratch for support, counting, comparison, and the optional block check. -/
inductive K | wire (j : Wire) | support (j : PermutationSupportList.K) | card (j : ListCount.K)
  | count (j : PermutationMoveCount.K) | cmp (radius : Bool) (j : UnaryBoundCheck.K)
  | shape (j : PermutationPatternShape.K)
  deriving DecidableEq, Fintype

/- Program phases and return labels. -/
inductive Lab | support (l : PermutationSupportList.Lab) | card (l : ListCount.Lab)
  | count (l : PermutationMoveCount.Lab) | cmp (radius : Bool) (l : UnaryBoundCheck.Lab)
  | shape (l : PermutationPatternShape.Lab) | clean (answer : Bool) | done (answer : Bool) | bad
  deriving DecidableEq, Fintype

def supportEmb : SEmb (fun _ : PermutationSupportList.K => Bool) (fun _ : K => Bool) :=
  let e := base K.support (fun _ _ => K.support.inj)
  let a := rekey e .source (.wire .row) (by intro; simp [e, base])
  let b := rekey a .degree (.wire .degree) (apart (by intro; simp [e, base]) (by decide))
  rekey b .output (.wire .support)
    (apart (apart (by intro; simp [e, base]) (by decide)) (by decide))

def cardEmb : SEmb (fun _ : ListCount.K => Bool) (fun _ : K => Bool) :=
  let e := base K.card (fun _ _ => K.card.inj)
  let a := rekey e .input (.wire .support) (by intro; simp [e, base])
  rekey a .count (.wire .supportCount) (apart (by intro; simp [e, base]) (by decide))

def countEmb : SEmb (fun _ : PermutationMoveCount.K => Bool) (fun _ : K => Bool) :=
  let e := base K.count (fun _ _ => K.count.inj)
  let a := rekey e PermutationMoveCount.degree (.wire .degree) (by intro; simp [e, base])
  let b := rekey a (.orbit (.lookup .table)) (.wire .row)
    (apart (by intro; simp [e, base]) (by decide))
  rekey b .output (.wire .moves) (apart (apart (by intro; simp [e, base]) (by decide)) (by decide))

def cmpLeft (rad : Bool) : Wire := if rad then .moves else .degree
def cmpRight (rad : Bool) : Wire := if rad then .radius else .supportCount

def cmpEmb (rad : Bool) : SEmb (fun _ : UnaryBoundCheck.K => Bool) (fun _ : K => Bool) :=
  let e := base (K.cmp rad) (fun _ _ h => (K.cmp.inj h).2)
  let a := rekey e .left (.wire (cmpLeft rad)) (by intro; simp [e, base])
  rekey a .right (.wire (cmpRight rad))
    (apart (by intro; simp [e, base]) (by cases rad <;> decide))

def shapeEmb : SEmb (fun _ : PermutationPatternShape.K => Bool) (fun _ : K => Bool) :=
  let e := base K.shape (fun _ _ => K.shape.inj)
  let a := rekey e (.wire .row) (.wire .row) (by intro; simp [e, base])
  rekey a (.wire .degree) (.wire .degree) (apart (by intro; simp [e, base]) (by decide))

def supportLabel : PermutationSupportList.Lab → Lab
  | .done => .card .loop
  | .bad => .bad
  | l => .support l

def cardLabel : ListCount.Lab → Lab
  | .good => .cmp false .copyL
  | .bad => .bad
  | l => .card l

def countLabel : PermutationMoveCount.Lab → Lab
  | .done => .cmp true .copyL
  | l => .count l

def afterCmp (block radius ok : Bool) : Lab :=
  if !ok then .clean false else if !radius then .count .init else
    if block then .shape .start else .clean true

def cmpLabel (block radius : Bool) : UnaryBoundCheck.Lab → Lab
  | .done b => afterCmp block radius b
  | l => .cmp radius l

def shapeLabel : PermutationPatternShape.Lab → Lab
  | .done b => .clean b
  | .bad => .bad
  | l => .shape l

/- Both unary tests use preserved words, and the block-only shape check is short-circuited. -/
def prog (block : Bool) : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .support l => mapS supportEmb supportLabel (PermutationSupportList.prog l)
  | .card l => mapS cardEmb cardLabel (ListCount.prog l)
  | .count l => mapS countEmb countLabel (PermutationMoveCount.prog l)
  | .cmp r l => mapS (cmpEmb r) (cmpLabel block r) (UnaryBoundCheck.prog l)
  | .shape l => mapS shapeEmb shapeLabel (PermutationPatternShape.prog l)
  | .clean b => cleanS [.wire .supportCount, .wire .moves] (.clean b) (.done b)
  | .done _ | .bad => .halt

private theorem embSupport (b : Bool) :
    Embeds supportEmb supportLabel PermutationSupportList.prog (prog b) := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | copy | restore | loop | split | cmp | clear | copyIndex | backIndex | emit | inc | incBack
    | clearIndex | flush => exact .inl rfl

private theorem embCard (b : Bool) : Embeds cardEmb cardLabel ListCount.prog (prog b) := by
  intro l
  cases l with
  | good | bad => exact .inr rfl
  | loop | block | bump | clear => exact .inl rfl

private theorem embCount (b : Bool) :
    Embeds countEmb countLabel PermutationMoveCount.prog (prog b) := by
  intro l
  cases l with
  | done => exact .inr rfl
  | init | restore | loop | orbit | bump | inc | incBack | clearKey => exact .inl rfl

private theorem embCmp (b r : Bool) :
    Embeds (cmpEmb r) (cmpLabel b r) UnaryBoundCheck.prog (prog b) := by
  intro l
  cases l with
  | done b => exact .inr rfl
  | copyL | backL | copyR | backR | compare | inspect | clean => exact .inl rfl

private theorem embShape (b : Bool) :
    Embeds shapeEmb shapeLabel PermutationPatternShape.prog (prog b) := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | start | rot | comp | count | bump | cmp | clean => exact .inl rfl

abbrev Bank := Wire → List Bool

def st (w : Bank) : K → List Bool
  | .wire j => w j
  | _ => []

def input (row degree radius : List Bool) : Bank
  | .row => row
  | .degree => degree
  | .radius => radius
  | _ => []

/- Only the original table, degree and radius remain at either boundary. -/
def boundary {k : ℕ} (a : Perm (Fin k)) (r : ℕ) : K → List Bool :=
  st (input (table a) (unary k) (unary r))

private theorem st_put (w : Bank) (j : Wire) (x : List Bool) :
    st (update w j x) = update (st w) (.wire j) x := by
  funext k
  cases k with
  | wire k => by_cases h : k = j <;> simp [st, h, update_of_ne]
  | support | card | count | cmp | shape => simp [st]

private theorem supportAgree {k : ℕ} (a : Perm (Fin k)) (w : Bank)
    (ha : w .row = table a) (hd : w .degree = unary k) :
    Agree supportEmb (PermutationSupportList.boundary a (w .support)) (st w) := by
  intro j
  cases j with
  | source | degree | scan | temp | emission | acc | output =>
    simp [supportEmb, rekey, base, st, ha, hd, PermutationSupportList.boundary,
      PermutationSupportList.st]
  | order t =>
    change [] = (Cslib.Complexity.DensestKSubgraph.Internal.KeepOrder.st [] [] [] [] t).map id
    rw [List.map_id, keep_blank]

private theorem supportRun {k : ℕ} (a : Perm (Fin k)) (w : Bank) (b v : Bool)
    (ha : w .row = table a) (hd : w .degree = unary k) :
    ∃ u, RunLe (prog b) (PermutationSupportList.time k (table a).length)
      ⟨some (.support .copy), v, st w⟩
      ⟨some (.card .loop), u,
        st (update w .support (bitEncode (supportValues a) ++ w .support))⟩ := by
  obtain ⟨u, hr⟩ := PermutationSupportList.run_append a (w .support) v
  let T := update w .support (bitEncode (supportValues a) ++ w .support)
  have ht : Agree supportEmb (PermutationSupportList.boundary a
      (bitEncode (supportValues a) ++ w .support)) (st T) := by
    have h := supportAgree a T (by simp [T, ha]) (by simp [T, hd])
    simpa [T] using h
  have hf : Frame supportEmb (st w) (st T) := by
    rw [st_put]
    exact Frame.update (E := supportEmb) (st w) .output _
  exact ⟨u, ClosestValidityTools.embed_to (embSupport b) hr (supportAgree a w ha hd) ht hf⟩

private theorem cardRun (xs : List Nat) (w : Bank) (b v : Bool) (hs : w .support = bitEncode xs)
    (hc : w .supportCount = []) :
    RunLe (prog b) (4 * (bitEncode xs).length + 1) ⟨some (.card .loop), v, st w⟩
      ⟨some (.cmp false .copyL), false,
        st (update (update w .support []) .supportCount (unary xs.length))⟩ := by
  let T := update (update w .support []) .supportCount (unary xs.length)
  have hr := ListCount.run_some (bitDecode_bitEncode xs) [] v
  simp only [List.append_nil] at hr
  have hw : Agree cardEmb (ListCount.st (bitEncode xs) [] []) (st w) := by
    intro j
    cases j <;> simp [cardEmb, rekey, base, st, hs, hc, ListCount.st]
  have ht : Agree cardEmb (ListCount.st [] [] (unary xs.length)) (st T) := by
    intro j
    cases j <;> simp [T, cardEmb, rekey, base, st, ListCount.st]
  have hf : Frame cardEmb (st w) (st T) := by
    rw [st_put, st_put]
    exact (Frame.update (E := cardEmb) (st w) .input []).trans
      (Frame.update (E := cardEmb) _ .count (unary xs.length))
  exact ClosestValidityTools.embed_to (embCard b) hr hw ht hf

private theorem countAgree {k : ℕ} (a : Perm (Fin k)) (w : Bank)
    (ha : w .row = table a) (hd : w .degree = unary k) :
    Agree countEmb (PermutationMoveCount.boundary a (w .moves)) (st w) := by
  intro j
  cases j with
  | clock | scratch => rfl
  | output => exact (List.map_id _).symm
  | orbit j => cases j with
    | degree => simpa [countEmb, rekey, base, st, PermutationMoveCount.boundary,
        PermutationMoveCount.layout, PermutationOrbitMinimum.layout] using hd
    | lookup t => cases t <;> simp [countEmb, rekey, base, st, ha,
        PermutationMoveCount.boundary, PermutationMoveCount.layout,
        PermutationOrbitMinimum.layout, IndexedLookup.st]
    | clock | temp | cursor => rfl
    | order t =>
      change [] = (Cslib.Complexity.DensestKSubgraph.Internal.KeepOrder.st [] [] [] [] t).map id
      rw [List.map_id, keep_blank]

private theorem countRun {k : ℕ} (a : Perm (Fin k)) (w : Bank) (b v : Bool)
    (ha : w .row = table a) (hd : w .degree = unary k) :
    RunLe (prog b) (PermutationMoveCount.time k (table a).length)
      ⟨some (.count .init), v, st w⟩
      ⟨some (.cmp true .copyL), false, st (update w .moves (unary (moveCount a) ++ w .moves))⟩ := by
  let T := update w .moves (unary (moveCount a) ++ w .moves)
  have ht : Agree countEmb
      (PermutationMoveCount.boundary a (unary (moveCount a) ++ w .moves)) (st T) := by
    have h := countAgree a T (by simp [T, ha]) (by simp [T, hd])
    simpa [T] using h
  have hf : Frame countEmb (st w) (st T) := by
    rw [st_put]
    exact Frame.update (E := countEmb) (st w) .output _
  exact ClosestValidityTools.embed_to (embCount b) (PermutationMoveCount.run_append a _ v)
    (countAgree a w ha hd) ht hf

private theorem cmpRun (w : Bank) (b r : Bool) (l t : ℕ)
    (hl : w (cmpLeft r) = unary l) (ht : w (cmpRight r) = unary t) :
    RunLe (prog b) (UnaryBoundCheck.time l t) ⟨some (.cmp r .copyL), false, st w⟩
      ⟨some (afterCmp b r (decide (l ≤ t))), false, st w⟩ := by
  have h : Agree (cmpEmb r) (UnaryBoundCheck.boundary l t) (st w) := by
    intro j
    cases j <;> simp [cmpEmb, rekey, base, st, hl, ht, UnaryBoundCheck.boundary, UnaryBoundCheck.st]
  exact ClosestValidityTools.embed_to (embCmp b r) (UnaryBoundCheck.run l t false)
    h h (fun _ _ => rfl)

private theorem shape_boundary {k : ℕ} (a : Perm (Fin k)) (j : PermutationPatternShape.Wire) :
    PermutationPatternShape.boundary a (.wire j) =
      (match j with | .row => table a | .degree => unary k | _ => []) := by cases j <;> rfl

private theorem shapeRun {k : ℕ} (a : Perm (Fin k)) (w : Bank) (b : Bool)
    (ha : w .row = table a) (hd : w .degree = unary k) :
    RunLe (prog b) (PermutationPatternShape.time k (table a).length)
      ⟨some (.shape .start), false, st w⟩
      ⟨some (.clean (shapeCheck true a)), false, st w⟩ := by
  have h : Agree shapeEmb (PermutationPatternShape.boundary a) (st w) := by
    intro j
    cases j with
    | wire j => cases j <;> simp [shapeEmb, rekey, base, st, shape_boundary, ha, hd]
    | rot | comp | count | cmp => rfl
  rw [← shape_eq_spec a true]
  exact PermutationPatternShape.run_embedded (embShape b) a false (st w) h

private theorem cleanup (w : Bank) (k : ℕ) (b ans : Bool)
    (hs : w .support = []) (hc : (w .supportCount).length ≤ k) (hm : (w .moves).length ≤ k) :
    RunLe (prog b) (k + 1) ⟨some (.clean ans), false, st w⟩
      ⟨some (.done ans), false, st (input (w .row) (w .degree) (w .radius))⟩ := by
  have hr := clean_run (M := prog b) (self := .clean ans) (next := .done ans)
    rfl (by decide) k false (st w) (by
      intro j hj
      cases j with
      | wire j => cases j <;> simp_all [st]
      | support | card | count | cmp | shape => simp_all)
  have he : (fun j => if j ∈ [K.wire .supportCount, .wire .moves] then [] else st w j) =
      st (input (w .row) (w .degree) (w .radius)) := by
    funext j
    cases j with
    | wire j => cases j <;> simp [st, input, hs]
    | support | card | count | cmp | shape => rfl
  rwa [he] at hr

/- Uniform polynomial upper bound in physical table size, unary degree, and unary radius. -/
def time (block : Bool) (k bits rad : ℕ) : ℕ :=
  PermutationSupportList.time k bits + PermutationMoveCount.time k bits +
    (if block then PermutationPatternShape.time k bits else 0) +
      4 * (k * (2 * k + 1)) + 13 * k + 4 * rad + 16

/- Complete checked eligibility with all original stacks and the unary radius preserved. -/
theorem run {k : ℕ} (a : Perm (Fin k)) (block : Bool) (rad : ℕ) (v : Bool) :
    RunLe (prog block) (time block k (table a).length rad)
      ⟨some (.support .copy), v, boundary a rad⟩
      ⟨some (.done (eligible block a rad)), false, boundary a rad⟩ := by
  let S := input (table a) (unary k) (unary rad)
  let xs := supportValues a
  let L := update S .support (bitEncode xs)
  let C := update (update L .support []) .supportCount (unary xs.length)
  let T := update C .moves (unary (moveCount a))
  let B := k * (2 * k + 1)
  let shapeBudget := if block then PermutationPatternShape.time k (table a).length else 0
  have hBits : (bitEncode xs).length ≤ B := support_bits_le a
  have hCount : xs.length ≤ k := support_length_le a
  have hMoves : moveCount a ≤ k := by rw [← executableMoveCount_eq]; exact Nat.sub_le _ _
  obtain ⟨u, h₁⟩ := supportRun a S block v rfl rfl
  simp only [show S .support = [] from rfl, List.append_nil] at h₁
  have h₂ := cardRun xs L block u rfl rfl
  have h₃ := cmpRun C block false k xs.length rfl rfl
  have hPrefix := (h₁.trans h₂).trans h₃
  have hCL : (C .supportCount).length ≤ k := by simpa [C] using hCount
  have hTL : (T .supportCount).length ≤ k := by simpa [T, C] using hCount
  have hTM : (T .moves).length ≤ k := by
    rw [show (T .moves).length = moveCount a from List.length_replicate]
    exact hMoves
  have hb₃ : UnaryBoundCheck.time k xs.length ≤ 8 * k + 7 := by unfold UnaryBoundCheck.time; omega
  have hb₅ : UnaryBoundCheck.time (moveCount a) rad ≤ 4 * k + 4 * rad + 7 := by
    unfold UnaryBoundCheck.time
    omega
  by_cases hs : k ≤ xs.length
  · rw [show decide (k ≤ xs.length) = true by simp [hs]] at hPrefix
    have h₄ := countRun a C block false rfl rfl
    simp only [show C .moves = [] from rfl, List.append_nil] at h₄
    have h₅ := cmpRun T block true (moveCount a) rad rfl rfl
    have hMiddle := (hPrefix.trans h₄).trans h₅
    by_cases hr : moveCount a ≤ rad
    · rw [show decide (moveCount a ≤ rad) = true by simp [hr]] at hMiddle
      have hend : RunLe (prog block) (shapeBudget + (k + 1))
          ⟨some (afterCmp block true true), false, st T⟩
          ⟨some (.done (shapeCheck block a)), false, boundary a rad⟩ := by
        cases block
        · refine (cleanup T k false true rfl hTL hTM).mono ?_
          change k + 1 ≤ 0 + (k + 1)
          omega
        · exact (shapeRun a T true rfl rfl).trans (cleanup T k true _ rfl hTL hTM)
      have h := hMiddle.trans hend
      have he : eligible block a rad = shapeCheck block a := by
        unfold eligible
        rw [all_moved_eq, executableMoveCount_eq]
        have hS : k ≤ (supportValues a).length := hs
        simp [hS, hr]
      rw [he]
      refine h.mono ?_
      change PermutationSupportList.time k (table a).length + (4 * (bitEncode xs).length + 1) +
        UnaryBoundCheck.time k xs.length + PermutationMoveCount.time k (table a).length +
        UnaryBoundCheck.time (moveCount a) rad + (shapeBudget + (k + 1)) ≤
        PermutationSupportList.time k (table a).length +
          PermutationMoveCount.time k (table a).length + shapeBudget + 4 * B + 13 * k + 4 * rad + 16
      omega
    · rw [show decide (moveCount a ≤ rad) = false by simp [hr]] at hMiddle
      have h := hMiddle.trans (cleanup T k block false rfl hTL hTM)
      have he : eligible block a rad = false := by simp [eligible, executableMoveCount_eq, hr]
      rw [he]
      refine h.mono ?_
      change _ ≤ PermutationSupportList.time k (table a).length +
        PermutationMoveCount.time k (table a).length + shapeBudget + 4 * B + 13 * k + 4 * rad + 16
      omega
  · rw [show decide (k ≤ xs.length) = false by simp [hs]] at hPrefix
    have h := hPrefix.trans (cleanup C k block false rfl hCL (by simp [C, L, S, input]))
    have he : eligible block a rad = false := by
      unfold eligible
      rw [all_moved_eq]
      have hS : ¬ k ≤ (supportValues a).length := hs
      simp [hS]
    rw [he]
    refine h.mono ?_
    change _ ≤ PermutationSupportList.time k (table a).length +
      PermutationMoveCount.time k (table a).length + shapeBudget + 4 * B + 13 * k + 4 * rad + 16
    omega

/- An embedded eligibility call restores the caller's complete stack layout. -/
theorem run_embedded {J A : Type} [DecidableEq J]
    {E : SEmb (fun _ : K => Bool) (fun _ : J => Bool)} {φ : Lab → A}
    {M : A → TM2.Stmt (fun _ : J => Bool) A Bool} {b : Bool} (hm : Embeds E φ (prog b) M)
    {k : ℕ} (a : Perm (Fin k)) (r : ℕ) (v : Bool) (S : J → List Bool)
    (hS : Agree E (boundary a r) S) :
    RunLe M (time b k (table a).length r) ⟨some (φ (.support .copy)), v, S⟩
      ⟨some (φ (.done (eligible b a r))), false, S⟩ :=
  ClosestValidityTools.embed_to hm (run a b r v) hS hS (fun _ _ => rfl)

end Cslib.Complexity.PermutationPatternEligibility
