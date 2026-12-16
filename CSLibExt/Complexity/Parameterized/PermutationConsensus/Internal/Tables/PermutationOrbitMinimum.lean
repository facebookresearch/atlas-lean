/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.BoundedBinaryCursor
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.IndexedLookup
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestCycleComputation
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Bounded orbit-minimum test for canonical permutation tables

A unary clock bounds the number of visits. Each visit compares the current binary key to the
original key, and, unless it has found a smaller label, advances through indexed lookup. Binary
keys are converted to unary cursors using a fresh copy of the unchanged unary degree. The
machine preserves the table, degree, and original key, even on an early negative answer.
-/

namespace Cslib.Complexity.PermutationOrbitMinimum

open Turing Function Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.PermutationConsensus.ClosestSearch

/- Separate component workspaces, a degree to reuse, a visit clock, and a copy buffer. -/
inductive K
  | degree | clock | temp | lookup (k : IndexedLookup.K) | cursor (k : BoundedBinaryCursor.K)
  | order (k : KeepOrder.K)
  deriving DecidableEq, Fintype

/- Phase labels of the finite orbit test. -/
inductive Lab
  | initClock | initClockBack | initKey | initKeyBack | loop
  | cmp (l : KeepOrder.Lab) | fuel | fuelBack | cursor (l : BoundedBinaryCursor.Lab)
  | clearKey | lookup (l : IndexedLookup.Lab) | finish (answer : Bool) | done (answer : Bool)
  deriving DecidableEq, Fintype

/- The current key is shared by comparator, converter, and lookup. -/
abbrev current : K := .lookup .output

/- The original key is preserved in the comparator's other input. -/
abbrev original : K := .order (.word .b)

/- The converter's unary output is the lookup cursor. -/
abbrev index : K := .lookup .cursor

/- The converter's fuel is not shared with the orbit clock. -/
abbrev cursorFuel : K := .cursor .fuel

/- Physical stack keys for the nondestructive binary comparator. -/
def cmpStack (k : KeepOrder.K) : K :=
  if k = .word .a then current else .order k

/- The comparator reads the current and original binary keys without consuming them. -/
def cmpEmb : SEmb (fun _ : KeepOrder.K => Bool) (fun _ : K => Bool) where
  e := cmpStack
  inj a b h := by
    by_cases ha : a = .word .a <;> by_cases hb : b = .word .a <;> simp_all [cmpStack]
  ι _ := Equiv.refl Bool

/- Physical stack keys for the bounded converter. -/
def cursorStack (k : BoundedBinaryCursor.K) : K :=
  if k = .count then index
  else if k = BoundedBinaryCursor.keyStack then current
  else .cursor k

/- The converter preserves the current key and writes directly to the lookup cursor stack. -/
def cursorEmb : SEmb (fun _ : BoundedBinaryCursor.K => Bool) (fun _ : K => Bool) where
  e := cursorStack
  inj a b h := by
    by_cases ha : a = .count <;> by_cases hb : b = .count <;>
      by_cases hc : a = BoundedBinaryCursor.keyStack <;>
      by_cases hd : b = BoundedBinaryCursor.keyStack <;> simp_all [cursorStack]
  ι _ := Equiv.refl Bool

/- Lookup preserves its source and writes the next binary key in place. -/
def lookupEmb : SEmb (fun _ : IndexedLookup.K => Bool) (fun _ : K => Bool) where
  e := .lookup
  inj _ _ h := K.lookup.inj h
  ι _ := Equiv.refl Bool

/- Reject immediately if the current label is smaller than the original label. -/
def cmpLabel : KeepOrder.Lab → Lab
  | .done .lt => .finish false
  | .done .eq | .done .gt => .fuel
  | l => .cmp l

/- On conversion success, clear the old current key before writing the next key there. -/
def cursorLabel : BoundedBinaryCursor.Lab → Lab
  | .done true => .clearKey
  | .done false => .finish false
  | l => .cursor l

/- A successful lookup continues the clocked walk. -/
def lookupLabel : IndexedLookup.Lab → Lab
  | .good => .loop
  | .bad => .finish false
  | l => .lookup l

/- Actual homogeneous Boolean-stack program. The answer is in the final live label. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .initClock => moveB .degree .temp some id .initClock .initClockBack
  | .initClockBack => splitB .temp .degree .clock some id id .initClockBack .initKey
  | .initKey => moveB original .temp some id .initKey .initKeyBack
  | .initKeyBack => splitB .temp original current some id id .initKeyBack .loop
  | .loop => .peek .clock (fun _ o => o.isSome) <| .branch id
      (.pop .clock (fun s _ => s) (.goto fun _ => .cmp (.copy .a))) (.goto fun _ => .finish true)
  | .cmp l => mapS cmpEmb cmpLabel (KeepOrder.prog l)
  | .fuel => moveB .degree .temp some id .fuel .fuelBack
  | .fuelBack => splitB .temp .degree cursorFuel some id id .fuelBack (.cursor .loop)
  | .cursor l => mapS cursorEmb cursorLabel (BoundedBinaryCursor.prog l)
  | .clearKey => cleanS [current] .clearKey (.lookup .copy)
  | .lookup l => mapS lookupEmb lookupLabel (IndexedLookup.prog l)
  | .finish b => cleanS [.clock, current] (.finish b) (.done b)
  | .done _ => .halt

private theorem embeds_cmp : Embeds cmpEmb cmpLabel KeepOrder.prog prog := by
  intro l
  cases l with
  | done o => exact .inr rfl
  | copy | restore | cmp => exact .inl rfl

private theorem embeds_cursor : Embeds cursorEmb cursorLabel BoundedBinaryCursor.prog prog := by
  intro l
  cases l with
  | done b => exact .inr rfl
  | loop | cmp | bump | inc | back | clean => exact .inl rfl

private theorem embeds_lookup : Embeds lookupEmb lookupLabel IndexedLookup.prog prog := by
  intro l
  cases l with
  | good | bad => exact .inr rfl
  | copy | restore | scan | block | discard | place | clean => exact .inl rfl

/- The standard zero-based canonical permutation table. -/
def table {n : ℕ} (p : Equiv.Perm (Fin n)) : List Bool :=
  bitEncode (List.ofFn fun j => (p j).val)

/- Unary stack representation, top first. -/
abbrev unary (n : ℕ) : List Bool := List.replicate n true

/- Exact loop workspace, with no outstanding scratch or component output except the key. -/
def layout (bits degree clock key base : List Bool) : K → List Bool
  | .degree => degree
  | .clock => clock
  | .temp => []
  | .lookup k => IndexedLookup.st bits [] [] [] key k
  | .cursor _ => []
  | .order k => KeepOrder.st [] base [] [] k

/- The caller supplies a canonical table, one unary degree, and the original binary key. -/
def input {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : K → List Bool :=
  layout (table p) (unary n) [] [] (encodeNat i.val)

abbrev live (bits : List Bool) (n r a b : ℕ) : K → List Bool :=
  layout bits (unary n) (unary r) (encodeNat a) (encodeNat b)

private theorem init_run (bits : List Bool) (n i : ℕ) (v : Bool) :
    RunLe prog (2 * n + 2 * i.size + 4)
      ⟨some .initClock, v, layout bits (unary n) [] [] (encodeNat i)⟩
      ⟨some .loop, false, live bits n n i i⟩ := by
  let S := layout bits (unary n) [] [] (encodeNat i)
  let T := layout bits (unary n) (unary n) [] (encodeNat i)
  have r₁ := ClosestValidityTools.copy_run (M := prog) (a := .degree) (b := .clock) (t := .temp)
    (first := .initClock) (second := .initClockBack) (next := .initKey)
    rfl rfl (by decide) (by decide) (by decide) S v rfl
  have hT : update S .clock (S .degree ++ S .clock) = T := by
    funext k
    cases k <;> simp [S, T, layout]
  rw [hT] at r₁
  have r₂ := ClosestValidityTools.copy_run (M := prog) (a := original) (b := current) (t := .temp)
    (first := .initKey) (second := .initKeyBack) (next := .loop)
    rfl rfl (by decide) (by decide) (by decide) T false rfl
  have hU : update T current (T original ++ T current) = live bits n n i i := by
    funext k
    cases k with
    | lookup k => cases k <;> simp [T, layout, IndexedLookup.st, KeepOrder.st]
    | degree | clock | temp | cursor | order => simp [T, layout]
  rw [hU] at r₂
  refine (r₁.trans r₂).mono ?_
  change 2 * (unary n).length + 2 + (2 * (encodeNat i).length + 2) ≤ _
  simp only [List.length_replicate, length_encodeNat]
  omega

private theorem loop_step (bits : List Bool) (n r a b : ℕ) (v : Bool) :
    Run prog 1 ⟨some .loop, v, live bits n (r + 1) a b⟩
      ⟨some (.cmp (.copy .a)), true, live bits n r a b⟩ := by
  apply Run.single
  simp only [prog, TM2.stepAux, layout, List.replicate_succ, List.head?_cons,
    Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons]
  congr 1
  funext k
  cases k <;> rfl

private theorem cmp_run (bits : List Bool) (n r a b : ℕ) (v : Bool) :
    ∃ w, RunLe prog (3 * (a.size + b.size) + 5)
      ⟨some (.cmp (.copy .a)), v, live bits n r a b⟩
      ⟨some (if a < b then .finish false else .fuel), w, live bits n r a b⟩ := by
  obtain ⟨w, hr⟩ := KeepOrder.run a b v
  have h : Agree cmpEmb (KeepOrder.st (encodeNat a) (encodeNat b) [] []) (live bits n r a b) := by
    intro k
    cases k with
    | temp => simp [cmpEmb, cmpStack, layout, KeepOrder.st]
    | word s => cases s <;> simp [cmpEmb, cmpStack, layout, KeepOrder.st, IndexedLookup.st]
    | work s => cases s <;> simp [cmpEmb, cmpStack, layout, KeepOrder.st]
  have he : cmpLabel (.done (compare a b)) = if a < b then .finish false else .fuel := by
    cases hc : compare a b with
    | lt => simp [cmpLabel, compare_lt_iff_lt.mp hc]
    | eq => simp [cmpLabel, compare_eq_iff_eq.mp hc]
    | gt => simp [cmpLabel, not_lt_of_ge (compare_gt_iff_gt.mp hc).le]
  exact ⟨w, he ▸ ClosestValidityTools.embed_to embeds_cmp hr h h (fun _ _ => rfl)⟩

private theorem cursor_run (bits : List Bool) {n : ℕ} (r a b : ℕ) (ha : a < n) (v : Bool) :
    RunLe prog (2 * n + 2 + BoundedBinaryCursor.time n a.size)
      ⟨some .fuel, v, live bits n r a b⟩
      ⟨some .clearKey, false, update (live bits n r a b) index (unary a)⟩ := by
  let S := live bits n r a b
  let T := update S cursorFuel (unary n)
  let U := update S index (unary a)
  have r₁ : RunLe prog (2 * n + 2) ⟨some .fuel, v, S⟩
      ⟨some (.cursor .loop), false, T⟩ := by
    have hr := ClosestValidityTools.copy_run (M := prog) (a := .degree) (b := cursorFuel)
      (t := .temp) (first := .fuel) (second := .fuelBack) (next := .cursor .loop)
      rfl rfl (by decide) (by decide) (by decide) S v rfl
    simpa [S, T, layout] using hr
  have hT : Agree cursorEmb (BoundedBinaryCursor.input n a) T := by
    intro k
    cases k with
    | fuel | count => simp [T, S, cursorEmb, cursorStack, BoundedBinaryCursor.input,
        BoundedBinaryCursor.layout, layout, IndexedLookup.st]
    | order k => cases k with
      | temp => simp [T, S, cursorEmb, cursorStack, BoundedBinaryCursor.input,
          BoundedBinaryCursor.layout, layout, KeepOrder.st]
      | work s => cases s <;> simp [T, S, cursorEmb, cursorStack, BoundedBinaryCursor.input,
          BoundedBinaryCursor.layout, layout, KeepOrder.st]
      | word s => cases s <;> simp [T, S, cursorEmb, cursorStack, BoundedBinaryCursor.input,
          BoundedBinaryCursor.layout, layout, KeepOrder.st, IndexedLookup.st]
  have hU : Agree cursorEmb (BoundedBinaryCursor.result a true) U := by
    intro k
    cases k with
    | fuel | count => simp [U, S, cursorEmb, cursorStack, BoundedBinaryCursor.result,
        BoundedBinaryCursor.layout, layout]
    | order k => cases k with
      | temp => simp [U, S, cursorEmb, cursorStack, BoundedBinaryCursor.result,
          BoundedBinaryCursor.layout, layout, KeepOrder.st]
      | work s => cases s <;> simp [U, S, cursorEmb, cursorStack, BoundedBinaryCursor.result,
          BoundedBinaryCursor.layout, layout, KeepOrder.st]
      | word s => cases s <;> simp [U, S, cursorEmb, cursorStack, BoundedBinaryCursor.result,
          BoundedBinaryCursor.layout, layout, KeepOrder.st, IndexedLookup.st]
  have hF : Frame cursorEmb T U := by
    intro k hk
    have hf : k ≠ cursorFuel := (hk .fuel).symm
    have hi : k ≠ index := (hk .count).symm
    simp [T, U, update_of_ne hf, update_of_ne hi]
  have hr := BoundedBinaryCursor.run n a false
  rw [show decide (a < n) = true by simp [ha]] at hr
  exact r₁.trans (ClosestValidityTools.embed_to embeds_cursor hr hT hU hF)

private theorem next_run {n : ℕ} (p : Equiv.Perm (Fin n)) (r : ℕ) (a b : Fin n) :
    RunLe prog (a.val.size + 1 + (5 * (table p).length + a.val + 4))
      ⟨some .clearKey, false, update (live (table p) n r a.val b.val) index (unary a.val)⟩
      ⟨some .loop, false, live (table p) n r (p a).val b.val⟩ := by
  let S := update (live (table p) n r a.val b.val) index (unary a.val)
  let T := update S current []
  let U := live (table p) n r (p a).val b.val
  have r₁ : RunLe prog (a.val.size + 1) ⟨some .clearKey, false, S⟩
      ⟨some (.lookup .copy), false, T⟩ := by
    have hr := ClosestValidityTools.clear_run (M := prog) (a := current) (self := .clearKey)
      (next := .lookup .copy) rfl S false
    simpa [T, S, layout, IndexedLookup.st] using hr
  have hT : Agree lookupEmb (IndexedLookup.st (table p) [] (unary a.val) [] []) T := by
    intro k
    cases k <;> simp [lookupEmb, T, S, layout, IndexedLookup.st]
  have hU : Agree lookupEmb (IndexedLookup.st (table p) [] [] [] (encodeNat (p a).val)) U := by
    intro k
    exact (List.map_id _).symm
  have hF : Frame lookupEmb T U := by
    intro k hk
    have h₁ : k ≠ current := (hk .output).symm
    have h₂ : k ≠ index := (hk .cursor).symm
    rw [show T k = live (table p) n r a.val b.val k by simp [T, S, h₁, h₂]]
    cases k with
    | lookup j => exact False.elim (hk j rfl)
    | degree | clock | temp | cursor | order => rfl
  have hr := IndexedLookup.run_permutation p a [] false
  change RunLe IndexedLookup.prog (5 * (table p).length + a.val + 4)
    ⟨some .copy, false, IndexedLookup.st (table p) [] (unary a.val) [] []⟩
    ⟨some .good, false, IndexedLookup.st (table p) [] [] [] (bitEncode (p a).val ++ [])⟩ at hr
  rw [List.append_nil, bitEncode_nat] at hr
  exact r₁.trans (ClosestValidityTools.embed_to embeds_lookup hr hT hU hF)

private theorem finish_run (bits : List Bool) (n r a b : ℕ) (ans v : Bool) :
    RunLe prog (r + a.size + 1) ⟨some (.finish ans), v, live bits n r a b⟩
      ⟨some (.done ans), false, layout bits (unary n) [] [] (encodeNat b)⟩ := by
  let S := live bits n r a b
  have hr := clean_run (M := prog) (self := .finish ans) (next := .done ans)
    rfl (by decide) (r + a.size) v S (by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · simp [S, layout]
      · simp [S, layout, IndexedLookup.st])
  have he : (fun k => if k ∈ [K.clock, current] then [] else S k) =
      layout bits (unary n) [] [] (encodeNat b) := by
    funext k
    cases k with
    | lookup k => cases k <;> simp [S, layout, IndexedLookup.st]
    | degree | clock | temp | cursor | order => simp [S, layout]
  rwa [he] at hr

/- Compare the next `r` visited labels (including the current one) against `i`. -/
def allFrom {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : Fin n → ℕ → Bool
  | _, 0 => true
  | a, r + 1 => decide (i ≤ a) && allFrom p i (p a) r

/- The walk visits exactly the powers with exponents `0` through `r - 1`. -/
theorem allFrom_eq_range {n : ℕ} (p : Equiv.Perm (Fin n)) (i a : Fin n) (r : ℕ) :
    allFrom p i a r = ((List.range r).map fun j => (p ^ j) a).all (fun j => decide (i ≤ j)) := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    rw [allFrom, List.range_succ_eq_map, List.map_cons, List.all_cons, List.map_map, ih]
    simp [Function.comp_def, pow_succ, Equiv.Perm.mul_apply]

/- Per-visit bound for comparison, bounded conversion, and table lookup. -/
def roundTime (n tableBits : ℕ) : ℕ :=
  n * BoundedBinaryCursor.roundTime n n + 11 * n + 5 * tableBits + 17

/- Overall bound including clock/key setup and final cleanup. -/
def time (n tableBits : ℕ) : ℕ := n * roundTime n tableBits + 6 * n + 6

private theorem walk_run {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    ∀ (r : ℕ) (a : Fin n) (v : Bool), r ≤ n →
      RunLe prog (r * roundTime n (table p).length + 2 * n + 2)
        ⟨some .loop, v, live (table p) n r a.val i.val⟩
        ⟨some (.done (allFrom p i a r)), false, input p i⟩ := by
  intro r
  induction r with
  | zero =>
    intro a v _
    have hSize := BoundedBinaryCursor.size_le_of_le a.isLt.le
    have h₀ : Run prog 1 ⟨some .loop, v, live (table p) n 0 a.val i.val⟩
        ⟨some (.finish true), false, live (table p) n 0 a.val i.val⟩ := Run.single rfl
    exact ((h₀.le le_rfl).trans (finish_run (table p) n 0 a.val i.val true false)).mono (by omega)
  | succ r ih =>
    intro a v hR
    have hA := BoundedBinaryCursor.size_le_of_le a.isLt.le
    have hI := BoundedBinaryCursor.size_le_of_le i.isLt.le
    have h₀ := (loop_step (table p) n r a.val i.val v).le le_rfl
    obtain ⟨w, hCmp⟩ := cmp_run (table p) n r a.val i.val true
    by_cases h : a.val < i.val
    · simp only [h, ite_true] at hCmp
      have hi : ¬ i ≤ a := fun hi => Nat.not_le_of_lt h hi
      rw [allFrom, show decide (i ≤ a) = false by simp [hi], Bool.false_and]
      have hr := (h₀.trans hCmp).trans (finish_run (table p) n r a.val i.val false w)
      refine hr.mono ?_
      simp only [Nat.add_mul, Nat.one_mul, roundTime]
      omega
    · simp only [h, ite_false] at hCmp
      have hi : i ≤ a := Nat.le_of_not_gt h
      rw [allFrom, show decide (i ≤ a) = true by simp [hi], Bool.true_and]
      have hCursor := cursor_run (table p) r a.val i.val a.isLt w
      have hNext := next_run p r a i
      have hRest := ih (p a) false (by omega)
      have hm := Nat.mul_le_mul_left n
        (show BoundedBinaryCursor.roundTime n a.val.size ≤ BoundedBinaryCursor.roundTime n n by
          unfold BoundedBinaryCursor.roundTime
          omega)
      have hr := (((h₀.trans hCmp).trans hCursor).trans hNext).trans hRest
      refine hr.mono ?_
      simp only [Nat.add_mul, Nat.one_mul, roundTime, BoundedBinaryCursor.time]
      omega

/- The finite Bool-stack orbit test, from one unary degree and the canonical binary start key.
The answer label is true exactly when there is no smaller label in `orbitPrefix p i`. All
private stacks are empty at exit, while table, degree, and start key retain their input values. -/
theorem run_orbitPrefix {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) (v : Bool) :
    RunLe prog (time n (table p).length) ⟨some .initClock, v, input p i⟩
      ⟨some (.done ((orbitPrefix p i).all (fun a => decide (i ≤ a)))), false, input p i⟩ := by
  have hI := BoundedBinaryCursor.size_le_of_le i.isLt.le
  have h₁ := init_run (table p) n i.val v
  have h₂ := walk_run p i n i false le_rfl
  rw [allFrom_eq_range] at h₂
  exact (h₁.trans h₂).mono (by unfold time; omega)

/- The actual bounded machine decides the same `cycleHeads` membership used by the
pure move-count proof. -/
theorem run_cycleHead {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) (v : Bool) :
    RunLe prog (time n (table p).length) ⟨some .initClock, v, input p i⟩
      ⟨some (.done (decide (i ∈ cycleHeads p))), false, input p i⟩ := by
  have h : (orbitPrefix p i).all (fun a => decide (i ≤ a)) = decide (i ∈ cycleHeads p) := by
    apply Bool.eq_iff_iff.mpr
    simp [cycleHeads, List.all_eq_true]
  rw [← h]
  exact run_orbitPrefix p i v

/- Calling the orbit test inside a bigger Bool-stack program returns the answer at the
renamed exit label and restores the entire caller stack layout. -/
theorem run_cycleHead_embedded {J A : Type} [DecidableEq J]
    {E : SEmb (fun _ : K => Bool) (fun _ : J => Bool)} {φ : Lab → A}
    {M : A → TM2.Stmt (fun _ : J => Bool) A Bool} (hm : Embeds E φ prog M)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) (v : Bool) (S : J → List Bool)
    (hS : Agree E (input p i) S) :
    RunLe M (time n (table p).length) ⟨some (φ .initClock), v, S⟩
      ⟨some (φ (.done (decide (i ∈ cycleHeads p)))), false, S⟩ :=
  ClosestValidityTools.embed_to hm (run_cycleHead p i v) hS hS (fun _ _ => rfl)

end Cslib.Complexity.PermutationOrbitMinimum
