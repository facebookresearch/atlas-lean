/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationOrbitMinimum
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Composition of canonical permutation tables on Bool stacks

Scan a copy of the right table in increasing key order. Convert each right image to a
bounded unary cursor, look it up in the left table, and emit its result frame in reverse.
One final reversal yields the canonical table of the product, `i ↦ p (q i)`.
-/

namespace Cslib.Complexity.PermutationTableCompose

open Turing Function Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding
open PermutationOrbitMinimum (table unary)

/- An ordered row of valid zero-based images in the canonical list encoding. -/
def encodeRow {n : ℕ} (row : List (Fin n)) : List Bool := bitEncode (row.map Fin.val)

@[simp] theorem encodeRow_nil (n : ℕ) : encodeRow ([] : List (Fin n)) = [] := rfl

@[simp] theorem encodeRow_cons {n : ℕ} (a : Fin n) (row : List (Fin n)) :
    encodeRow (a :: row) = delimit (encodeNat a.val) ++ encodeRow row := rfl

/- Every image contributes at most `2*n+1` framed bits. -/
theorem encodeRow_length_le {n : ℕ} (row : List (Fin n)) :
    (encodeRow row).length ≤ row.length * (2 * n + 1) := by
  induction row with
  | nil => simp
  | cons a row ih =>
    have hs := BoundedBinaryCursor.size_le_of_le a.isLt.le
    simp only [encodeRow_cons, List.length_append, length_delimit, length_encodeNat,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/- Source and scratch stacks for the table combiner. -/
inductive K
  | right | degree | scan | temp | accumulator | output
  | lookup (k : IndexedLookup.K) | cursor (k : BoundedBinaryCursor.K)
  deriving DecidableEq, Fintype

/- Labels for the scan, the three subcalls, and the final reversal. -/
inductive Lab
  | copy | restore | loop | split (l : PairSplit.Lab)
  | fuel | fuelBack | cursor (l : BoundedBinaryCursor.Lab) | clearKey
  | lookup (l : IndexedLookup.Lab) | emit | flush | done | bad
  deriving DecidableEq, Fintype

/- Left source table, preserved by lookup. -/
abbrev left : K := .lookup .table

/- The selected right image, fed to the bounded cursor converter. -/
abbrev keyStack : K := .cursor BoundedBinaryCursor.keyStack

/- The unary output of the converter is the input cursor of lookup. -/
abbrev indexStack : K := .lookup .cursor

/- The raw result of lookup, consumed by the frame writer. -/
abbrev valueStack : K := .lookup .output

/- The bounded converter borrows a copy of the reusable degree. -/
abbrev fuelStack : K := .cursor .fuel

/- The pinned splitter reads one frame from the scan copy, not the preserved source. -/
def splitKeys : ClosestValidityTools.SplitKeys K where
  src := .scan
  dst := keyStack
  tmp := .temp
  sd := by decide
  st := by decide
  dt := by decide

/- Route a successful raw frame read to the cursor converter. -/
def splitLabel : PairSplit.Lab → Lab
  | .good => .fuel
  | .bad => .bad
  | l => .split l

/- Embed the bounded converter onto its own stacks and the shared unary cursor. -/
def cursorEmb : SEmb (fun _ : BoundedBinaryCursor.K => Bool) (fun _ : K => Bool) where
  e k := if k = .count then indexStack else .cursor k
  inj a b h := by
    by_cases ha : a = .count <;> by_cases hb : b = .count <;> simp_all
  ι _ := Equiv.refl Bool

/- After cursor conversion, clear the now-redundant binary key. -/
def cursorLabel : BoundedBinaryCursor.Lab → Lab
  | .done true => .clearKey
  | .done false => .bad
  | l => .cursor l

/- Lookup uses the left source table and its own private workspace. -/
def lookupEmb : SEmb (fun _ : IndexedLookup.K => Bool) (fun _ : K => Bool) where
  e := .lookup
  inj _ _ h := K.lookup.inj h
  ι _ := Equiv.refl Bool

/- A lookup hit is framed and prepended to the reversed accumulator. -/
def lookupLabel : IndexedLookup.Lab → Lab
  | .good => .emit
  | .bad => .bad
  | l => .lookup l

/- Actual finite homogeneous Bool-stack table composition. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy => moveB .right .temp some id .copy .restore
  | .restore => splitB .temp .right .scan some id id .restore .loop
  | .loop => .peek .scan (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .split .read) (.goto fun _ => .flush)
  | .split l => mapS splitKeys.emb splitLabel (PairSplit.prog l)
  | .fuel => moveB .degree .temp some id .fuel .fuelBack
  | .fuelBack => splitB .temp .degree fuelStack some id id .fuelBack (.cursor .loop)
  | .cursor l => mapS cursorEmb cursorLabel (BoundedBinaryCursor.prog l)
  | .clearKey => cleanS [keyStack] .clearKey (.lookup .copy)
  | .lookup l => mapS lookupEmb lookupLabel (IndexedLookup.prog l)
  | .emit => emitFrame valueStack .accumulator some id .emit .loop
  | .flush => moveB .accumulator .output some id .flush .done
  | .done | .bad => .halt

private theorem embeds_split : Embeds splitKeys.emb splitLabel PairSplit.prog prog := by
  intro l
  cases l with
  | read | copy => exact .inl rfl
  | good | bad => exact .inr rfl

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

/- Live scratch words inside one iteration. They are all empty at each loop boundary. -/
structure Work where
  /- The binary right image. -/
  key : List Bool := []
  /- The unary bound supplied to cursor conversion. -/
  fuel : List Bool := []
  /- The unary index for lookup. -/
  index : List Bool := []
  /- The resulting raw left image. -/
  value : List Bool := []

/- Explicit stack layout. The accumulator stores the entire output prefix reversed. -/
def st (p q degree scan acc out : List Bool) (w : Work := {}) : K → List Bool
  | .right => q
  | .degree => degree
  | .scan => scan
  | .temp => []
  | .accumulator => acc
  | .output => out
  | .lookup k => IndexedLookup.st p [] w.index [] w.value k
  | .cursor k =>
    if k = .fuel then w.fuel else if k = BoundedBinaryCursor.keyStack then w.key else []

/- Canonical component boundary: both tables and unary degree, no live private stacks. -/
def boundary {n : ℕ} (p q : Equiv.Perm (Fin n)) (out : List Bool) : K → List Bool :=
  st (table p) (table q) (unary n) [] [] out

private theorem copy_run (p q d out : List Bool) (v : Bool) :
    RunLe prog (2 * q.length + 2) ⟨some .copy, v, st p q d [] [] out⟩
      ⟨some .loop, false, st p q d q [] out⟩ := by
  let S := st p q d [] [] out
  have hr := ClosestValidityTools.copy_run (M := prog) (a := .right) (b := .scan) (t := .temp)
    (first := .copy) (second := .restore) (next := .loop) rfl rfl
    (by decide) (by decide) (by decide) S v rfl
  have he : update S .scan (S .right ++ S .scan) = st p q d q [] out := by
    funext k
    cases k <;> simp [S, st]
  rwa [he] at hr

private theorem read_run (p q d rest acc out : List Bool) (a : ℕ) (v : Bool) :
    ∃ w, RunLe prog (2 * a.size + 3)
      ⟨some .loop, v, st p q d (delimit (encodeNat a) ++ rest) acc out⟩
      ⟨some .fuel, w, st p q d rest acc out { key := encodeNat a }⟩ := by
  let S := st p q d (delimit (encodeNat a) ++ rest) acc out
  have r₀ : Run prog 1 ⟨some .loop, v, S⟩ ⟨some (.split .read), true, S⟩ := by
    apply Run.single
    unfold S
    cases encodeNat a <;> rfl
  obtain ⟨w, r₁⟩ := ClosestValidityTools.split_run splitKeys splitLabel embeds_split
    (encodeNat a) rest S true rfl rfl
  have he : update (update S .scan rest) keyStack (encodeNat a ++ S keyStack) =
      st p q d rest acc out { key := encodeNat a } := by
    funext k
    cases k with
    | cursor k =>
      by_cases h : k = BoundedBinaryCursor.keyStack
      · subst k
        simp [S, st]
      · simp [S, st, h]
    | right | degree | scan | temp | accumulator | output | lookup => simp [S, st]
  change RunLe prog (2 * (encodeNat a).length + 2) ⟨some (.split .read), true, S⟩
    ⟨some .fuel, w, update (update S .scan rest) keyStack (encodeNat a ++ S keyStack)⟩ at r₁
  rw [he, length_encodeNat] at r₁
  exact ⟨w, ((r₀.le le_rfl).trans r₁).mono (by omega)⟩

private theorem cursor_run (p q rest acc out : List Bool) {n a : ℕ} (ha : a < n) (v : Bool) :
    RunLe prog (2 * n + 2 + BoundedBinaryCursor.time n a.size)
      ⟨some .fuel, v, st p q (unary n) rest acc out { key := encodeNat a }⟩
      ⟨some .clearKey, false,
        st p q (unary n) rest acc out { key := encodeNat a, index := unary a }⟩ := by
  let S := st p q (unary n) rest acc out { key := encodeNat a }
  let T := st p q (unary n) rest acc out { key := encodeNat a, fuel := unary n }
  let U := st p q (unary n) rest acc out { key := encodeNat a, index := unary a }
  have hUpdate : update S fuelStack (S .degree ++ S fuelStack) = T := by
    funext k
    cases k with
    | cursor k => by_cases h : k = .fuel <;> simp [S, T, st, h]
    | right | degree | scan | temp | accumulator | output | lookup => simp [S, T, st]
  have r₁ := ClosestValidityTools.copy_run (M := prog) (a := .degree) (b := fuelStack)
    (t := .temp) (first := .fuel) (second := .fuelBack) (next := .cursor .loop)
    rfl rfl (by decide) (by decide) (by decide) S v rfl
  have hLen : (S .degree).length = n := List.length_replicate
  rw [hUpdate, hLen] at r₁
  have hT : Agree cursorEmb (BoundedBinaryCursor.input n a) T := by
    intro k
    cases k with
    | fuel | count => simp [cursorEmb, BoundedBinaryCursor.input, BoundedBinaryCursor.layout,
        T, st, IndexedLookup.st]
    | order k =>
      cases k with
      | temp => rfl
      | word s => cases s <;> simp [cursorEmb, BoundedBinaryCursor.input,
          BoundedBinaryCursor.layout, T, st, DensestKSubgraph.Internal.KeepOrder.st]
      | work s => cases s <;> rfl
  have hU : Agree cursorEmb (BoundedBinaryCursor.result a true) U := by
    intro k
    cases k with
    | fuel | count => simp [cursorEmb, BoundedBinaryCursor.result, BoundedBinaryCursor.layout,
        U, st, IndexedLookup.st]
    | order k =>
      cases k with
      | temp => rfl
      | word s => cases s <;> simp [cursorEmb, BoundedBinaryCursor.result,
          BoundedBinaryCursor.layout, U, st, DensestKSubgraph.Internal.KeepOrder.st]
      | work s => cases s <;> rfl
  have hf : Frame cursorEmb T U := by
    intro k hk
    cases k with
    | cursor k =>
      have h : k ≠ .fuel := fun he => hk .fuel (by rw [he]; rfl)
      simp [T, U, st, h]
    | lookup k =>
      have h : k ≠ .cursor := fun he => hk .count (by rw [he]; rfl)
      cases k <;> simp_all [T, U, st, IndexedLookup.st]
    | right | degree | scan | temp | accumulator | output => rfl
  have hr := BoundedBinaryCursor.run n a false
  rw [show decide (a < n) = true by simp [ha]] at hr
  exact r₁.trans (ClosestValidityTools.embed_to embeds_cursor hr hT hU hf)

private theorem lookup_run {n : ℕ} (p : Equiv.Perm (Fin n)) (a : Fin n)
    (q rest acc out : List Bool) :
    RunLe prog (a.val.size + 1 + (5 * (table p).length + a.val + 4))
      ⟨some .clearKey, false,
        st (table p) q (unary n) rest acc out { key := encodeNat a.val, index := unary a.val }⟩
      ⟨some .emit, false,
        st (table p) q (unary n) rest acc out { value := encodeNat (p a).val }⟩ := by
  let S := st (table p) q (unary n) rest acc out
    { key := encodeNat a.val, index := unary a.val }
  let T := st (table p) q (unary n) rest acc out { index := unary a.val }
  let U := st (table p) q (unary n) rest acc out { value := encodeNat (p a).val }
  have r₁ := ClosestValidityTools.clear_run (M := prog) (a := keyStack) (self := .clearKey)
    (next := .lookup .copy) rfl S false
  have hUpdate : update S keyStack [] = T := by
    funext k
    cases k with
    | cursor k => by_cases h : k = BoundedBinaryCursor.keyStack <;> simp [S, T, st, h]
    | right | degree | scan | temp | accumulator | output | lookup => simp [S, T, st]
  have hLen : (S keyStack).length = a.val.size := length_encodeNat a.val
  rw [hUpdate, hLen] at r₁
  have hT : Agree lookupEmb (IndexedLookup.st (table p) [] (unary a.val) [] []) T :=
    fun _ => (List.map_id _).symm
  have hU : Agree lookupEmb (IndexedLookup.st (table p) [] [] [] (encodeNat (p a).val)) U :=
    fun _ => (List.map_id _).symm
  have hf : Frame lookupEmb T U := by
    intro k hk
    cases k with
    | lookup k => exact False.elim (hk k rfl)
    | right | degree | scan | temp | accumulator | output | cursor => rfl
  have hr := IndexedLookup.run_permutation p a [] false
  change RunLe IndexedLookup.prog (5 * (table p).length + a.val + 4)
    ⟨some .copy, false, IndexedLookup.st (table p) [] (unary a.val) [] []⟩
    ⟨some .good, false, IndexedLookup.st (table p) [] [] [] (bitEncode (p a).val ++ [])⟩ at hr
  rw [List.append_nil, bitEncode_nat] at hr
  exact r₁.trans (ClosestValidityTools.embed_to embeds_lookup hr hT hU hf)

private theorem emit_run (p q d rest acc out : List Bool) (a : ℕ) :
    Run prog (a.size + 1) ⟨some .emit, false, st p q d rest acc out { value := encodeNat a }⟩
      ⟨some .loop, false, st p q d rest ((delimit (encodeNat a)).reverse ++ acc) out⟩ := by
  let S := st p q d rest acc out { value := encodeNat a }
  obtain ⟨T, hr, ha, hb, hf⟩ := emitFrame_run (M := prog) (a := valueStack) (b := .accumulator)
    (d := some) (g := id) (self := .emit) (next := .loop) rfl (by decide) id (fun _ => rfl)
    (encodeNat a) [] false S rfl (by simp [S, st, IndexedLookup.st])
  have he : T = st p q d rest ((delimit (encodeNat a)).reverse ++ acc) out := by
    funext k
    cases k with
    | accumulator => simpa [S, st] using hb
    | lookup k =>
      cases k with
      | output => exact ha
      | table | work | cursor | scratch => exact hf _ (by decide) (by decide)
    | right | degree | scan | temp | output | cursor => exact hf _ (by simp) (by simp)
  rwa [he, length_encodeNat] at hr

private theorem flush_run (p q d acc out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (acc.length + 2) ⟨some .loop, v, st p q d [] acc out⟩
      ⟨some .done, w, st p q d [] [] (acc.reverse ++ out)⟩ := by
  let S := st p q d [] acc out
  have h₀ : Run prog 1 ⟨some .loop, v, S⟩ ⟨some .flush, false, S⟩ := Run.single rfl
  obtain ⟨w, h₁⟩ := ClosestValidityTools.move_run (M := prog) (a := .accumulator) (b := .output)
    (self := .flush) (next := .done) rfl (by decide) S false
  have he : update (update S .accumulator []) .output ((S .accumulator).reverse ++ S .output) =
      st p q d [] [] (acc.reverse ++ out) := by
    funext k
    cases k <;> simp [S, st]
  rw [he] at h₁
  exact ⟨w, ((h₀.le le_rfl).trans h₁).mono (by change 1 + (acc.length + 1) ≤ _; omega)⟩

/- Per right entry, excluding reverse-output transfer, which is paid once at the end. -/
def roundTime (n leftBits : ℕ) : ℕ := BoundedBinaryCursor.time n n + 7 * n + 5 * leftBits + 11

private theorem entry_run {n : ℕ} (p : Equiv.Perm (Fin n)) (a : Fin n)
    (q rest acc out : List Bool) (v : Bool) :
    RunLe prog (roundTime n (table p).length)
      ⟨some .loop, v,
        st (table p) q (unary n) (delimit (encodeNat a.val) ++ rest) acc out⟩
      ⟨some .loop, false,
        st (table p) q (unary n) rest ((delimit (encodeNat (p a).val)).reverse ++ acc) out⟩ := by
  obtain ⟨w, r₁⟩ := read_run (table p) q (unary n) rest acc out a.val v
  have r₂ := cursor_run (table p) q rest acc out a.isLt w
  have r₃ := lookup_run p a q rest acc out
  have r₄ := emit_run (table p) q (unary n) rest acc out (p a).val
  have hA := BoundedBinaryCursor.size_le_of_le a.isLt.le
  have hB := BoundedBinaryCursor.size_le_of_le (p a).isLt.le
  have hc := Nat.mul_le_mul_left n
    (show BoundedBinaryCursor.roundTime n a.val.size ≤ BoundedBinaryCursor.roundTime n n by
      unfold BoundedBinaryCursor.roundTime
      omega)
  refine (((r₁.trans r₂).trans r₃).trans (r₄.le le_rfl)).mono ?_
  simp only [roundTime, BoundedBinaryCursor.time]
  omega

private theorem scan_run {n : ℕ} (p : Equiv.Perm (Fin n)) (q : List Bool)
    (row : List (Fin n)) (acc out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (row.length * roundTime n (table p).length +
        (encodeRow (row.map p)).length + acc.length + 2)
      ⟨some .loop, v, st (table p) q (unary n) (encodeRow row) acc out⟩
      ⟨some .done, w,
        st (table p) q (unary n) [] [] (acc.reverse ++ encodeRow (row.map p) ++ out)⟩ := by
  induction row generalizing acc v with
  | nil => simpa using flush_run (table p) q (unary n) acc out v
  | cons a row ih =>
    let front := delimit (encodeNat (p a).val)
    have r₁ := entry_run p a q (encodeRow row) acc out v
    obtain ⟨w, r₂⟩ := ih (front.reverse ++ acc) false
    have hOrder : (front.reverse ++ acc).reverse ++ encodeRow (row.map p) ++ out =
        acc.reverse ++ encodeRow ((a :: row).map p) ++ out := by
      simp [front, List.append_assoc]
    rw [hOrder] at r₂
    refine ⟨w, (r₁.trans r₂).mono ?_⟩
    simp only [List.length_cons, List.map_cons, encodeRow_cons, List.length_append,
      List.length_reverse, Nat.add_mul, Nat.one_mul, front]
    omega

/- Full bound: one right-table copy, one bounded visit per entry, then one output reversal. -/
def time (n leftBits rightBits : ℕ) : ℕ :=
  2 * rightBits + n * roundTime n leftBits + n * (2 * n + 1) + 4

/- Exact product orientation: standard permutation multiplication applies `q` first and
then `p`. Both source tables and unary degree are preserved, and all scratch is empty.
The product table is prepended to the supplied output suffix, which is never scanned. -/
theorem run_append {n : ℕ} (p q : Equiv.Perm (Fin n)) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (time n (table p).length (table q).length)
      ⟨some .copy, v, boundary p q out⟩
      ⟨some .done, w, boundary p q (table (p * q) ++ out)⟩ := by
  let row := List.ofFn q
  have hRow : encodeRow row = table q := by
    simp [row, encodeRow, table, List.map_ofFn, Function.comp_def]
  have hProduct : encodeRow (row.map p) = table (p * q) := by
    simp [row, encodeRow, table, List.map_ofFn, Function.comp_def, Equiv.Perm.mul_apply]
  have hLen : row.length = n := List.length_ofFn
  have hBound := encodeRow_length_le (row.map p)
  rw [List.length_map, hLen, hProduct] at hBound
  have r₁ := copy_run (table p) (table q) (unary n) out v
  obtain ⟨w, r₂⟩ := scan_run p (table q) row [] out false
  rw [hRow, hProduct, hLen] at r₂
  simp only [List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append] at r₂
  exact ⟨w, (r₁.trans r₂).mono (by unfold time; omega)⟩

/- Exactly the canonical table of `p * q` when the result stack is initially empty. -/
theorem run {n : ℕ} (p q : Equiv.Perm (Fin n)) (v : Bool) :
    ∃ w, RunLe prog (time n (table p).length (table q).length)
      ⟨some .copy, v, boundary p q []⟩ ⟨some .done, w, boundary p q (table (p * q))⟩ := by
  simpa only [List.append_nil] using run_append p q [] v

/- Standalone composition halts in one more step, without modifying the result. -/
theorem run_halt {n : ℕ} (p q : Equiv.Perm (Fin n)) (v : Bool) :
    ∃ w, RunLe prog (time n (table p).length (table q).length + 1)
      ⟨some .copy, v, boundary p q []⟩ ⟨none, w, boundary p q (table (p * q))⟩ := by
  obtain ⟨w, hr⟩ := run p q v
  have h : Run prog 1 ⟨some .done, w, boundary p q (table (p * q))⟩
      ⟨none, w, boundary p q (table (p * q))⟩ := Run.single rfl
  exact ⟨w, hr.trans (h.le le_rfl)⟩

/- The composed table is the only change on the embedded stacks; the caller's other stacks
are preserved by the frame property. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A)
    {M : A → TM2.Stmt Γ A Bool} (hm : Embeds E φ prog M)
    {n : ℕ} (p q : Equiv.Perm (Fin n)) (out : List Bool) (v : Bool)
    (S : ∀ j, List (Γ j)) (hS : Agree E (boundary p q out) S) :
    ∃ w T, RunLe M (time n (table p).length (table q).length) ⟨some (φ .copy), v, S⟩
      ⟨some (φ .done), w, T⟩ ∧ Agree E (boundary p q (table (p * q) ++ out)) T ∧ Frame E S T := by
  obtain ⟨w, hr⟩ := run_append p q out v
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed φ hm hr hS
  exact ⟨w, T, ht, ha, hf⟩

end Cslib.Complexity.PermutationTableCompose
