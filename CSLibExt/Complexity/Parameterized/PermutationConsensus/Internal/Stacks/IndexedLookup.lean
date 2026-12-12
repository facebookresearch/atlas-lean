/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.FramedCNF.Block
public import CSLibExt.Computability.Complexity.Host
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
# Indexed lookup in a framed Bool-stack table

The persistent table is a concatenation of `delimit`-framed bit words. The cursor is
unary: each symbol counts toward the zero-based index. The program copies the table,
consumes one cursor symbol for each skipped frame, and copies only the selected payload
to its output. It never decodes a payload to a number. On a canonical `List Nat` table,
the result is a raw `bitEncode` of the selected natural, or a distinct out-of-bounds label.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.IndexedLookup

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding FramedCNF

/- Permanent source, scan copy, unary cursor, scratch, and result. -/
inductive K | table | work | cursor | scratch | output
  deriving DecidableEq

instance : Fintype K where
  elems := ⟨↑[K.table, .work, .cursor, .scratch, .output], by decide⟩
  complete k := by cases k <;> decide

/- The scan distinguishes skipped and selected frames by a label bit. -/
inductive Lab
  | copy | restore | scan | block (selected : Bool) | discard | place | clean (success : Bool)
  | good | bad
  deriving DecidableEq, Fintype

/- The two exit labels distinguish an empty selected payload from lookup failure. -/
def exit (success : Bool) : Lab := if success then .good else .bad

/- Read the selected payload, discarding temporary stacks on either exit. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy => moveB .table .scratch some id .copy .restore
  | .restore => splitB .scratch .table .work some id id .restore .scan
  | .scan => .peek .work (fun _ o => o.isSome) <| .branch id
      (.peek .cursor (fun _ o => o.isSome) <| .branch id
        (.pop .cursor (fun s _ => s) (.goto fun _ => .block false))
        (.goto fun _ => .block true))
      (.goto fun _ => .clean false)
  | .block selected =>
    Block.read .work .scratch some id (.block selected)
      (if selected then .place else .discard) (.clean false)
  | .discard => cleanS [.scratch] .discard .scan
  | .place => moveB .scratch .output some id .place (.clean true)
  | .clean success => cleanS [.work, .cursor, .scratch] (.clean success) (exit success)
  | .good | .bad => .halt

/- The contents of each of the five stacks, top first. -/
def st (table work cursor scratch output : List Bool) : K → List Bool
  | .table => table
  | .work => work
  | .cursor => cursor
  | .scratch => scratch
  | .output => output

/- Canonical concatenation of individually delimited payloads. -/
def frames (xs : List (List Bool)) : List Bool := (xs.map delimit).flatten

/- Lookup's exact stack layout at either exit. A successful payload is prepended to an
optional caller output suffix; failure leaves that suffix alone. -/
def result (table : List Bool) (payload : Option (List Bool)) (out : List Bool) :
    TM2.Cfg (fun _ : K => Bool) Lab Bool :=
  ⟨some (exit payload.isSome), false, st table [] [] [] (payload.getD [] ++ out)⟩

private theorem copy_run (table cursor out : List Bool) (v : Bool) :
    Run prog (2 * table.length + 2) ⟨some .copy, v, st table [] cursor [] out⟩
      ⟨some .scan, false, st table table cursor [] out⟩ := by
  let S := st table [] cursor [] out
  obtain ⟨T, hr, ht, hs, hw, hk⟩ :=
    copyB_run (M := prog) (a := .table) (b := .work) (t := .scratch)
      (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
      (first := .copy) (second := .restore) (next := .scan) rfl rfl
      (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
      table [] v S (by simp [S, st]) rfl rfl
  have he : T = st table table cursor [] out := by
    funext k
    cases k with
    | table => exact ht
    | work => simpa [S, st] using hw
    | cursor => exact hk _ (by decide) (by decide) (by decide)
    | scratch => exact hs
    | output => exact hk _ (by decide) (by decide) (by decide)
  rwa [he] at hr

private theorem scan_cons (table p rest cursor out : List Bool) (v : Bool) :
    Run prog 1 ⟨some .scan, v, st table (delimit p ++ rest) cursor [] out⟩
      ⟨some (.block cursor.isEmpty), !cursor.isEmpty,
        st table (delimit p ++ rest) cursor.tail [] out⟩ := by
  apply Run.single
  cases cursor with
  | nil => cases p <;> rfl
  | cons b bs =>
    let S := st table (delimit p ++ rest) (b :: bs) [] out
    have he : TM2.stepAux (prog .scan) v S =
        ⟨some (.block false), true, update S .cursor bs⟩ := by
      cases p <;> rfl
    rw [he]
    change (⟨some (.block false), true, update S .cursor bs⟩ :
      TM2.Cfg (fun _ : K => Bool) Lab Bool) =
      ⟨some (.block false), true, st table (delimit p ++ rest) bs [] out⟩
    congr 1
    funext k
    cases k <;> rfl

private theorem read_frame (table p rest cursor out : List Bool) (selected v : Bool) :
    Run prog (p.length + 1)
      ⟨some (.block selected), v, st table (delimit p ++ rest) cursor [] out⟩
      ⟨some (if selected then .place else .discard), false,
        st table rest cursor p.reverse out⟩ := by
  let S := st table (delimit p ++ rest) cursor [] out
  obtain ⟨T, hr, hw, hs, hk⟩ := Block.run_delimit
    (M := prog) (a := .work) (b := .scratch) (d := some) (g := id)
    (self := .block selected) (good := if selected then .place else .discard)
    (bad := .clean false) rfl (by decide) id (fun _ => rfl) p rest v S (by simp [S, st])
  have he : T = st table rest cursor p.reverse out := by
    funext k
    cases k with
    | table => exact hk _ (by decide) (by decide)
    | work => exact hw
    | cursor => exact hk _ (by decide) (by decide)
    | scratch => simpa [S, st] using hs
    | output => exact hk _ (by decide) (by decide)
  rwa [he] at hr

private theorem discard_run (table rest cursor scratch out : List Bool) (v : Bool) :
    RunLe prog (scratch.length + 1)
      ⟨some .discard, v, st table rest cursor scratch out⟩
      ⟨some .scan, false, st table rest cursor [] out⟩ := by
  let S := st table rest cursor scratch out
  have hr := clean_run (M := prog) (ks := [K.scratch]) (self := .discard) (next := .scan)
    rfl (by simp) scratch.length v S (by
      intro k hk
      simp only [List.mem_singleton] at hk
      subst k
      rfl)
  have hS : (fun k => if k ∈ [K.scratch] then [] else S k) = st table rest cursor [] out := by
    funext k
    cases k <;> simp [S, st]
  rwa [hS] at hr

private theorem place_run (table rest p out : List Bool) (v : Bool) :
    ∃ w, Run prog (p.length + 1)
      ⟨some .place, v, st table rest [] p.reverse out⟩
      ⟨some (.clean true), w, st table rest [] [] (p ++ out)⟩ := by
  let S := st table rest [] p.reverse out
  obtain ⟨w, T, hr, hs, ho, hk⟩ := moveB_run
    (M := prog) (a := .scratch) (b := .output) (d := some) (g := id)
    (self := .place) (next := .clean true) rfl (by decide) p.reverse p.reverse [] v S
    (by simp [S, st]) rfl rfl
  have he : T = st table rest [] [] (p ++ out) := by
    funext k
    cases k with
    | table => exact hk _ (by decide) (by decide)
    | work => exact hk _ (by decide) (by decide)
    | cursor => exact hk _ (by decide) (by decide)
    | scratch => exact hs
    | output => simpa [S, st] using ho
  exact ⟨w, by simpa [he] using hr⟩

private theorem cleanup_run (table rest cursor scratch out : List Bool) (v success : Bool) :
    RunLe prog (rest.length + cursor.length + scratch.length + 1)
      ⟨some (.clean success), v, st table rest cursor scratch out⟩
      ⟨some (exit success), false, st table [] [] [] out⟩ := by
  let S := st table rest cursor scratch out
  have hr := clean_run (M := prog) (ks := [K.work, .cursor, .scratch])
    (self := .clean success) (next := exit success) rfl (by decide)
    (rest.length + cursor.length + scratch.length) v S (by
      intro k hk
      cases k <;> simp_all [S, st] <;> omega)
  have hS : (fun k => if k ∈ [K.work, .cursor, .scratch] then [] else S k) =
      st table [] [] [] out := by
    funext k
    cases k <;> simp [S, st]
  rwa [hS] at hr

private theorem scan_run (table : List Bool) (ps : List (List Bool))
    (cursor out : List Bool) (v : Bool) :
    RunLe prog (3 * (frames ps).length + cursor.length + 2)
      ⟨some .scan, v, st table (frames ps) cursor [] out⟩
      (result table ps[cursor.length]? out) := by
  induction ps generalizing cursor v with
  | nil =>
    have first : Run prog 1 ⟨some .scan, v, st table [] cursor [] out⟩
        ⟨some (.clean false), false, st table [] cursor [] out⟩ := Run.single rfl
    have hr := (first.le le_rfl).trans (cleanup_run table [] cursor [] out false false)
    exact hr.mono (by simp [frames]; omega)
  | cons p ps ih =>
    cases cursor with
    | nil =>
      have hScan := scan_cons table p (frames ps) [] out v
      have hRead := read_frame table p (frames ps) [] out true false
      obtain ⟨w, hPlace⟩ := place_run table (frames ps) p out false
      have hClean := cleanup_run table (frames ps) [] [] (p ++ out) w true
      have hr := ((hScan.trans hRead |>.trans hPlace).le le_rfl).trans hClean
      refine hr.mono ?_
      simp only [frames, List.map_cons, List.flatten_cons, List.length_append, length_delimit,
        List.length_nil, Nat.add_zero]
      omega
    | cons b bs =>
      have hScan := scan_cons table p (frames ps) (b :: bs) out v
      have hRead := read_frame table p (frames ps) bs out false true
      have hDiscard := discard_run table (frames ps) bs p.reverse out false
      have hr := (((hScan.trans hRead).le le_rfl).trans hDiscard).trans (ih bs false)
      refine hr.mono ?_
      simp only [frames, List.map_cons, List.flatten_cons, List.length_append, length_delimit,
        List.length_cons, List.length_reverse]
      omega

/- Exact indexed lookup on an arbitrary concatenation of complete frames. No bound on
payload values is needed. Each cursor symbol counts as one unary unit; a cursor longer
than the table selects no payload. The original table and output suffix are preserved. -/
theorem run_frames (ps : List (List Bool)) (cursor out : List Bool) (v : Bool) :
    RunLe prog (5 * (frames ps).length + cursor.length + 4)
      ⟨some .copy, v, st (frames ps) [] cursor [] out⟩
      (result (frames ps) ps[cursor.length]? out) := by
  have hr := ((copy_run (frames ps) cursor out v).le le_rfl).trans
    (scan_run (frames ps) ps cursor out false)
  exact hr.mono (by omega)

/- A successful structural parse suffices, even when the payloads are not canonical Nat
encodings. The returned payload is exactly the stored bit word, not a normalization of it. -/
theorem run_parsed {table : List Bool} {ps : List (List Bool)}
    (h : undelimitBlocks table = some ps) (cursor out : List Bool) (v : Bool) :
    RunLe prog (5 * table.length + cursor.length + 4)
      ⟨some .copy, v, st table [] cursor [] out⟩ (result table ps[cursor.length]? out) := by
  have he : table = frames ps := blocks_decode_sound h
  rw [he]
  exact run_frames ps cursor out v

/- Exact canonical `List Nat` interface, with index `i` encoded as `i` copies of `true`.
Only the selected Nat's canonical payload is emitted, without its list-element delimiter.
Out-of-bounds returns `.bad` and makes no change to `out`. -/
theorem run_nat (table : List Nat) (i : ℕ) (out : List Bool) (v : Bool) :
    RunLe prog (5 * (bitEncode table).length + i + 4)
      ⟨some .copy, v, st (bitEncode table) [] (List.replicate i true) [] out⟩
      (result (bitEncode table) (table[i]?.map bitEncode) out) := by
  have h := run_frames (table.map bitEncode) (List.replicate i true) out v
  have hEncode : frames (table.map bitEncode) = bitEncode table := rfl
  simpa only [hEncode, List.length_replicate, List.getElem?_map] using h

/- An out-of-bounds cursor reaches `.bad` with source and output unchanged. -/
theorem run_nat_outOfBounds (table : List Nat) (i : ℕ) (hi : table.length ≤ i)
    (out : List Bool) (v : Bool) :
    RunLe prog (5 * (bitEncode table).length + i + 4)
      ⟨some .copy, v, st (bitEncode table) [] (List.replicate i true) [] out⟩
      ⟨some .bad, false, st (bitEncode table) [] [] [] out⟩ := by
  have hr := run_nat table i out v
  rw [List.getElem?_eq_none hi] at hr
  exact hr

/- The common permutation-table instance: the output is the canonical binary encoding
of `p i`, and the table is ready for another call. -/
theorem run_permutation {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) (out : List Bool)
    (v : Bool) :
    let table := List.ofFn fun j => (p j).val
    RunLe prog (5 * (bitEncode table).length + i.val + 4)
      ⟨some .copy, v, st (bitEncode table) [] (List.replicate i.val true) [] out⟩
      ⟨some .good, false, st (bitEncode table) [] [] [] (bitEncode (p i).val ++ out)⟩ := by
  let table := List.ofFn fun j => (p j).val
  have hr := run_nat table i.val out v
  have hi : table[i.val]? = some (p i).val := by simp [table, i.isLt]
  rw [hi] at hr
  exact hr

/- Indexed lookup as a finite component of the generic host. -/
abbrev component : Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := [.table, .work, .cursor, .scratch, .output]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

/- The canonical lookup's exact result and cleanup lift through any stack and label
embedding, without changing any caller stack outside the five-stack workspace. -/
theorem run_nat_embedded {J L : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → L) {M : L → TM2.Stmt Γ L Bool}
    (hm : Embeds E φ prog M) (table : List Nat) (i : ℕ) (out : List Bool) (v : Bool)
    (S : ∀ j, List (Γ j))
    (hS : Agree E (st (bitEncode table) [] (List.replicate i true) [] out) S) :
    ∃ T, RunLe M (5 * (bitEncode table).length + i + 4) ⟨some (φ .copy), v, S⟩
      ⟨some (φ (exit (table[i]?.map bitEncode).isSome)), false, T⟩ ∧
      Agree E (st (bitEncode table) [] [] [] ((table[i]?.map bitEncode).getD [] ++ out)) T ∧
      Frame E S T :=
  runLe_embed φ hm (run_nat table i out v) hS

end Cslib.Complexity.PolynomialEncoding.IndexedLookup
