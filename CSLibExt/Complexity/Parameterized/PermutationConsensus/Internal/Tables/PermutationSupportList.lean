/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationTableCompose
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Ordered support of a canonical permutation table -/

namespace Cslib.Complexity.PermutationSupportList

open Turing Function Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.DensestKSubgraph.Internal
open PermutationOrbitMinimum (table unary)
open PermutationTableCompose (encodeRow encodeRow_cons encodeRow_length_le)

/- Moved labels in ascending index order, expressed as natural numbers. -/
def supportValues {n : ℕ} (q : Equiv.Perm (Fin n)) : List Nat :=
  ((List.finRange n).filter fun i => decide (q i ≠ i)).map Fin.val

/- Keep the original table and unary degree separate from the scan and emission stacks. -/
inductive K | source | degree | scan | temp | emission | acc | output | order (k : KeepOrder.K)
  deriving DecidableEq, Fintype

/- Scan, compare, and emit only on inequality, then advance the binary index. -/
inductive Lab | copy | restore | loop | split (l : PairSplit.Lab) | cmp (l : KeepOrder.Lab)
  | clear (moved : Bool) | copyIndex | backIndex | emit | inc | incBack | clearIndex | flush
  | done | bad
  deriving DecidableEq, Fintype

abbrev candidate : K := .order (.word .a)
abbrev index : K := .order (.word .b)

def splitKeys : ClosestValidityTools.SplitKeys K where
  src := .scan
  dst := candidate
  tmp := .temp
  sd := by decide
  st := by decide
  dt := by decide

def splitLabel : PairSplit.Lab → Lab
  | .good => .cmp (.copy .a)
  | .bad => .bad
  | l => .split l

def cmpEmb : SEmb (fun _ : KeepOrder.K => Bool) (fun _ : K => Bool) where
  e := .order
  inj _ _ h := K.order.inj h
  ι _ := Equiv.refl Bool

def cmpLabel : KeepOrder.Lab → Lab
  | .done .eq => .clear false
  | .done .lt | .done .gt => .clear true
  | l => .cmp l

/- Copy the source once, then clear the binary index and reverse the output at the end. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy => moveB .source .temp some id .copy .restore
  | .restore => splitB .temp .source .scan some id id .restore .loop
  | .loop => .peek .scan (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .split .read) (.goto fun _ => .clearIndex)
  | .split l => mapS splitKeys.emb splitLabel (PairSplit.prog l)
  | .cmp l => mapS cmpEmb cmpLabel (KeepOrder.prog l)
  | .clear b => cleanS [candidate] (.clear b) (if b then .copyIndex else .inc)
  | .copyIndex => moveB index .temp some id .copyIndex .backIndex
  | .backIndex => splitB .temp index .emission some id id .backIndex .emit
  | .emit => emitFrame .emission .acc some id .emit .inc
  | .inc => ClosestBinarySucc.carry index .temp .inc .incBack
  | .incBack => moveB .temp index some id .incBack .loop
  | .clearIndex => cleanS [index] .clearIndex .flush
  | .flush => moveB .acc .output some id .flush .done
  | .done | .bad => .halt

private theorem embeds_split : Embeds splitKeys.emb splitLabel PairSplit.prog prog := by
  intro l
  cases l with
  | read | copy => exact .inl rfl
  | good | bad => exact .inr rfl

private theorem embeds_cmp : Embeds cmpEmb cmpLabel KeepOrder.prog prog := by
  intro l
  cases l with
  | copy | restore | cmp => exact .inl rfl
  | done b => exact .inr rfl

/- Source, degree, scan tail, current entry, counter, pending emission, accumulator, and output. -/
def st (src deg scan elem key emit acc out : List Bool) : K → List Bool
  | .source => src
  | .degree => deg
  | .scan => scan
  | .temp => []
  | .emission => emit
  | .acc => acc
  | .output => out
  | .order k => KeepOrder.st elem key [] [] k

/- Only the canonical source table, unary degree and optional output suffix are live. -/
def boundary {n : ℕ} (q : Equiv.Perm (Fin n)) (out : List Bool) : K → List Bool :=
  st (table q) (unary n) [] [] [] [] [] out

private theorem copy_run (x deg out : List Bool) (v : Bool) :
    RunLe prog (2 * x.length + 2) ⟨some .copy, v, st x deg [] [] [] [] [] out⟩
      ⟨some .loop, false, st x deg x [] [] [] [] out⟩ := by
  let S := st x deg [] [] [] [] [] out
  have hr := ClosestValidityTools.copy_run (M := prog) (a := .source) (b := .scan) (t := .temp)
    (first := .copy) (second := .restore) (next := .loop) rfl rfl
    (by decide) (by decide) (by decide) S v rfl
  have he : update S .scan (S .source ++ S .scan) = st x deg x [] [] [] [] out := by
    funext j
    cases j <;> simp [S, st]
  rwa [he] at hr

private theorem compare_run (x deg rest acc out : List Bool) (a k : ℕ) (v : Bool) :
    ∃ w, RunLe prog (5 * a.size + 3 * k.size + 8)
      ⟨some .loop, v, st x deg (delimit (encodeNat a) ++ rest) [] (encodeNat k) [] acc out⟩
      ⟨some (.clear (decide (a ≠ k))), w,
        st x deg rest (encodeNat a) (encodeNat k) [] acc out⟩ := by
  let S := st x deg (delimit (encodeNat a) ++ rest) [] (encodeNat k) [] acc out
  let T := st x deg rest (encodeNat a) (encodeNat k) [] acc out
  have h₀ : Run prog 1 ⟨some .loop, v, S⟩ ⟨some (.split .read), true, S⟩ := by
    apply Run.single
    unfold S
    cases encodeNat a <;> rfl
  obtain ⟨u, h₁⟩ := ClosestValidityTools.split_run splitKeys splitLabel embeds_split
    (encodeNat a) rest S true rfl rfl
  have he : update (update S .scan rest) candidate (encodeNat a ++ S candidate) = T := by
    funext j
    cases j with
    | order j => cases j with
      | temp => rfl
      | word z | work z => cases z <;> simp [S, T, st, KeepOrder.st]
    | source | degree | scan | temp | emission | acc | output => simp [S, T, st]
  change RunLe prog (2 * (encodeNat a).length + 2) ⟨some (.split .read), true, S⟩
    ⟨some (.cmp (.copy .a)), u, update (update S .scan rest) candidate
      (encodeNat a ++ S candidate)⟩ at h₁
  rw [he, length_encodeNat] at h₁
  obtain ⟨w, hr⟩ := KeepOrder.run a k u
  have hA : Agree cmpEmb (KeepOrder.st (encodeNat a) (encodeNat k) [] []) T :=
    fun _ => (List.map_id _).symm
  have h₂ := ClosestValidityTools.embed_to embeds_cmp hr hA hA (fun _ _ => rfl)
  have hl : cmpLabel (.done (compare a k)) = .clear (decide (a ≠ k)) := by
    cases hc : compare a k with
    | eq => simp [cmpLabel, compare_eq_iff_eq.mp hc]
    | lt => simp [cmpLabel, (compare_lt_iff_lt.mp hc).ne]
    | gt => simp [cmpLabel, (compare_gt_iff_gt.mp hc).ne.symm]
  rw [hl] at h₂
  exact ⟨w, (((h₀.le le_rfl).trans h₁).trans h₂).mono (by omega)⟩

private theorem discard_run (x deg rest acc out : List Bool) (a k : ℕ) (b v : Bool) :
    RunLe prog (a.size + 1)
      ⟨some (.clear b), v, st x deg rest (encodeNat a) (encodeNat k) [] acc out⟩
      ⟨some (if b then .copyIndex else .inc), false,
        st x deg rest [] (encodeNat k) [] acc out⟩ := by
  let S := st x deg rest (encodeNat a) (encodeNat k) [] acc out
  have hr := ClosestValidityTools.clear_run (M := prog) (a := candidate) (self := .clear b)
    (next := if b then .copyIndex else .inc) rfl S v
  have he : update S candidate [] = st x deg rest [] (encodeNat k) [] acc out := by
    funext j
    cases j with
    | order j => cases j with
      | temp => rfl
      | word s | work s => cases s <;> rfl
    | source | degree | scan | temp | emission | acc | output => rfl
  rwa [he, show (S candidate).length = a.size from length_encodeNat a] at hr

private theorem emit_run (x deg rest acc out : List Bool) (k : ℕ) :
    RunLe prog (3 * k.size + 3)
      ⟨some .copyIndex, false, st x deg rest [] (encodeNat k) [] acc out⟩
      ⟨some .inc, false,
        st x deg rest [] (encodeNat k) [] ((delimit (encodeNat k)).reverse ++ acc) out⟩ := by
  let S := st x deg rest [] (encodeNat k) [] acc out
  let T := st x deg rest [] (encodeNat k) (encodeNat k) acc out
  have h₁ := ClosestValidityTools.copy_run (M := prog) (a := index) (b := .emission) (t := .temp)
    (first := .copyIndex) (second := .backIndex) (next := .emit) rfl rfl
    (by decide) (by decide) (by decide) S false rfl
  have he : update S .emission (S index ++ S .emission) = T := by
    funext j
    cases j <;> simp [S, T, st, KeepOrder.st]
  rw [he, show (S index).length = k.size from length_encodeNat k] at h₁
  obtain ⟨U, hr, hs, ho, hf⟩ := emitFrame_run (M := prog) (a := .emission) (b := .acc)
    (d := some) (g := id) (self := .emit) (next := .inc) rfl (by decide) id (fun _ => rfl)
    (encodeNat k) [] false T rfl (by simp [T, st])
  have hU : U = st x deg rest [] (encodeNat k) [] ((delimit (encodeNat k)).reverse ++ acc) out := by
    funext j
    cases j with
    | emission => exact hs
    | acc => simpa [T, st] using ho
    | source | degree | scan | temp | output | order => exact hf _ (by simp) (by simp)
  rw [hU, length_encodeNat] at hr
  exact (h₁.trans (hr.le le_rfl)).mono (by omega)

private theorem update_index (x deg rest elem key emit acc out v : List Bool) :
    update (st x deg rest elem key emit acc out) index v = st x deg rest elem v emit acc out := by
  funext j
  cases j with
  | order j => cases j with
    | temp => rfl
    | word s | work s => cases s <;> rfl
  | source | degree | scan | temp | emission | acc | output => rfl

private theorem inc_run (x deg rest acc out : List Bool) (k : ℕ) :
    ∃ w, RunLe prog (2 * k.size + 2)
      ⟨some .inc, false, st x deg rest [] (encodeNat k) [] acc out⟩
      ⟨some .loop, w, st x deg rest [] (encodeNat (k + 1)) [] acc out⟩ := by
  let S := st x deg rest [] (encodeNat k) [] acc out
  obtain ⟨w, hr⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := index) (t := .temp)
    (self := .inc) (back := .incBack) (next := .loop) rfl rfl (by decide) S false rfl k rfl
  have he : update S index (encodeNat (k + 1)) =
      st x deg rest [] (encodeNat (k + 1)) [] acc out := update_index ..
  rw [he] at hr
  exact ⟨w, hr⟩

private theorem finish_run (x deg acc out : List Bool) (k : ℕ) (v : Bool) :
    ∃ w, RunLe prog (k.size + acc.length + 3)
      ⟨some .loop, v, st x deg [] [] (encodeNat k) [] acc out⟩
      ⟨some .done, w, st x deg [] [] [] [] [] (acc.reverse ++ out)⟩ := by
  let S := st x deg [] [] (encodeNat k) [] acc out
  let T := st x deg [] [] [] [] acc out
  have h₀ : Run prog 1 ⟨some .loop, v, S⟩ ⟨some .clearIndex, false, S⟩ := Run.single rfl
  have h₁ := ClosestValidityTools.clear_run (M := prog) (a := index) (self := .clearIndex)
    (next := .flush) rfl S false
  rw [show update S index [] = T from update_index ..,
    show (S index).length = k.size from length_encodeNat k] at h₁
  obtain ⟨w, h₂⟩ := ClosestValidityTools.move_run (M := prog) (a := .acc) (b := .output)
    (self := .flush) (next := .done) rfl (by decide) T false
  have he : update (update T .acc []) .output ((T .acc).reverse ++ T .output) =
      st x deg [] [] [] [] [] (acc.reverse ++ out) := by
    funext j
    cases j <;> simp [T, st]
  rw [he] at h₂
  exact ⟨w, (((h₀.le le_rfl).trans h₁).trans h₂).mono (by
    change 1 + (k.size + 1) + (acc.length + 1) ≤ _
    omega)⟩

def slotFrame {n : ℕ} (q : Equiv.Perm (Fin n)) (i : Fin n) : List Bool :=
  if q i ≠ i then delimit (encodeNat i.val) else []

/- Uniform bound for one visited table entry, including the possible emitted frame. -/
def roundTime (n : ℕ) : ℕ := 14 * n + 14

private theorem round_run {n : ℕ} (q : Equiv.Perm (Fin n)) (i : Fin n)
    (x rest acc out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (roundTime n)
      ⟨some .loop, v,
        st x (unary n) (delimit (encodeNat (q i).val) ++ rest) [] (encodeNat i.val) [] acc out⟩
      ⟨some .loop, w, st x (unary n) rest [] (encodeNat (i.val + 1)) []
        ((slotFrame q i).reverse ++ acc) out⟩ := by
  let a := (q i).val
  let k := i.val
  obtain ⟨u, h₁⟩ := compare_run x (unary n) rest acc out a k v
  have hsA := BoundedBinaryCursor.size_le_of_le (q i).isLt.le
  have hsK := BoundedBinaryCursor.size_le_of_le i.isLt.le
  have hA : a.size ≤ n := hsA
  have hK : k.size ≤ n := hsK
  by_cases hm : q i = i
  · have he : ¬ a ≠ k := fun hn => hn (congrArg Fin.val hm)
    simp only [he, decide_false] at h₁
    have h₂ := discard_run x (unary n) rest acc out a k false u
    obtain ⟨w, h₃⟩ := inc_run x (unary n) rest acc out k
    have hb : 5 * a.size + 3 * k.size + 8 + (a.size + 1) + (2 * k.size + 2) ≤
        roundTime n := by unfold roundTime; omega
    have hFrame : slotFrame q i = [] := by simp [slotFrame, hm]
    exact ⟨w, by simpa only [hFrame, List.reverse_nil, List.nil_append] using
      ((h₁.trans h₂).trans h₃).mono hb⟩
  · have he : a ≠ k := fun hh => hm (Fin.ext hh)
    rw [show decide (a ≠ k) = true by simp [he]] at h₁
    have h₂ := discard_run x (unary n) rest acc out a k true u
    have h₃ := emit_run x (unary n) rest acc out k
    obtain ⟨w, h₄⟩ := inc_run x (unary n) rest ((delimit (encodeNat k)).reverse ++ acc) out k
    refine ⟨w, ?_⟩
    rw [show slotFrame q i = delimit (encodeNat k) by simp [slotFrame, hm, k]]
    refine (((h₁.trans h₂).trans h₃).trans h₄).mono ?_
    unfold roundTime
    omega

def remaining {n : ℕ} (q : Equiv.Perm (Fin n)) (k : ℕ) : List (Fin n) :=
  ((List.finRange n).drop k).filter fun i => decide (q i ≠ i)

private theorem remainder_cons {n : ℕ} (q : Equiv.Perm (Fin n)) (i : Fin n) :
    encodeRow (remaining q i.val) = slotFrame q i ++ encodeRow (remaining q (i.val + 1)) := by
  have h : (List.finRange n).drop i.val = i :: (List.finRange n).drop (i.val + 1) := by
    have hLen : i.val < (List.finRange n).length := by rw [List.length_finRange]; exact i.isLt
    change (List.ofFn id).drop i.val = i :: (List.ofFn id).drop (i.val + 1)
    change i.val < (List.ofFn (id : Fin n → Fin n)).length at hLen
    rw [List.drop_eq_getElem_cons hLen, List.getElem_ofFn]
    rfl
  unfold remaining
  rw [h, List.filter_cons]
  by_cases hi : q i = i <;> simp [hi, slotFrame]

private theorem scan_run {n : ℕ} (q : Equiv.Perm (Fin n)) :
    ∀ (r k : ℕ) (acc out : List Bool) (v : Bool), k + r = n →
      ∃ w, RunLe prog (r * roundTime n + acc.length + (encodeRow (remaining q k)).length + n + 3)
        ⟨some .loop, v, st (table q) (unary n) (encodeRow ((List.ofFn q).drop k))
          [] (encodeNat k) [] acc out⟩
        ⟨some .done, w, boundary q (acc.reverse ++ encodeRow (remaining q k) ++ out)⟩ := by
  intro r
  induction r with
  | zero =>
    intro k acc out v hk
    have he : k = n := by omega
    subst k
    have hr : (List.ofFn q).drop n = [] := List.drop_eq_nil_of_le (by simp)
    have hs : remaining q n = [] := by simp [remaining, List.drop_eq_nil_of_le]
    obtain ⟨w, h₀⟩ := finish_run (table q) (unary n) acc out n v
    have hSize := BoundedBinaryCursor.size_le_of_le (show n ≤ n from le_rfl)
    refine ⟨w, ?_⟩
    simp only [hr, hs, PermutationTableCompose.encodeRow_nil, List.append_nil, Nat.zero_mul,
      Nat.zero_add, List.length_nil, Nat.add_zero, boundary]
    exact h₀.mono (by omega)
  | succ r ih =>
    intro k acc out v hk
    let i : Fin n := ⟨k, by omega⟩
    let front := slotFrame q i
    have hRow : (List.ofFn q).drop k = q i :: (List.ofFn q).drop (k + 1) := by
      have hl : k < (List.ofFn q).length := by rw [List.length_ofFn]; omega
      rw [List.drop_eq_getElem_cons hl, List.getElem_ofFn]
    have hFrame : encodeRow (remaining q k) = front ++ encodeRow (remaining q (k + 1)) :=
      remainder_cons q i
    obtain ⟨w, h₁⟩ := round_run q i (table q) (encodeRow ((List.ofFn q).drop (k + 1))) acc out v
    obtain ⟨u, h₂⟩ := ih (k + 1) (front.reverse ++ acc) out w (by omega)
    have hOrder : (front.reverse ++ acc).reverse ++ encodeRow (remaining q (k + 1)) ++ out =
        acc.reverse ++ encodeRow (remaining q k) ++ out := by simp [hFrame, List.append_assoc]
    rw [hOrder] at h₂
    rw [hRow, encodeRow_cons]
    refine ⟨u, (h₁.trans h₂).mono ?_⟩
    simp only [hFrame, List.length_append, List.length_reverse, Nat.add_mul, Nat.one_mul]
    omega

/- Polynomial bound for one source copy, all entry visits and one output reversal. -/
def time (n bits : ℕ) : ℕ := 2 * bits + n * roundTime n + n * (2 * n + 1) + n + 5

/- Exact canonical ordered support, prepended to an optional output suffix. -/
theorem run_append {n : ℕ} (q : Equiv.Perm (Fin n)) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (time n (table q).length) ⟨some .copy, v, boundary q out⟩
      ⟨some .done, w, boundary q (bitEncode (supportValues q) ++ out)⟩ := by
  have hTable : encodeRow (List.ofFn q) = table q := by
    simp [encodeRow, table, List.map_ofFn, Function.comp_def]
  have hOut : encodeRow (remaining q 0) = bitEncode (supportValues q) := rfl
  have h₁ := copy_run (table q) (unary n) out v
  obtain ⟨w, h₂⟩ := scan_run q n 0 [] out false (Nat.zero_add _)
  simp only [List.drop_zero, hTable, hOut, List.length_nil, Nat.add_zero,
    List.reverse_nil, List.nil_append] at h₂
  have hSize := encodeRow_length_le (remaining q 0)
  rw [hOut] at hSize
  have hn : (remaining q 0).length ≤ n := by
    unfold remaining
    rw [List.drop_zero]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have hBound := hSize.trans (Nat.mul_le_mul_right (2 * n + 1) hn)
  refine ⟨w, (h₁.trans h₂).mono ?_⟩
  unfold time
  omega

/- Fresh-output specialization. -/
theorem run {n : ℕ} (q : Equiv.Perm (Fin n)) (v : Bool) :
    ∃ w, RunLe prog (time n (table q).length) ⟨some .copy, v, boundary q []⟩
      ⟨some .done, w, boundary q (bitEncode (supportValues q))⟩ := by
  simpa only [List.append_nil] using run_append q [] v

/- Exact embedding: all unrelated stacks are preserved, all private stacks are empty. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A)
    {M : A → TM2.Stmt Γ A Bool} (hm : Embeds E φ prog M)
    {n : ℕ} (q : Equiv.Perm (Fin n)) (out : List Bool) (v : Bool)
    (S : ∀ j, List (Γ j)) (hS : Agree E (boundary q out) S) :
    ∃ w T, RunLe M (time n (table q).length) ⟨some (φ .copy), v, S⟩
      ⟨some (φ .done), w, T⟩ ∧
      Agree E (boundary q (bitEncode (supportValues q) ++ out)) T ∧ Frame E S T := by
  obtain ⟨w, hr⟩ := run_append q out v
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed φ hm hr hS
  exact ⟨w, T, ht, ha, hf⟩

end Cslib.Complexity.PermutationSupportList
