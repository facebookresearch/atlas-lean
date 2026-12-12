/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationTableInverse
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestBlockRelative
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Evaluate one entry of a sparse permutation extension -/

namespace Cslib.Complexity.SparsePermutationEntry

open Turing Function Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding
open PermutationOrbitMinimum (table unary)
open PermutationTableInverse

/- The position search, bounded cursor and indexed lookup have disjoint private stacks. -/
inductive K | slots | tableA | index | temp | find (k : FindPosition.K)
  | cursor (k : BoundedBinaryCursor.K) | lookup (k : IndexedLookup.K)
  deriving DecidableEq, Fintype

/- The first indexed lookup reads the slot permutation; the second reads the injection. -/
inductive Lab | find (l : FindPosition.Lab) | fuel (second : Bool) | fuelBack (second : Bool)
  | cursor (second : Bool) (l : BoundedBinaryCursor.Lab) | clear (second : Bool)
  | lookup (second : Bool) (l : IndexedLookup.Lab) | miss | copyQuery | restoreQuery | done | bad
  deriving DecidableEq, Fintype

/- Input label, unchanged on both paths. -/
abbrev query : K := .find FindPosition.target

/- The search position becomes the input to the first lookup and the final binary output. -/
abbrev value : K := .find .position

abbrev labelTable : K := .find .source
abbrev fuelStack : K := .cursor .fuel

def finderEmb : SEmb (fun _ : FindPosition.K => Bool) (fun _ : K => Bool) where
  e := .find
  inj _ _ h := K.find.inj h
  ι _ := Equiv.refl Bool

def finderLabel : FindPosition.Lab → Lab
  | .done => .fuel false
  | .bad => .miss
  | l => .find l

def cursorKey (k : BoundedBinaryCursor.K) : K :=
  if k = .count then .index else if k = BoundedBinaryCursor.keyStack then value else .cursor k

def cursorEmb : SEmb (fun _ : BoundedBinaryCursor.K => Bool) (fun _ : K => Bool) where
  e := cursorKey
  inj a b h := by
    by_cases ha : a = .count <;> by_cases hb : b = .count <;>
      by_cases hc : a = BoundedBinaryCursor.keyStack <;>
      by_cases hd : b = BoundedBinaryCursor.keyStack <;> simp_all [cursorKey]
  ι _ := Equiv.refl Bool

def cursorLabel (s : Bool) : BoundedBinaryCursor.Lab → Lab
  | .done true => .clear s
  | .done false => .bad
  | l => .cursor s l

def lookupKey (s : Bool) : IndexedLookup.K → K
  | .table => if s then labelTable else .tableA
  | .cursor => .index
  | .output => value
  | k => .lookup k

def lookupEmb (s : Bool) : SEmb (fun _ : IndexedLookup.K => Bool) (fun _ : K => Bool) where
  e := lookupKey s
  inj a b h := by cases s <;> cases a <;> cases b <;> simp_all [lookupKey]
  ι _ := Equiv.refl Bool

def lookupLabel (s : Bool) : IndexedLookup.Lab → Lab
  | .good => if s then .done else .fuel true
  | .bad => .bad
  | l => .lookup s l

/- Compute the sparse extension image of one ambient label. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .find l => mapS finderEmb finderLabel (FindPosition.prog l)
  | .fuel s => moveB .slots .temp some id (.fuel s) (.fuelBack s)
  | .fuelBack s => splitB .temp .slots fuelStack some id id (.fuelBack s) (.cursor s .loop)
  | .cursor s l => mapS cursorEmb (cursorLabel s) (BoundedBinaryCursor.prog l)
  | .clear s => cleanS [value] (.clear s) (.lookup s .copy)
  | .lookup s l => mapS (lookupEmb s) (lookupLabel s) (IndexedLookup.prog l)
  | .miss => cleanS [value] .miss .copyQuery
  | .copyQuery => moveB query .temp some id .copyQuery .restoreQuery
  | .restoreQuery => splitB .temp query value some id id .restoreQuery .done
  | .done | .bad => .halt

private theorem embeds_finder : Embeds finderEmb finderLabel FindPosition.prog prog := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | copy | restore | loop | split | cmp | miss | inc | incBack | hit => exact .inl rfl

private theorem embeds_cursor (s : Bool) :
    Embeds cursorEmb (cursorLabel s) BoundedBinaryCursor.prog prog := by
  intro l
  cases l with
  | done b => exact .inr rfl
  | loop | cmp | bump | inc | back | clean => exact .inl rfl

private theorem embeds_lookup (s : Bool) :
    Embeds (lookupEmb s) (lookupLabel s) IndexedLookup.prog prog := by
  intro l
  cases l with
  | good | bad => exact .inr rfl
  | copy | restore | scan | block | discard | place | clean => exact .inl rfl

/- Exact stack layout. Only `fuel` and `idx` are live between conversion phases. -/
def st (a labels degree x key idx fuel : List Bool) : K → List Bool
  | .tableA => a
  | .slots => degree
  | .index => idx
  | .temp => []
  | .find j => FindPosition.st labels [] [] x key j
  | .cursor j => if j = .fuel then fuel else []
  | .lookup _ => []

/- Input and output boundary: the two tables, unary slot count, query, and binary result. -/
def boundary {k m : ℕ} (a : Equiv.Perm (Fin k)) (ι : Fin k ↪ Fin m)
    (x : Fin m) (out : List Bool) : K → List Bool :=
  st (table a) (FindPosition.injectionTable ι) (unary k) (encodeNat x.val) out [] []

private theorem set_value (a l d x key idx fuel y : List Bool) :
    update (st a l d x key idx fuel) value y = st a l d x y idx fuel := by
  funext j
  cases j with
  | find j => cases j <;> rfl
  | slots | tableA | index | temp | cursor | lookup => rfl

private theorem cursor_run (a l x : List Bool) {k j : ℕ} (hj : j < k) (s : Bool) :
    RunLe prog (2 * k + 2 + BoundedBinaryCursor.time k j.size)
      ⟨some (.fuel s), false, st a l (unary k) x (encodeNat j) [] []⟩
      ⟨some (.clear s), false, st a l (unary k) x (encodeNat j) (unary j) []⟩ := by
  let S := st a l (unary k) x (encodeNat j) [] []
  let T := st a l (unary k) x (encodeNat j) [] (unary k)
  let U := st a l (unary k) x (encodeNat j) (unary j) []
  have h₁ := ClosestValidityTools.copy_run (M := prog) (a := .slots) (b := fuelStack)
    (t := .temp) (first := .fuel s) (second := .fuelBack s) (next := .cursor s .loop)
    rfl rfl (by decide) (by decide) (by decide) S false rfl
  have he : update S fuelStack (S .slots ++ S fuelStack) = T := by
    funext z
    cases z with
    | cursor z => by_cases h : z = .fuel <;> simp [S, T, st, h]
    | slots | tableA | index | temp | find | lookup => rfl
  rw [he, show (S .slots).length = k from List.length_replicate] at h₁
  have hT : Agree cursorEmb (BoundedBinaryCursor.input k j) T := by
    intro z
    cases z with
    | fuel | count => simp [T, cursorEmb, cursorKey, st, BoundedBinaryCursor.input,
        BoundedBinaryCursor.layout]
    | order z => cases z with
      | temp => rfl
      | work c => cases c <;> rfl
      | word c => cases c <;> simp [T, cursorEmb, cursorKey, st, FindPosition.st,
          BoundedBinaryCursor.input, BoundedBinaryCursor.layout,
          DensestKSubgraph.Internal.KeepOrder.st]
  have hU : Agree cursorEmb (BoundedBinaryCursor.result j true) U := by
    intro z
    cases z with
    | fuel | count => simp [U, cursorEmb, cursorKey, st, BoundedBinaryCursor.result,
        BoundedBinaryCursor.layout]
    | order z => cases z with
      | temp => rfl
      | work c => cases c <;> rfl
      | word c => cases c <;> simp [U, cursorEmb, cursorKey, st, FindPosition.st,
          BoundedBinaryCursor.result, BoundedBinaryCursor.layout,
          DensestKSubgraph.Internal.KeepOrder.st]
  have hf : Frame cursorEmb T U := by
    intro z hz
    cases z with
    | index => exact False.elim (hz .count rfl)
    | cursor c =>
      have h : c ≠ .fuel := fun he' => hz .fuel (by rw [he']; rfl)
      simp [T, U, st, h]
    | slots | tableA | temp | find | lookup => rfl
  have hr := BoundedBinaryCursor.run k j false
  rw [show decide (j < k) = true by simp [hj]] at hr
  exact h₁.trans (ClosestValidityTools.embed_to (embeds_cursor s) hr hT hU hf)

private theorem lookup_run (a l x : List Bool) {k : ℕ} (j : Fin k) (s : Bool)
    (row : List Nat) (q : ℕ) (hword : (if s then l else a) = bitEncode row)
    (hq : row[j.val]? = some q) :
    RunLe prog (j.val.size + 1 + (5 * (bitEncode row).length + j.val + 4))
      ⟨some (.clear s), false, st a l (unary k) x (encodeNat j.val) (unary j.val) []⟩
      ⟨some (if s then .done else .fuel true), false, st a l (unary k) x (encodeNat q) [] []⟩ := by
  let S := st a l (unary k) x (encodeNat j.val) (unary j.val) []
  let T := st a l (unary k) x [] (unary j.val) []
  let U := st a l (unary k) x (encodeNat q) [] []
  have h₁ := ClosestValidityTools.clear_run (M := prog) (a := value) (self := .clear s)
    (next := .lookup s .copy) rfl S false
  have hs : (S value).length = j.val.size := length_encodeNat _
  rw [show update S value [] = T from set_value .., hs] at h₁
  have hT : Agree (lookupEmb s) (IndexedLookup.st (bitEncode row) [] (unary j.val) [] []) T := by
    intro z
    cases s <;> cases z <;>
      simp_all [T, lookupEmb, lookupKey, st, IndexedLookup.st, FindPosition.st]
  have hU : Agree (lookupEmb s) (IndexedLookup.st (bitEncode row) [] [] [] (encodeNat q)) U := by
    intro z
    cases s <;> cases z <;>
      simp_all [U, lookupEmb, lookupKey, st, IndexedLookup.st, FindPosition.st]
  have hf : Frame (lookupEmb s) T U := by
    intro z hz
    cases z with
    | index => exact False.elim (hz .cursor rfl)
    | find j => cases j with
      | position => exact False.elim (hz .output rfl)
      | source | scan | temp | order => rfl
    | slots | tableA | temp | cursor | lookup => rfl
  have hr := IndexedLookup.run_nat row j.val [] false
  rw [hq] at hr
  change RunLe IndexedLookup.prog (5 * (bitEncode row).length + j.val + 4)
    ⟨some .copy, false, IndexedLookup.st (bitEncode row) [] (unary j.val) [] []⟩
    ⟨some .good, false, IndexedLookup.st (bitEncode row) [] [] [] (bitEncode q ++ [])⟩ at hr
  rw [bitEncode_nat, List.append_nil] at hr
  exact h₁.trans (ClosestValidityTools.embed_to (embeds_lookup s) hr hT hU hf)

def pipeTime (k bits : ℕ) : ℕ := BoundedBinaryCursor.time k k + 4 * k + 5 * bits + 7

private theorem pipe_run (a l x : List Bool) {k : ℕ} (j : Fin k) (s : Bool)
    (row : List Nat) (q : ℕ) (hword : (if s then l else a) = bitEncode row)
    (hq : row[j.val]? = some q) :
    RunLe prog (pipeTime k (bitEncode row).length)
      ⟨some (.fuel s), false, st a l (unary k) x (encodeNat j.val) [] []⟩
      ⟨some (if s then .done else .fuel true), false, st a l (unary k) x (encodeNat q) [] []⟩ := by
  have h₁ := cursor_run a l x j.isLt s
  have h₂ := lookup_run a l x j s row q hword hq
  have hs := BoundedBinaryCursor.size_le_of_le j.isLt.le
  have hm := Nat.mul_le_mul_left k
    (show BoundedBinaryCursor.roundTime k j.val.size ≤ BoundedBinaryCursor.roundTime k k by
      unfold BoundedBinaryCursor.roundTime
      omega)
  exact (h₁.trans h₂).mono (by simp only [pipeTime, BoundedBinaryCursor.time]; omega)

private theorem miss_run (a l d : List Bool) (x k : ℕ) :
    RunLe prog (k.size + 1 + (2 * x.size + 2))
      ⟨some .miss, false, st a l d (encodeNat x) (encodeNat k) [] []⟩
      ⟨some .done, false, st a l d (encodeNat x) (encodeNat x) [] []⟩ := by
  let S := st a l d (encodeNat x) (encodeNat k) [] []
  let T := st a l d (encodeNat x) [] [] []
  have h₁ := ClosestValidityTools.clear_run (M := prog) (a := value) (self := .miss)
    (next := .copyQuery) rfl S false
  have hLen : (S value).length = k.size := length_encodeNat _
  rw [show update S value [] = T from set_value .., hLen] at h₁
  have h₂ := ClosestValidityTools.copy_run (M := prog) (a := query) (b := value) (t := .temp)
    (first := .copyQuery) (second := .restoreQuery) (next := .done)
    rfl rfl (by decide) (by decide) (by decide) T false rfl
  have he : T query ++ T value = encodeNat x := List.append_nil _
  have hLen' : (T query).length = x.size := length_encodeNat _
  rw [he, hLen', set_value] at h₂
  exact h₁.trans h₂

/- One ambient entry: bounded position search plus at most two cursor/lookup calls. -/
def time (k m aBits labelBits : ℕ) : ℕ :=
  FindPosition.time m labelBits + pipeTime k aBits + pipeTime k labelBits + 2 * m + k + 4

/- Exact binary image of an arbitrary ambient label in the extended permutation. The
position-search miss returns the original label. Every auxiliary stack is empty at return. -/
theorem run {k m : ℕ} (a : Equiv.Perm (Fin k)) (ι : Fin k ↪ Fin m) (x : Fin m) (v : Bool) :
    RunLe prog (time k m (table a).length (FindPosition.injectionTable ι).length)
      ⟨some (.find .copy), v, boundary a ι x []⟩
      ⟨some .done, false, boundary a ι x (encodeNat (a.viaEmbedding ι x).val)⟩ := by
  let A := table a
  let L := FindPosition.injectionTable ι
  by_cases h : x ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := h
    let j := a i
    let S := boundary a ι (ι i) []
    let T := boundary a ι (ι i) (encodeNat i.val)
    have h₀ := FindPosition.run_injection_found ι i v
    have h₁ := ClosestValidityTools.embed_to (M := prog) embeds_finder h₀ (s := S) (q := T)
      (fun _ => (List.map_id _).symm) (fun _ => (List.map_id _).symm) (by
        intro z hz
        cases z with
        | find y => exact False.elim (hz y rfl)
        | slots | tableA | index | temp | cursor | lookup => rfl)
    let rowA := List.ofFn fun y => (a y).val
    let rowI := List.ofFn fun y => (ι y).val
    have hA : rowA[i.val]? = some j.val := by simp [rowA, j, i.isLt]
    have hI : rowI[j.val]? = some (ι j).val := by simp [rowI, j.isLt]
    have hEnc : L = bitEncode rowI := by
      simp [L, FindPosition.injectionTable, PermutationTableCompose.encodeRow, rowI,
        List.map_ofFn, Function.comp_def]
    have h₂ := pipe_run A L (encodeNat (ι i).val) i false rowA j.val rfl hA
    have h₃ := pipe_run A L (encodeNat (ι i).val) j true rowI (ι j).val hEnc hI
    rw [← hEnc] at h₃
    rw [Equiv.Perm.viaEmbedding_apply]
    refine ((h₁.trans h₂).trans h₃).mono ?_
    change FindPosition.time m L.length + pipeTime k A.length + pipeTime k L.length ≤
      FindPosition.time m L.length + pipeTime k A.length + pipeTime k L.length + 2 * m + k + 4
    omega
  · let S := boundary a ι x []
    let T := boundary a ι x (encodeNat k)
    have h₀ := FindPosition.run_injection_absent ι x h v
    have h₁ := ClosestValidityTools.embed_to (M := prog) embeds_finder h₀ (s := S) (q := T)
      (fun _ => (List.map_id _).symm) (fun _ => (List.map_id _).symm) (by
        intro z hz
        cases z with
        | find y => exact False.elim (hz y rfl)
        | slots | tableA | index | temp | cursor | lookup => rfl)
    have h₂ := miss_run A L (unary k) x.val k
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h]
    have hs := BoundedBinaryCursor.size_le_of_le x.isLt.le
    have hk := BoundedBinaryCursor.size_le_of_le (show k ≤ k from le_rfl)
    refine (h₁.trans h₂).mono ?_
    change FindPosition.time m L.length + (k.size + 1 + (2 * x.val.size + 2)) ≤
      FindPosition.time m L.length + pipeTime k A.length + pipeTime k L.length + 2 * m + k + 4
    omega

end Cslib.Complexity.SparsePermutationEntry
