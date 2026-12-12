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

/-! # Canonical inverse permutation table on Bool stacks

The position finder scans a copy of the table, comparing framed images to an unchanged
binary key and incrementing a binary position on misses. The outer clock queries keys
`0, …, n - 1` and reverses the emitted frame accumulator once to produce standard order.
-/

namespace Cslib.Complexity.PermutationTableInverse

open Turing Function Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.DensestKSubgraph.Internal
open PermutationOrbitMinimum (table unary)
open PermutationTableCompose (encodeRow encodeRow_cons encodeRow_length_le)

private theorem row_ofFn {n : ℕ} (p : Equiv.Perm (Fin n)) :
    encodeRow (List.ofFn p) = table p := by
  simp [encodeRow, table, List.map_ofFn, Function.comp_def]

private theorem row_append {n : ℕ} (as bs : List (Fin n)) :
    encodeRow (as ++ bs) = encodeRow as ++ encodeRow bs := by
  induction as with
  | nil => simp [PermutationTableCompose.encodeRow_nil]
  | cons a as ih => simp [encodeRow_cons, ih, List.append_assoc]

namespace FindPosition

/- Source and scan copy, binary position, scratch, and preserved-key comparator. -/
inductive K | source | scan | position | temp | order (k : KeepOrder.K)
  deriving DecidableEq, Fintype

/- The scanner stops on the first equal image and returns its binary position. -/
inductive Lab
  | copy | restore | loop | split (l : PairSplit.Lab) | cmp (l : KeepOrder.Lab)
  | miss | inc | incBack | hit | done | bad
  deriving DecidableEq, Fintype

/- The unchanged query. -/
abbrev target : K := .order (.word .b)

/- Candidate from the current frame. -/
abbrev candidate : K := .order (.word .a)

/- Use the pinned pair splitter to extract a word in canonical order. -/
def splitKeys : ClosestValidityTools.SplitKeys K where
  src := .scan
  dst := candidate
  tmp := .temp
  sd := by decide
  st := by decide
  dt := by decide

/- Compare after a complete frame; a malformed frame is not a match. -/
def splitLabel : PairSplit.Lab → Lab
  | .good => .cmp (.copy .a)
  | .bad => .bad
  | l => .split l

/- The comparison acts only on the two words and its private workspace. -/
def cmpEmb : SEmb (fun _ : KeepOrder.K => Bool) (fun _ : K => Bool) where
  e := .order
  inj _ _ h := K.order.inj h
  ι _ := Equiv.refl Bool

/- Equal words return the current position; unequal words advance. -/
def cmpLabel : KeepOrder.Lab → Lab
  | .done .eq => .hit
  | .done .lt | .done .gt => .miss
  | l => .cmp l

/- The finite Bool-stack position finder. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy => moveB .source .temp some id .copy .restore
  | .restore => splitB .temp .source .scan some id id .restore .loop
  | .loop => .peek .scan (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .split .read) (.goto fun _ => .bad)
  | .split l => mapS splitKeys.emb splitLabel (PairSplit.prog l)
  | .cmp l => mapS cmpEmb cmpLabel (KeepOrder.prog l)
  | .miss => cleanS [candidate] .miss .inc
  | .inc => ClosestBinarySucc.carry .position .temp .inc .incBack
  | .incBack => moveB .temp .position some id .incBack .loop
  | .hit => cleanS [.scan, candidate] .hit .done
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
  | done o => exact .inr rfl

/- Exact scan workspace; comparison auxiliaries are always empty between calls. -/
def st (source scan elem query pos : List Bool) : K → List Bool
  | .source => source
  | .scan => scan
  | .temp => []
  | .position => pos
  | .order k => KeepOrder.st elem query [] [] k

private theorem copy_run (x q : List Bool) (v : Bool) :
    RunLe prog (2 * x.length + 2) ⟨some .copy, v, st x [] [] q []⟩
      ⟨some .loop, false, st x x [] q []⟩ := by
  let S := st x [] [] q []
  have hr := ClosestValidityTools.copy_run (M := prog) (a := .source) (b := .scan) (t := .temp)
    (first := .copy) (second := .restore) (next := .loop) rfl rfl
    (by decide) (by decide) (by decide) S v rfl
  have he : update S .scan (S .source ++ S .scan) = st x x [] q [] := by
    funext k
    cases k <;> simp [S, st]
  rwa [he] at hr

private theorem compare_run (x rest : List Bool) (a q c : ℕ) (v : Bool) :
    ∃ w, RunLe prog (5 * a.size + 3 * q.size + 8)
      ⟨some .loop, v, st x (delimit (encodeNat a) ++ rest) [] (encodeNat q) (encodeNat c)⟩
      ⟨some (if a = q then .hit else .miss), w,
        st x rest (encodeNat a) (encodeNat q) (encodeNat c)⟩ := by
  let S := st x (delimit (encodeNat a) ++ rest) [] (encodeNat q) (encodeNat c)
  let T := st x rest (encodeNat a) (encodeNat q) (encodeNat c)
  have r₀ : Run prog 1 ⟨some .loop, v, S⟩ ⟨some (.split .read), true, S⟩ := by
    apply Run.single
    unfold S
    cases encodeNat a <;> rfl
  obtain ⟨w, r₁⟩ := ClosestValidityTools.split_run splitKeys splitLabel embeds_split
    (encodeNat a) rest S true rfl rfl
  have he : update (update S .scan rest) candidate (encodeNat a ++ S candidate) = T := by
    funext k
    cases k with
    | source | scan | temp | position => simp [S, T, st]
    | order k => cases k with
      | temp => rfl
      | work s | word s => cases s <;> simp [S, T, st, KeepOrder.st]
  change RunLe prog (2 * (encodeNat a).length + 2) ⟨some (.split .read), true, S⟩
    ⟨some (.cmp (.copy .a)), w, update (update S .scan rest) candidate
      (encodeNat a ++ S candidate)⟩ at r₁
  rw [he, length_encodeNat] at r₁
  obtain ⟨u, hCmp⟩ := KeepOrder.run a q w
  have hT : Agree cmpEmb (KeepOrder.st (encodeNat a) (encodeNat q) [] []) T :=
    fun _ => (List.map_id _).symm
  have hLabel : cmpLabel (.done (compare a q)) = if a = q then .hit else .miss := by
    cases h : compare a q with
    | eq => simp [cmpLabel, compare_eq_iff_eq.mp h]
    | lt => simp [cmpLabel, (compare_lt_iff_lt.mp h).ne]
    | gt => simp [cmpLabel, (compare_gt_iff_gt.mp h).ne.symm]
  have r₂ := ClosestValidityTools.embed_to embeds_cmp hCmp hT hT (fun _ _ => rfl)
  rw [hLabel] at r₂
  exact ⟨u, (((r₀.le le_rfl).trans r₁).trans r₂).mono (by omega)⟩

private theorem miss_run (x rest : List Bool) (a q c : ℕ) (v : Bool) :
    ∃ w, RunLe prog (a.size + 1 + (2 * c.size + 2))
      ⟨some .miss, v, st x rest (encodeNat a) (encodeNat q) (encodeNat c)⟩
      ⟨some .loop, w, st x rest [] (encodeNat q) (encodeNat (c + 1))⟩ := by
  let S := st x rest (encodeNat a) (encodeNat q) (encodeNat c)
  let T := st x rest [] (encodeNat q) (encodeNat c)
  have hr := ClosestValidityTools.clear_run (M := prog) (self := .miss) (next := .inc)
    (a := candidate) rfl S v
  have he : update S candidate [] = T := by
    funext k
    cases k with
    | source | scan | temp | position => rfl
    | order k => cases k with
      | temp => rfl
      | word s | work s => cases s <;> rfl
  have hLen : (S candidate).length = a.size := length_encodeNat a
  rw [he, hLen] at hr
  obtain ⟨w, hInc⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := .position) (t := .temp)
    (self := .inc) (back := .incBack) (next := .loop) rfl rfl (by decide) T false rfl c rfl
  have hEnd : update T .position (encodeNat (c + 1)) =
      st x rest [] (encodeNat q) (encodeNat (c + 1)) := by
    funext k
    cases k <;> simp [T, st]
  rw [hEnd] at hInc
  exact ⟨w, hr.trans hInc⟩

private theorem hit_run (x rest : List Bool) (q c : ℕ) (v : Bool) :
    RunLe prog (rest.length + q.size + 1)
      ⟨some .hit, v, st x rest (encodeNat q) (encodeNat q) (encodeNat c)⟩
      ⟨some .done, false, st x [] [] (encodeNat q) (encodeNat c)⟩ := by
  let S := st x rest (encodeNat q) (encodeNat q) (encodeNat c)
  have h := clean_run (M := prog) (self := .hit) (next := .done) rfl (by decide)
    (rest.length + q.size) v S (by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · simp [S, st]
      · simp [S, st, KeepOrder.st])
  have he : (fun k => if k ∈ [K.scan, candidate] then [] else S k) =
      st x [] [] (encodeNat q) (encodeNat c) := by
    funext k
    cases k with
    | source | scan | temp | position => simp [S, st]
    | order k => cases k with
      | temp => simp [S, st, KeepOrder.st]
      | word s | work s => cases s <;> simp [S, st, KeepOrder.st]
  rwa [he] at h

/- One comparison, clearing a missed candidate, and incrementing the position. -/
def roundTime (n : ℕ) : ℕ := 11 * n + 11

private theorem scan_found {n : ℕ} (x : List Bool) (a : Fin n) (post : List (Fin n)) :
    ∀ (pre : List (Fin n)) (c : ℕ) (v : Bool), a ∉ pre → c + pre.length + 1 ≤ n →
      RunLe prog ((pre.length + 1) * roundTime n + (encodeRow post).length + n + 1)
        ⟨some .loop, v, st x (encodeRow (pre ++ a :: post)) [] (encodeNat a.val) (encodeNat c)⟩
        ⟨some .done, false, st x [] [] (encodeNat a.val) (encodeNat (c + pre.length))⟩ := by
  intro pre
  induction pre with
  | nil =>
    intro c v _ _
    obtain ⟨w, hr⟩ := compare_run x (encodeRow post) a.val a.val c v
    have h := hit_run x (encodeRow post) a.val c w
    have hs := BoundedBinaryCursor.size_le_of_le a.isLt.le
    simp only [List.nil_append, List.length_nil, Nat.add_zero, encodeRow_cons]
    simp only [ite_true] at hr
    exact (hr.trans h).mono (by unfold roundTime; omega)
  | cons b pre ih =>
    intro c v hPre hN
    have hb : b.val ≠ a.val := fun h => hPre (List.mem_cons.mpr (.inl (Fin.ext h.symm)))
    obtain ⟨w, r₁⟩ := compare_run x (encodeRow (pre ++ a :: post)) b.val a.val c v
    simp only [hb, ite_false] at r₁
    obtain ⟨u, r₂⟩ := miss_run x (encodeRow (pre ++ a :: post)) b.val a.val c w
    have r₃ := ih (c + 1) u (fun h => hPre (List.mem_cons_of_mem b h)) (by
      simp only [List.length_cons] at hN
      omega)
    have he : c + 1 + pre.length = c + (b :: pre).length := by simp; omega
    rw [he] at r₃
    have ha := BoundedBinaryCursor.size_le_of_le a.isLt.le
    have hbSize := BoundedBinaryCursor.size_le_of_le b.isLt.le
    have hc := BoundedBinaryCursor.size_le_of_le (show c ≤ n by omega)
    refine ((r₁.trans r₂).trans r₃).mono ?_
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul, roundTime]
    omega

/- Position-finder bound, including copying the whole table and clearing the unused suffix. -/
def time (n tableBits : ℕ) : ℕ := 3 * tableBits + n * roundTime n + n + 3

/- Find the first (and unique) image equal to `i` in a canonical permutation table.
The source and query are preserved, and the exact binary result is `(p.symm i).val`. -/
theorem run {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) (v : Bool) :
    RunLe prog (time n (table p).length)
      ⟨some .copy, v, st (table p) [] [] (encodeNat i.val) []⟩
      ⟨some .done, false, st (table p) [] [] (encodeNat i.val) (encodeNat (p.symm i).val)⟩ := by
  let row := List.ofFn p
  let j := (p.symm i).val
  have hRow : row.length = n := List.length_ofFn
  have hj : j < row.length := by
    rw [hRow]
    exact (p.symm i).isLt
  have hEntry : row[j] = i := by
    simpa only [row, j, List.getElem_ofFn, Fin.eta] using p.apply_symm_apply i
  let pre := row.take j
  let post := row.drop (j + 1)
  have he : pre ++ i :: post = row := by
    rw [← hEntry, ← List.drop_eq_getElem_cons hj]
    exact List.take_append_drop j row
  have hPre : i ∉ pre := by
    have hn : row.Nodup := List.nodup_ofFn.mpr p.injective
    rw [← he] at hn
    exact fun hi => (List.disjoint_of_nodup_append hn) hi (by simp)
  have hLen : pre.length = j := by simp [pre, List.length_take, Nat.min_eq_left hj.le]
  have hBound : pre.length + 1 ≤ n := by rw [hLen]; omega
  have hPost : (encodeRow post).length ≤ (table p).length := by
    have hEq := congrArg (fun r : List (Fin n) => (encodeRow r).length) he
    simp only [row_append, encodeRow_cons, List.length_append] at hEq
    rw [show encodeRow row = table p from row_ofFn p] at hEq
    omega
  have r₁ := copy_run (table p) (encodeNat i.val) v
  have r₂ := scan_found (table p) i post pre 0 false hPre (by simpa using hBound)
  rw [he, show encodeRow row = table p from row_ofFn p, hLen, Nat.zero_add] at r₂
  have hMul := Nat.mul_le_mul_right (roundTime n) hBound
  rw [hLen] at hMul
  exact (r₁.trans r₂).mono (by unfold time; omega)

/- A fully scanned list with no match reaches the absence label, with all scan scratch
empty. The binary position is the length scanned plus the incoming offset. -/
private theorem scan_absent {n : ℕ} (x : List Bool) (a : Fin n) :
    ∀ (row : List (Fin n)) (c : ℕ) (v : Bool), a ∉ row → c + row.length ≤ n →
      RunLe prog (row.length * roundTime n + 1)
        ⟨some .loop, v, st x (encodeRow row) [] (encodeNat a.val) (encodeNat c)⟩
        ⟨some .bad, false, st x [] [] (encodeNat a.val) (encodeNat (c + row.length))⟩ := by
  intro row
  induction row with
  | nil =>
    intro c v _ _
    exact (Run.single rfl).le (by simp)
  | cons b row ih =>
    intro c v hNo hN
    have hb : b.val ≠ a.val := fun he => hNo (List.mem_cons.mpr (.inl (Fin.ext he.symm)))
    obtain ⟨w, h₁⟩ := compare_run x (encodeRow row) b.val a.val c v
    simp only [hb, ite_false] at h₁
    obtain ⟨u, h₂⟩ := miss_run x (encodeRow row) b.val a.val c w
    have h₃ := ih (c + 1) u (fun hn => hNo (List.mem_cons_of_mem b hn)) (by
      simp only [List.length_cons] at hN
      omega)
    have he : c + 1 + row.length = c + (b :: row).length := by simp; omega
    rw [he] at h₃
    have hsA := BoundedBinaryCursor.size_le_of_le a.isLt.le
    have hsB := BoundedBinaryCursor.size_le_of_le b.isLt.le
    have hsC := BoundedBinaryCursor.size_le_of_le (show c ≤ n by omega)
    refine ((h₁.trans h₂).trans h₃).mono ?_
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul, roundTime]
    omega

/- Canonical table of an injective sequence of ambient labels, in slot order. -/
def injectionTable {k m : ℕ} (ι : Fin k ↪ Fin m) : List Bool :=
  encodeRow (List.ofFn ι)

/- The position finder works on an injective label table of any smaller degree. A hit
preserves source and key and returns the exact slot in canonical binary. -/
theorem run_injection_found {k m : ℕ} (ι : Fin k ↪ Fin m) (i : Fin k) (v : Bool) :
    RunLe prog (time m (injectionTable ι).length)
      ⟨some .copy, v, st (injectionTable ι) [] [] (encodeNat (ι i).val) []⟩
      ⟨some .done, false, st (injectionTable ι) [] [] (encodeNat (ι i).val) (encodeNat i.val)⟩ := by
  let row := List.ofFn ι
  let j := i.val
  let a := ι i
  let x := injectionTable ι
  have hK : k ≤ m := by simpa using Fintype.card_le_of_injective ι ι.injective
  have hRow : row.length = k := List.length_ofFn
  have hj : j < row.length := by rw [hRow]; exact i.isLt
  have hEntry : row[j] = a := by simp [row, j, a, List.getElem_ofFn]
  let pre := row.take j
  let post := row.drop (j + 1)
  have he : pre ++ a :: post = row := by
    rw [← hEntry, ← List.drop_eq_getElem_cons hj]
    exact List.take_append_drop j row
  have hPre : a ∉ pre := by
    have hn : row.Nodup := List.nodup_ofFn.mpr ι.injective
    rw [← he] at hn
    exact fun hi => (List.disjoint_of_nodup_append hn) hi (by simp)
  have hLen : pre.length = j := by simp [pre, List.length_take, Nat.min_eq_left hj.le]
  have hB : pre.length + 1 ≤ m := by rw [hLen]; omega
  have hPost : (encodeRow post).length ≤ x.length := by
    have h := congrArg (fun r : List (Fin m) => (encodeRow r).length) he
    simp only [row_append, encodeRow_cons, List.length_append] at h
    change _ = x.length at h
    omega
  have h₁ := copy_run x (encodeNat a.val) v
  have h₂ := scan_found x a post pre 0 false hPre (by simpa using hB)
  rw [he, hLen, Nat.zero_add] at h₂
  have hMul := Nat.mul_le_mul_right (roundTime m) hB
  rw [hLen] at hMul
  exact (h₁.trans h₂).mono (by change _ ≤ 3 * x.length + m * roundTime m + m + 3; omega)

/- A missing ambient label leaves source and query intact, with the exhausted position
counter on its own stack (canonical binary `k`). All other scratch is empty. -/
theorem run_injection_absent {k m : ℕ} (ι : Fin k ↪ Fin m) (a : Fin m)
    (hNo : a ∉ Set.range ι) (v : Bool) :
    RunLe prog (time m (injectionTable ι).length)
      ⟨some .copy, v, st (injectionTable ι) [] [] (encodeNat a.val) []⟩
      ⟨some .bad, false, st (injectionTable ι) [] [] (encodeNat a.val) (encodeNat k)⟩ := by
  let row := List.ofFn ι
  let x := injectionTable ι
  have hK : k ≤ m := by simpa using Fintype.card_le_of_injective ι ι.injective
  have he : row.length = k := List.length_ofFn
  have hn : a ∉ row := fun h => hNo (List.mem_ofFn.mp h)
  have h₁ := copy_run x (encodeNat a.val) v
  have h₂ := scan_absent x a row 0 false hn (by rw [he, Nat.zero_add]; exact hK)
  rw [he, Nat.zero_add] at h₂
  have hMul := Nat.mul_le_mul_right (roundTime m) hK
  exact (h₁.trans h₂).mono (by change _ ≤ 3 * x.length + m * roundTime m + m + 3; omega)

end FindPosition

/- Outer degree and clock, copy scratch, reversed accumulator, and the position finder. -/
inductive K | degree | clock | temp | accumulator | output | find (k : FindPosition.K)
  deriving DecidableEq, Fintype

/- Outer construction phases. -/
inductive Lab | init | restore | loop | find (l : FindPosition.Lab) | emit | inc | incBack
  | clearKey | flush | done | bad
  deriving DecidableEq, Fintype

/- The preserved source lives on the finder input stack. -/
abbrev source : K := .find .source

/- The canonical search key doubles as the outer binary counter. -/
abbrev keyStack : K := .find FindPosition.target

/- The position is consumed when emitting its frame. -/
abbrev position : K := .find .position

/- Place the finder on its private workspace. -/
def finderEmb : SEmb (fun _ : FindPosition.K => Bool) (fun _ : K => Bool) where
  e := .find
  inj _ _ h := K.find.inj h
  ι _ := Equiv.refl Bool

/- Continue with emission after a successful position lookup. -/
def finderLabel : FindPosition.Lab → Lab
  | .done => .emit
  | .bad => .bad
  | l => .find l

/- Visit the keys `0, …, n-1`, emitting positions and reversing once at the end. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .init => moveB .degree .temp some id .init .restore
  | .restore => splitB .temp .degree .clock some id id .restore .loop
  | .loop => .peek .clock (fun _ o => o.isSome) <| .branch id
      (.pop .clock (fun s _ => s) (.goto fun _ => .find .copy)) (.goto fun _ => .clearKey)
  | .find l => mapS finderEmb finderLabel (FindPosition.prog l)
  | .emit => emitFrame position .accumulator some id .emit .inc
  | .inc => ClosestBinarySucc.carry keyStack .temp .inc .incBack
  | .incBack => moveB .temp keyStack some id .incBack .loop
  | .clearKey => cleanS [keyStack] .clearKey .flush
  | .flush => moveB .accumulator .output some id .flush .done
  | .done | .bad => .halt

private theorem embeds_finder : Embeds finderEmb finderLabel FindPosition.prog prog := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | copy | restore | loop | split | cmp | miss | inc | incBack | hit => exact .inl rfl

/- Explicit stack contents, with all scratch outside the listed invariants empty. -/
def st (bits deg clock key pos acc out : List Bool) : K → List Bool
  | .degree => deg
  | .clock => clock
  | .temp => []
  | .accumulator => acc
  | .output => out
  | .find k => FindPosition.st bits [] [] key pos k

/- Boundary layout: source and unary degree preserved, with an optional output suffix. -/
def boundary {n : ℕ} (p : Equiv.Perm (Fin n)) (out : List Bool) : K → List Bool :=
  st (table p) (unary n) [] [] [] [] out

private theorem key_update (bits deg clock key pos acc out w : List Bool) :
    update (st bits deg clock key pos acc out) keyStack w = st bits deg clock w pos acc out := by
  funext k
  cases k with
  | degree | clock | temp | accumulator | output => rfl
  | find k => cases k with
    | source | scan | position | temp => rfl
    | order k => cases k with
      | work s | word s => cases s <;> rfl
      | temp => rfl

private theorem init_run (x : List Bool) (n : ℕ) (out : List Bool) (v : Bool) :
    RunLe prog (2 * n + 2) ⟨some .init, v, st x (unary n) [] [] [] [] out⟩
      ⟨some .loop, false, st x (unary n) (unary n) [] [] [] out⟩ := by
  let S := st x (unary n) [] [] [] [] out
  have hr := ClosestValidityTools.copy_run (M := prog) (a := .degree) (b := .clock) (t := .temp)
    (first := .init) (second := .restore) (next := .loop) rfl rfl
    (by decide) (by decide) (by decide) S v rfl
  have he : update S .clock (S .degree ++ S .clock) = st x (unary n) (unary n) [] [] [] out := by
    funext k
    cases k <;> simp [S, st]
  have hLen : (S .degree).length = n := List.length_replicate
  rwa [he, hLen] at hr

private theorem call_finder {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) (r : ℕ)
    (acc out : List Bool) (v : Bool) :
    RunLe prog (1 + FindPosition.time n (table p).length)
      ⟨some .loop, v, st (table p) (unary n) (unary (r + 1)) (encodeNat i.val) [] acc out⟩
      ⟨some .emit, false, st (table p) (unary n) (unary r) (encodeNat i.val)
        (encodeNat (p.symm i).val) acc out⟩ := by
  let S := st (table p) (unary n) (unary r) (encodeNat i.val) [] acc out
  let T := st (table p) (unary n) (unary r) (encodeNat i.val) (encodeNat (p.symm i).val) acc out
  have r₀ : Run prog 1
      ⟨some .loop, v, st (table p) (unary n) (unary (r + 1)) (encodeNat i.val) [] acc out⟩
      ⟨some (.find .copy), true, S⟩ := by
    apply Run.single
    simp only [prog, TM2.stepAux, st, S, List.replicate_succ, List.head?_cons,
      Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons]
    congr 1
    funext k
    cases k <;> rfl
  have hS : Agree finderEmb (FindPosition.st (table p) [] [] (encodeNat i.val) []) S :=
    fun _ => (List.map_id _).symm
  have hT : Agree finderEmb
      (FindPosition.st (table p) [] [] (encodeNat i.val) (encodeNat (p.symm i).val)) T :=
    fun _ => (List.map_id _).symm
  have hf : Frame finderEmb S T := by
    intro k hk
    cases k with
    | find j => exact False.elim (hk j rfl)
    | degree | clock | temp | accumulator | output => rfl
  exact (r₀.le le_rfl).trans
    (ClosestValidityTools.embed_to embeds_finder (FindPosition.run p i true) hS hT hf)

private theorem emit_run (x : List Bool) (n r a b : ℕ) (acc out : List Bool) :
    ∃ w, RunLe prog (b.size + 1 + (2 * a.size + 2))
      ⟨some .emit, false, st x (unary n) (unary r) (encodeNat a) (encodeNat b) acc out⟩
      ⟨some .loop, w, st x (unary n) (unary r) (encodeNat (a + 1)) []
        ((delimit (encodeNat b)).reverse ++ acc) out⟩ := by
  let S := st x (unary n) (unary r) (encodeNat a) (encodeNat b) acc out
  let T := st x (unary n) (unary r) (encodeNat a) [] ((delimit (encodeNat b)).reverse ++ acc) out
  obtain ⟨U, hr, hs, ha, hf⟩ := emitFrame_run (M := prog) (a := position) (b := .accumulator)
    (d := some) (g := id) (self := .emit) (next := .inc) rfl (by decide) id (fun _ => rfl)
    (encodeNat b) [] false S rfl (by simp [S, st, FindPosition.st])
  have he : U = T := by
    funext k
    cases k with
    | accumulator => simpa [S, T, st] using ha
    | find j => cases j with
      | position => exact hs
      | source | scan | temp | order => exact hf _ (by simp) (by simp)
    | degree | clock | temp | output => exact hf _ (by decide) (by decide)
  rw [he, length_encodeNat] at hr
  obtain ⟨w, hi⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := keyStack) (t := .temp)
    (self := .inc) (back := .incBack) (next := .loop) rfl rfl (by decide) T false rfl a rfl
  dsimp only [T] at hi
  rw [key_update] at hi
  exact ⟨w, (hr.le le_rfl).trans hi⟩

private theorem finish_run (x : List Bool) (n a : ℕ) (acc out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (a.size + acc.length + 3)
      ⟨some .loop, v, st x (unary n) [] (encodeNat a) [] acc out⟩
      ⟨some .done, w, st x (unary n) [] [] [] [] (acc.reverse ++ out)⟩ := by
  let S := st x (unary n) [] (encodeNat a) [] acc out
  let T := st x (unary n) [] [] [] acc out
  have r₀ : Run prog 1 ⟨some .loop, v, S⟩ ⟨some .clearKey, false, S⟩ := Run.single rfl
  have r₁ := ClosestValidityTools.clear_run (M := prog) (a := keyStack) (self := .clearKey)
    (next := .flush) rfl S false
  have he : update S keyStack [] = T := key_update ..
  have hLen : (S keyStack).length = a.size := length_encodeNat a
  rw [he, hLen] at r₁
  obtain ⟨w, r₂⟩ := ClosestValidityTools.move_run (M := prog) (a := .accumulator) (b := .output)
    (self := .flush) (next := .done) rfl (by decide) T false
  have hEnd : update (update T .accumulator []) .output ((T .accumulator).reverse ++ T .output) =
      st x (unary n) [] [] [] [] (acc.reverse ++ out) := by
    funext k
    cases k <;> simp [T, st]
  rw [hEnd] at r₂
  exact ⟨w, (((r₀.le le_rfl).trans r₁).trans r₂).mono (by
    change 1 + (a.size + 1) + (acc.length + 1) ≤ _
    omega)⟩

/- One output position, plus one canonical key increment. -/
def roundTime (n tableBits : ℕ) : ℕ := FindPosition.time n tableBits + 3 * n + 4

private theorem one_round {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) (r : ℕ)
    (acc out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (roundTime n (table p).length)
      ⟨some .loop, v, st (table p) (unary n) (unary (r + 1)) (encodeNat i.val) [] acc out⟩
      ⟨some .loop, w, st (table p) (unary n) (unary r) (encodeNat (i.val + 1)) []
        ((delimit (encodeNat (p.symm i).val)).reverse ++ acc) out⟩ := by
  have h₁ := call_finder p i r acc out v
  obtain ⟨w, h₂⟩ := emit_run (table p) n r i.val (p.symm i).val acc out
  have hSize := BoundedBinaryCursor.size_le_of_le i.isLt.le
  have hPos := BoundedBinaryCursor.size_le_of_le (p.symm i).isLt.le
  exact ⟨w, (h₁.trans h₂).mono (by unfold roundTime; omega)⟩

private theorem loop_run {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ∀ (r k : ℕ) (acc out : List Bool) (v : Bool), k + r = n →
      ∃ w, RunLe prog (r * roundTime n (table p).length + acc.length +
          (encodeRow ((List.ofFn p.symm).drop k)).length + n + 3)
        ⟨some .loop, v, st (table p) (unary n) (unary r) (encodeNat k) [] acc out⟩
        ⟨some .done, w,
          boundary p (acc.reverse ++ encodeRow ((List.ofFn p.symm).drop k) ++ out)⟩ := by
  intro r
  induction r with
  | zero =>
    intro k acc out v hk
    have hk' : k = n := by omega
    subst k
    obtain ⟨w, hr⟩ := finish_run (table p) n n acc out v
    have hSize := BoundedBinaryCursor.size_le_of_le (show n ≤ n from le_rfl)
    have hRow : (List.ofFn p.symm).drop n = [] := List.drop_eq_nil_of_le (by simp)
    refine ⟨w, ?_⟩
    simp only [hRow, PermutationTableCompose.encodeRow_nil, List.append_nil, boundary,
      Nat.zero_mul, Nat.zero_add, List.length_nil, Nat.add_zero]
    exact hr.mono (by omega)
  | succ r ih =>
    intro k acc out v hk
    let i : Fin n := ⟨k, by omega⟩
    let front := delimit (encodeNat (p.symm i).val)
    have hRow : (List.ofFn p.symm).drop k = p.symm i :: (List.ofFn p.symm).drop (k + 1) := by
      have hlen : k < (List.ofFn p.symm).length := by rw [List.length_ofFn]; omega
      rw [List.drop_eq_getElem_cons hlen, List.getElem_ofFn]
    obtain ⟨w, h₁⟩ := one_round p i r acc out v
    obtain ⟨u, h₂⟩ := ih (k + 1) (front.reverse ++ acc) out w (by omega)
    have hOrder : (front.reverse ++ acc).reverse ++
        encodeRow ((List.ofFn p.symm).drop (k + 1)) ++ out =
        acc.reverse ++ encodeRow ((List.ofFn p.symm).drop k) ++ out := by
      rw [hRow]
      simp [front, List.append_assoc]
    rw [hOrder] at h₂
    refine ⟨u, (h₁.trans h₂).mono ?_⟩
    simp only [hRow, encodeRow_cons, List.length_append, List.length_reverse,
      Nat.add_mul, Nat.one_mul, front]
    omega

/- Uniform polynomial bound including all scans and the one final output reversal. -/
def time (n tableBits : ℕ) : ℕ := n * roundTime n tableBits + n * (2 * n + 1) + 3 * n + 5

/- Canonical inverse construction, preserving the input table, degree, and optional suffix. -/
theorem run_append {n : ℕ} (p : Equiv.Perm (Fin n)) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (time n (table p).length) ⟨some .init, v, boundary p out⟩
      ⟨some .done, w, boundary p (table p⁻¹ ++ out)⟩ := by
  have h₁ := init_run (table p) n out v
  obtain ⟨w, h₂⟩ := loop_run p n 0 [] out false (Nat.zero_add _)
  have hBound := encodeRow_length_le (List.ofFn p.symm)
  have hRow : encodeRow (List.ofFn p.symm) = table p⁻¹ := row_ofFn p⁻¹
  rw [List.length_ofFn, hRow] at hBound
  simp only [List.drop_zero, hRow, List.reverse_nil, List.nil_append, List.length_nil,
    Nat.add_zero] at h₂
  exact ⟨w, (h₁.trans h₂).mono (by unfold time; omega)⟩

/- Exact, empty-suffix inverse table. -/
theorem run {n : ℕ} (p : Equiv.Perm (Fin n)) (v : Bool) :
    ∃ w, RunLe prog (time n (table p).length) ⟨some .init, v, boundary p []⟩
      ⟨some .done, w, boundary p (table p⁻¹)⟩ := by
  simpa only [List.append_nil] using run_append p [] v

/- A standalone run halts one step after reaching the reusable return label. -/
theorem run_halt {n : ℕ} (p : Equiv.Perm (Fin n)) (v : Bool) :
    ∃ w, RunLe prog (time n (table p).length + 1) ⟨some .init, v, boundary p []⟩
      ⟨none, w, boundary p (table p⁻¹)⟩ := by
  obtain ⟨w, h⟩ := run p v
  have hEnd : Run prog 1 ⟨some .done, w, boundary p (table p⁻¹)⟩
      ⟨none, w, boundary p (table p⁻¹)⟩ := Run.single rfl
  exact ⟨w, h.trans (hEnd.le le_rfl)⟩

/- Embedded inversion preserves every caller stack outside its workspace. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A)
    {M : A → TM2.Stmt Γ A Bool} (hm : Embeds E φ prog M)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (out : List Bool) (v : Bool)
    (S : ∀ j, List (Γ j)) (hS : Agree E (boundary p out) S) :
    ∃ w T, RunLe M (time n (table p).length) ⟨some (φ .init), v, S⟩
      ⟨some (φ .done), w, T⟩ ∧ Agree E (boundary p (table p⁻¹ ++ out)) T ∧ Frame E S T := by
  obtain ⟨w, hr⟩ := run_append p out v
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed φ hm hr hS
  exact ⟨w, T, ht, ha, hf⟩

end Cslib.Complexity.PermutationTableInverse
