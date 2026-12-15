/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Verifier.BinaryOrder
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
public import CSLibExt.Computability.CookLevin
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Position disagreement masks and unary disagreement counts -/

namespace Cslib.Complexity.ClosestPositionMask

open Turing Function Computability
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BinaryNatEncoding (bitEncode_nat length_encodeNat)
open PolynomialEncoding ClosestValidityTools DensestKSubgraph.Internal

set_option autoImplicit false

/- A bit per pair of aligned letters, set exactly when those letters differ. -/
def mask (r s : List ℕ) : List Bool := List.zipWith (fun a b => decide (a ≠ b)) r s

/- The number of disagreements, represented on the physical output stack in unary. -/
def disagreements (r s : List ℕ) : ℕ := (mask r s).count true

/- For equally long rows the mask has exactly one bit per position. -/
theorem mask_length {r s : List ℕ} (h : r.length = s.length) : (mask r s).length = r.length := by
  rw [mask, List.length_zipWith, h, min_self]

/- The exact mask bit at any in-range position. -/
theorem mask_getElem (r s : List ℕ) (i : ℕ) (hr : i < r.length) (hs : i < s.length) :
    (mask r s)[i]'(by rw [mask, List.length_zipWith]; omega) = decide (r[i] ≠ s[i]) :=
  List.getElem_zipWith

/- On canonical natural payloads, the bit comparator's equality is exactly raw word equality. -/
theorem compare_eq_iff_payload_eq (a b : ℕ) : compare a b = .eq ↔ bitEncode a = bitEncode b := by
  rw [Nat.compare_eq_eq]
  constructor
  · exact congrArg bitEncode
  · intro h
    exact Option.some.inj ((bitDecode_bitEncode a).symm.trans
      ((congrArg (bitDecode (α := ℕ)) h).trans (bitDecode_bitEncode b)))

/- Both original words, their disposable scan copies, and the two compared payloads. -/
inductive K | source (s : BinaryOrder.K) | scan (s : BinaryOrder.K) | bits (s : BinaryOrder.K)
  | copyTmp | splitTmp | acc | output | count
  deriving DecidableEq

instance : Fintype K where
  elems := {.copyTmp, .splitTmp, .acc, .output, .count} ∪ Finset.univ.image K.source ∪
    Finset.univ.image K.scan ∪ Finset.univ.image K.bits
  complete k := by cases k <;> simp

/- The control copies, reads synchronized frames, compares payloads, and reverses the mask. -/
inductive Lab | copy (s : BinaryOrder.K) | back (s : BinaryOrder.K) | loop
  | split (s : BinaryOrder.K) (l : PairSplit.Lab) | cmp (l : BinaryOrder.Lab)
  | emit (unequal : Bool) | finish | good | bad
  deriving DecidableEq, Fintype

/- Entry point, before the first source copy. -/
abbrev start : Lab := .copy .a

def keys (side : BinaryOrder.K) : SplitKeys K :=
  ⟨.scan side, .bits side, .splitTmp, by simp, by simp, by simp⟩

def splitLabel (side : BinaryOrder.K) : PairSplit.Lab → Lab
  | .good => match side with
    | .a => .split .b .read
    | .b => .cmp (.scan .eq)
  | .bad => .bad
  | l => .split side l

def cmpEmb : SEmb (fun _ : BinaryOrder.K => Bool) (fun _ : K => Bool) where
  e := K.bits
  inj _ _ h := K.bits.inj h
  ι _ := Equiv.refl Bool

def cmpLabel : BinaryOrder.Lab → Lab
  | .done o => .emit (decide (o ≠ .eq))
  | l => .cmp l

/- Each completed pair of frames emits exactly one mask bit and at most one count symbol. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy s => moveB (.source s) .copyTmp some id (.copy s) (.back s)
  | .back s => splitB .copyTmp (.source s) (.scan s) some id id (.back s)
      (match s with | .a => .copy .b | .b => .loop)
  | .loop => .peek (.scan .a) (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .split .a .read)
      (.peek (.scan .b) (fun _ o => o.isSome) <| .goto fun b => if b then .bad else .finish)
  | .split s l => mapS (keys s).emb (splitLabel s) (PairSplit.prog l)
  | .cmp l => mapS cmpEmb cmpLabel (BinaryOrder.prog l)
  | .emit true => .push .acc (fun _ => true) <| .push .count (fun _ => true) <| .goto fun _ => .loop
  | .emit false => .push .acc (fun _ => false) <| .goto fun _ => .loop
  | .finish => moveB .acc .output some id .finish .good
  | .good | .bad => .halt

private theorem embeds_split (s : BinaryOrder.K) :
    Embeds (keys s).emb (splitLabel s) PairSplit.prog prog := by
  intro l
  cases l with
  | read | copy => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

private theorem embeds_cmp : Embeds cmpEmb cmpLabel BinaryOrder.prog prog := by
  intro l
  cases l with
  | scan => exact Or.inl rfl
  | done => exact Or.inr rfl

/- Immutable sources, scan copies, reverse accumulator, mask output suffix, unary count, and
compared payloads. Both transfer buffers are clear at component boundaries. -/
def st (x y r s a o : List Bool) (n : ℕ) (p q : List Bool) : K → List Bool
  | .source .a => x
  | .source .b => y
  | .scan .a => r
  | .scan .b => s
  | .bits .a => p
  | .bits .b => q
  | .acc => a
  | .output => o
  | .count => cnt true n
  | .copyTmp | .splitTmp => []

/- Clean component entry, allowing a previous mask suffix and unary count. -/
abbrev initial (x y o : List Bool) (n : ℕ) : K → List Bool := st x y [] [] [] o n [] []

private theorem copy_both (x y o : List Bool) (n : ℕ) (v : Bool) :
    RunLe prog (2 * (x.length + y.length) + 4) ⟨some start, v, initial x y o n⟩
      ⟨some .loop, false, st x y x y [] o n [] []⟩ := by
  have h₁ := copy_run (M := prog) (a := K.source .a) (b := K.scan .a) (t := K.copyTmp)
    (first := .copy .a) (second := .back .a) (next := .copy .b) rfl rfl
    (by decide) (by decide) (by decide) (initial x y o n) v rfl
  have he₁ : update (initial x y o n) (.scan .a) (x ++ []) = st x y x [] [] o n [] [] := by
    funext k
    cases k with
    | source k | scan k | bits k => cases k <;> simp [st]
    | copyTmp | splitTmp | acc | output | count => rfl
  have h₂ := copy_run (M := prog) (a := K.source .b) (b := K.scan .b) (t := K.copyTmp)
    (first := .copy .b) (second := .back .b) (next := .loop) rfl rfl
    (by decide) (by decide) (by decide) (st x y x [] [] o n [] []) false rfl
  have he₂ : update (st x y x [] [] o n [] []) (.scan .b) (y ++ []) = st x y x y [] o n [] [] := by
    funext k
    cases k with
    | source k | scan k | bits k => cases k <;> simp [st]
    | copyTmp | splitTmp | acc | output | count => rfl
  change RunLe prog (2 * x.length + 2) _
    ⟨some (.copy .b), false, update (initial x y o n) (.scan .a) (x ++ [])⟩ at h₁
  change RunLe prog (2 * y.length + 2) _
    ⟨some .loop, false, update (st x y x [] [] o n [] []) (.scan .b) (y ++ [])⟩ at h₂
  rw [he₁] at h₁
  rw [he₂] at h₂
  exact (h₁.trans h₂).mono (by omega)

private theorem split_left (x y p r s a o : List Bool) (n : ℕ) (v : Bool) :
    ∃ v', RunLe prog (2 * p.length + 2)
      ⟨some (.split .a .read), v, st x y (delimit p ++ r) s a o n [] []⟩
      ⟨some (.split .b .read), v', st x y r s a o n p []⟩ := by
  obtain ⟨v', hr⟩ := split_run (keys .a) (splitLabel .a) (embeds_split .a) p r
    (st x y (delimit p ++ r) s a o n [] []) v rfl rfl
  have he : update (update (st x y (delimit p ++ r) s a o n [] []) (.scan .a) r)
      (.bits .a) (p ++ []) = st x y r s a o n p [] := by
    funext k
    cases k with
    | source k | scan k | bits k => cases k <;> simp [st]
    | copyTmp | splitTmp | acc | output | count => rfl
  exact ⟨v', he ▸ hr⟩

private theorem split_right (x y p q r s a o : List Bool) (n : ℕ) (v : Bool) :
    ∃ v', RunLe prog (2 * q.length + 2)
      ⟨some (.split .b .read), v, st x y r (delimit q ++ s) a o n p []⟩
      ⟨some (.cmp (.scan .eq)), v', st x y r s a o n p q⟩ := by
  obtain ⟨v', hr⟩ := split_run (keys .b) (splitLabel .b) (embeds_split .b) q s
    (st x y r (delimit q ++ s) a o n p []) v rfl rfl
  have he : update (update (st x y r (delimit q ++ s) a o n p []) (.scan .b) s)
      (.bits .b) (q ++ []) = st x y r s a o n p q := by
    funext k
    cases k with
    | source k | scan k | bits k => cases k <;> simp [st]
    | copyTmp | splitTmp | acc | output | count => rfl
  exact ⟨v', he ▸ hr⟩

private theorem compare_run (x y r s a o : List Bool) (n p q : ℕ) (v : Bool) :
    ∃ v', RunLe prog (p.size + q.size + 1)
      ⟨some (.cmp (.scan .eq)), v, st x y r s a o n (encodeNat p) (encodeNat q)⟩
      ⟨some (.emit (decide (p ≠ q))), v', st x y r s a o n [] []⟩ := by
  obtain ⟨v', hr⟩ := BinaryOrder.run_encodeNat p q v
  have hh := embed_to (M := prog) embeds_cmp hr
    (s := st x y r s a o n (encodeNat p) (encodeNat q)) (q := st x y r s a o n [] [])
    (by intro k; cases k <;> simp [cmpEmb, st, BinaryOrder.st])
    (by intro k; cases k <;> rfl)
    (by
      intro k hk
      cases k with
      | bits j => exact (hk j rfl).elim
      | source j | scan j => cases j <;> rfl
      | copyTmp | splitTmp | acc | output | count => rfl)
  have he : (compare p q ≠ .eq) = (p ≠ q) := propext (not_congr Nat.compare_eq_eq)
  exact ⟨v', by simpa only [cmpLabel, he] using hh⟩

private theorem emit_run (x y r s a o : List Bool) (n : ℕ) (b v : Bool) :
    RunLe prog 1 ⟨some (.emit b), v, st x y r s a o n [] []⟩
      ⟨some .loop, v, st x y r s (b :: a) o (n + if b then 1 else 0) [] []⟩ := by
  apply (Run.single ?_).le le_rfl
  cases b with
  | false =>
    have he : update (st x y r s a o n [] []) .acc (false :: a) =
        st x y r s (false :: a) o n [] [] := by
      funext k
      cases k with
      | source j | scan j | bits j => cases j <;> rfl
      | copyTmp | splitTmp | acc | output | count => rfl
    exact congrArg (fun t => (⟨some Lab.loop, v, t⟩ : TM2.Cfg _ Lab Bool)) he
  | true =>
    have he : update (update (st x y r s a o n [] []) .acc (true :: a)) .count
          (true :: cnt true n) = st x y r s (true :: a) o (n + 1) [] [] := by
      funext k
      cases k with
      | source j | scan j | bits j => cases j <;> rfl
      | copyTmp | splitTmp | acc | output | count => rfl
    exact congrArg (fun t => (⟨some Lab.loop, v, t⟩ : TM2.Cfg _ Lab Bool)) he

private theorem column (x y r s a o : List Bool) (n p q : ℕ) (v : Bool) :
    ∃ v', RunLe prog (4 * ((delimit (bitEncode p)).length + (delimit (bitEncode q)).length))
      ⟨some .loop, v, st x y (delimit (bitEncode p) ++ r) (delimit (bitEncode q) ++ s) a o n [] []⟩
      ⟨some .loop, v', st x y r s (decide (p ≠ q) :: a) o (n + if p ≠ q then 1 else 0) [] []⟩ := by
  let P := encodeNat p
  let Q := encodeNat q
  have first : RunLe prog 1 ⟨some .loop, v, st x y (delimit P ++ r) (delimit Q ++ s) a o n [] []⟩
      ⟨some (.split .a .read), true, st x y (delimit P ++ r) (delimit Q ++ s) a o n [] []⟩ := by
    apply (Run.single ?_).le le_rfl
    cases P <;> rfl
  obtain ⟨v₁, h₁⟩ := split_left x y P r (delimit Q ++ s) a o n true
  obtain ⟨v₂, h₂⟩ := split_right x y P Q r s a o n v₁
  obtain ⟨v₃, hc⟩ := compare_run x y r s a o n p q v₂
  have he := emit_run x y r s a o n (decide (p ≠ q)) v₃
  have hrun := ((((first.trans h₁).trans h₂).trans hc).trans he)
  simp only [decide_eq_true_eq] at hrun
  refine ⟨v₃, ?_⟩
  apply hrun.mono
  simp only [P, Q, length_delimit, bitEncode_nat, length_encodeNat]
  omega

private theorem code_cons (p : ℕ) (r : List ℕ) :
    bitEncode (p :: r) = delimit (bitEncode p) ++ bitEncode r := rfl

/- Scan exactly one pair of complete Nat frames at each position. The accumulated mask is
reversed and the count includes the caller's original unary suffix. -/
theorem run_scan (r s : List ℕ) (x y a o : List Bool) (n : ℕ) (v : Bool)
    (h : r.length = s.length) :
    RunLe prog (4 * ((bitEncode r).length + (bitEncode s).length) + 1)
      ⟨some .loop, v, st x y (bitEncode r) (bitEncode s) a o n [] []⟩
      ⟨some .finish, false, st x y [] [] ((mask r s).reverse ++ a) o
        (n + disagreements r s) [] []⟩ := by
  induction r generalizing s a n v with
  | nil =>
    cases s with
    | nil => exact (Run.single rfl).le le_rfl
    | cons q s => simp at h
  | cons p r ih =>
    cases s with
    | nil => simp at h
    | cons q s =>
      have hlen : r.length = s.length := by simpa using h
      obtain ⟨v', first⟩ := column x y (bitEncode r) (bitEncode s) a o n p q v
      have rest := ih s (decide (p ≠ q) :: a) (n + if p ≠ q then 1 else 0) v' hlen
      have hr := first.trans rest
      have hn : disagreements (p :: r) (q :: s) = disagreements r s +
          (if p ≠ q then 1 else 0) := by
        by_cases he : p = q <;> simp [disagreements, mask, he]
      have hm : mask (p :: r) (q :: s) = decide (p ≠ q) :: mask r s := rfl
      rw [code_cons, code_cons, hn, hm]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [show n + (disagreements r s + (if p ≠ q then 1 else 0)) =
        n + (if p ≠ q then 1 else 0) + disagreements r s by omega]
      exact hr.mono (by simp only [List.length_append]; omega)

private theorem finish (x y a o : List Bool) (n : ℕ) (v : Bool) :
    ∃ v', RunLe prog (a.length + 1) ⟨some .finish, v, st x y [] [] a o n [] []⟩
      ⟨some .good, v', initial x y (a.reverse ++ o) n⟩ := by
  obtain ⟨v', hr⟩ := move_run (M := prog) (a := K.acc) (b := K.output)
    (self := .finish) (next := .good) rfl (by decide) (st x y [] [] a o n [] []) v
  have he : update (update (st x y [] [] a o n [] []) .acc []) .output (a.reverse ++ o) =
      initial x y (a.reverse ++ o) n := by
    funext k
    cases k with
    | source j | scan j | bits j => cases j <;> rfl
    | copyTmp | splitTmp | acc | output | count => rfl
  exact ⟨v', he ▸ hr⟩

/- Return the exact raw position mask and accumulate its unary count in time linear in the
encoded lengths. Both original canonical rows survive and all private scratch is empty. -/
theorem run (r s : List ℕ) (o : List Bool) (n : ℕ) (v : Bool) (h : r.length = s.length) :
    let x := bitEncode r
    let y := bitEncode s
    ∃ v', RunLe prog (7 * (x.length + y.length) + 6) ⟨some start, v, initial x y o n⟩
      ⟨some .good, v', initial x y (mask r s ++ o) (n + disagreements r s)⟩ := by
  let x := bitEncode r
  let y := bitEncode s
  have h₁ := copy_both x y o n v
  have h₂ := run_scan r s x y [] o n false h
  simp only [List.append_nil] at h₂
  obtain ⟨v', h₃⟩ := finish x y (mask r s).reverse o (n + disagreements r s) false
  simp only [List.reverse_reverse] at h₃
  refine ⟨v', ((h₁.trans h₂).trans h₃).mono ?_⟩
  have hn : r.length ≤ x.length := decoded_list_length_le (bitDecode_bitEncode r)
  rw [List.length_reverse, mask_length h]
  change 2 * (x.length + y.length) + 4 + (4 * (x.length + y.length) + 1) +
    (r.length + 1) ≤ _
  dsimp only [x, y] at hn ⊢
  omega

/- Callable disagreement masks also preserve all caller stacks outside their workspace. -/
theorem run_embedded {J L : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → L) {M : L → TM2.Stmt Γ L Bool}
    (he : Embeds E φ prog M) (r s : List ℕ) (o : List Bool) (n : ℕ) (v : Bool)
    (h : r.length = s.length) (S : ∀ j, List (Γ j))
    (hS : Agree E (initial (bitEncode r) (bitEncode s) o n) S) :
    let x := bitEncode r
    let y := bitEncode s
    ∃ v' T, RunLe M (7 * (x.length + y.length) + 6) ⟨some (φ start), v, S⟩
      ⟨some (φ .good), v', T⟩ ∧ Frame E S T ∧
      Agree E (initial x y (mask r s ++ o) (n + disagreements r s)) T := by
  obtain ⟨v', hr⟩ := run r s o n v h
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed φ he hr hS
  exact ⟨v', T, ht, hf, ha⟩

/- Two raw words consist of equally many complete frames. No payload canonicality is assumed. -/
def Aligned (r s : List Bool) : Prop :=
  ∃ a b, undelimitBlocks r = some a ∧ undelimitBlocks s = some b ∧ a.length = b.length

private theorem aligned_frame (p q r s : List Bool) (h : Aligned r s) :
    Aligned (delimit p ++ r) (delimit q ++ s) := by
  obtain ⟨a, b, ha, hb, hl⟩ := h
  exact ⟨p :: a, q :: b, by simp [blocks_delimit, ha], by simp [blocks_delimit, hb],
    by simp [hl]⟩

private theorem bad_split (side : BinaryOrder.K) (S : K → List Bool) (v : Bool)
    (h : undelimit (S (.scan side)) = none) (hb : S (.bits side) = [])
    (ht : S .splitTmp = []) :
    ∃ v' T, RunLe prog ((S (.scan side)).length + 1)
      ⟨some (.split side .read), v, S⟩ ⟨some .bad, v', T⟩ ∧
      T (.source .a) = S (.source .a) ∧ T (.source .b) = S (.source .b) ∧
        T .output = S .output := by
  obtain ⟨v', U, hr⟩ := PairSplit.run_none h [] v
  obtain ⟨T, run, _, hf⟩ := runLe_embed (splitLabel side) (embeds_split side) hr
    (S' := S) (by intro k; cases k <;> simp [keys, SplitKeys.emb, PairSplit.st, hb, ht])
  refine ⟨v', T, run, hf _ ?_, hf _ ?_, hf _ ?_⟩ <;>
    intro j <;> cases j <;> simp [keys, SplitKeys.emb]

private theorem compare_raw (x y r s a o p q : List Bool) (n : ℕ) (v : Bool) :
    ∃ v' b, RunLe prog (p.length + q.length + 1)
      ⟨some (.cmp (.scan .eq)), v, st x y r s a o n p q⟩
      ⟨some (.emit b), v', st x y r s a o n [] []⟩ := by
  obtain ⟨v', hr⟩ := BinaryOrder.run p q .eq v
  have hh := embed_to (M := prog) embeds_cmp hr
    (s := st x y r s a o n p q) (q := st x y r s a o n [] [])
    (by intro k; cases k <;> simp [cmpEmb, st, BinaryOrder.st])
    (by intro k; cases k <;> rfl)
    (by
      intro k hk
      cases k with
      | bits j => exact (hk j rfl).elim
      | source j | scan j => cases j <;> rfl
      | copyTmp | splitTmp | acc | output | count => rfl)
  exact ⟨v', _, hh⟩

private theorem reject_scan (x y r s a o : List Bool) (n : ℕ) (v : Bool) (hbad : ¬ Aligned r s) :
    ∃ v' T, RunLe prog (4 * (r.length + s.length) + 1)
      ⟨some .loop, v, st x y r s a o n [] []⟩ ⟨some .bad, v', T⟩ ∧
      T (.source .a) = x ∧ T (.source .b) = y ∧ T .output = o := by
  have aux : ∀ fuel (r s a : List Bool) (n : ℕ) (v : Bool), r.length + s.length ≤ fuel →
      ¬ Aligned r s → ∃ v' T, RunLe prog (4 * (r.length + s.length) + 1)
        ⟨some .loop, v, st x y r s a o n [] []⟩ ⟨some .bad, v', T⟩ ∧
        T (.source .a) = x ∧ T (.source .b) = y ∧ T .output = o := by
    intro fuel
    induction fuel with
    | zero =>
      intro r s _ _ _ h hbad
      have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst r s
      exact (hbad ⟨[], [], rfl, rfl, rfl⟩).elim
    | succ fuel ih =>
      intro r s a n v h hbad
      cases r with
      | nil =>
        cases s with
        | nil => exact (hbad ⟨[], [], rfl, rfl, rfl⟩).elim
        | cons b s =>
          refine ⟨true, st x y [] (b :: s) a o n [] [], ?_, rfl, rfl, rfl⟩
          exact (Run.single rfl).le (by omega)
      | cons b r =>
        let w := b :: r
        have first : RunLe prog 1 ⟨some .loop, v, st x y w s a o n [] []⟩
            ⟨some (.split .a .read), true, st x y w s a o n [] []⟩ := (Run.single rfl).le le_rfl
        cases hr : undelimit w with
        | none =>
          obtain ⟨v', T, bad, hx, hy, ho⟩ :=
            bad_split .a (st x y w s a o n [] []) true hr rfl rfl
          refine ⟨v', T, (first.trans bad).mono ?_, hx, hy, ho⟩
          change 1 + (w.length + 1) ≤ 4 * (w.length + s.length) + 1
          dsimp only [w]
          simp only [List.length_cons]
          omega
        | some pr =>
          obtain ⟨p, rr⟩ := pr
          have hwr := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hr
          have hl : (b :: r).length = 2 * p.length + 1 + rr.length := by
            change w.length = _
            rw [hwr, List.length_append, length_delimit]
          obtain ⟨v₁, left⟩ := split_left x y p rr s a o n true
          rw [hwr] at first
          have pref := first.trans left
          rw [← hwr] at pref
          cases hs : undelimit s with
          | none =>
            obtain ⟨v', T, bad, hx, hy, ho⟩ :=
              bad_split .b (st x y rr s a o n p []) v₁ hs rfl rfl
            refine ⟨v', T, (pref.trans bad).mono ?_, hx, hy, ho⟩
            change _ + (s.length + 1) ≤ _
            omega
          | some pr =>
            obtain ⟨q, ss⟩ := pr
            have hws := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hs
            have hslen : s.length = 2 * q.length + 1 + ss.length := by
              rw [hws, List.length_append, length_delimit]
            have htail : ¬ Aligned rr ss := by
              intro ha
              apply hbad
              change Aligned w s
              rw [hwr, hws]
              exact aligned_frame p q rr ss ha
            rw [hws] at pref
            obtain ⟨v₂, right⟩ := split_right x y p q rr ss a o n v₁
            obtain ⟨v₃, d, cmp⟩ := compare_raw x y rr ss a o p q n v₂
            have emit := emit_run x y rr ss a o n d v₃
            obtain ⟨v', T, rest, hx, hy, ho⟩ := ih rr ss (d :: a)
              (n + if d then 1 else 0) v₃ (by omega) htail
            have all := ((((pref.trans right).trans cmp).trans emit).trans rest)
            rw [← hws] at all
            exact ⟨v', T, all.mono (by omega), hx, hy, ho⟩
  exact aux (r.length + s.length) r s a n v le_rfl hbad

/- Malformed framing or unequal frame counts reject in linear bit time. The original words and
previous mask output survive. Private tapes may still contain partial data on failure. -/
theorem run_bad_raw (x y o : List Bool) (n : ℕ) (v : Bool) (h : ¬ Aligned x y) :
    ∃ v' T, RunLe prog (6 * (x.length + y.length) + 5) ⟨some start, v, initial x y o n⟩
      ⟨some .bad, v', T⟩ ∧ T (.source .a) = x ∧ T (.source .b) = y ∧ T .output = o := by
  obtain ⟨v', T, hr, hx, hy, ho⟩ := reject_scan x y x y [] o n false h
  exact ⟨v', T, ((copy_both x y o n v).trans hr).mono (by omega), hx, hy, ho⟩

end Cslib.Complexity.ClosestPositionMask
