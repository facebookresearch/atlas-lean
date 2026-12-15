/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Input.ClosestNormalize
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Input.ClosestRowCheck
public import CSLibExt.Complexity.Parameterized.PermutationConsensus

@[expose] public section

/-! # Validating a canonical family of permutation rows -/

namespace Cslib.Complexity.ClosestRowsCheck

open Turing Function
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PolynomialEncoding ClosestValidityTools PermutationConsensus

set_option autoImplicit false

/- The original row family, a disposable copy, and row-checking scratch. -/
inductive K | source | scan | copyTmp | splitTmp | seedInput | seedTmp | row (k : ClosestRowCheck.K)
  deriving DecidableEq

instance : Fintype K where
  elems := {.source, .scan, .copyTmp, .splitTmp, .seedInput, .seedTmp} ∪ Finset.univ.image K.row
  complete k := by cases k <;> simp

/- First find the degree from one row, then iterate a checked single-row test. -/
inductive Lab | copy (seed : Bool) | restore (seed : Bool) | head
  | split (seed : Bool) (l : PairSplit.Lab) | count (l : ListCount.Lab)
  | clearScan | loop | row (l : ClosestRowCheck.Lab) | dropRow | good | bad
  deriving DecidableEq, Fintype

/- The output degree, in unary. -/
abbrev degreeStack : K := .row .degree

/- Entry to the validity checker. -/
abbrev start : Lab := .copy true

def splitKeys (seed : Bool) : SplitKeys K :=
  ⟨.scan, if seed then .seedInput else .row ClosestRowCheck.rowStack, .splitTmp,
    by cases seed <;> decide, by decide, by cases seed <;> decide⟩

def countEmb : SEmb (fun _ : ListCount.K => Bool) (fun _ : K => Bool) where
  e
    | .input => .seedInput
    | .scratch => .seedTmp
    | .count => degreeStack
  inj a b h := by cases a <;> cases b <;> first | rfl | contradiction
  ι _ := Equiv.refl Bool

def rowEmb : SEmb (fun _ : ClosestRowCheck.K => Bool) (fun _ : K => Bool) where
  e := K.row
  inj _ _ h := K.row.inj h
  ι _ := Equiv.refl Bool

def splitLabel (seed : Bool) : PairSplit.Lab → Lab
  | .good => if seed then .count .loop else .row .copyRow
  | .bad => .bad
  | l => .split seed l

def countLabel : ListCount.Lab → Lab
  | .good => .clearScan
  | .bad => .bad
  | l => .count l

def rowLabel : ClosestRowCheck.Lab → Lab
  | .good => .dropRow
  | .bad => .bad
  | l => .row l

/- A callable finite Boolean-stack validator of canonical row words. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy seed => moveB .source .copyTmp some id (.copy seed) (.restore seed)
  | .restore seed => splitB .copyTmp .source .scan some id id (.restore seed)
      (if seed then .head else .loop)
  | .head => .peek .scan (fun _ o => o.isSome) <|
      .goto fun b => if b then .split true .read else .bad
  | .split seed l => mapS (splitKeys seed).emb (splitLabel seed) (PairSplit.prog l)
  | .count l => mapS countEmb countLabel (ListCount.prog l)
  | .clearScan => cleanS [.scan] .clearScan (.copy false)
  | .loop => .peek .scan (fun _ o => o.isSome) <|
      .goto fun b => if b then .split false .read else .good
  | .row l => mapS rowEmb rowLabel (ClosestRowCheck.prog l)
  | .dropRow => cleanS [.row ClosestRowCheck.rowStack] .dropRow .loop
  | .good | .bad => .halt

private theorem embeds_split (b : Bool) :
    Embeds (splitKeys b).emb (splitLabel b) PairSplit.prog prog := by
  intro l
  cases l with
  | read | copy => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

private theorem embeds_count : Embeds countEmb countLabel ListCount.prog prog := by
  intro l
  cases l with
  | loop | block | bump | clear => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

private theorem embeds_row : Embeds rowEmb rowLabel ClosestRowCheck.prog prog := by
  intro l
  cases l with
  | good | bad => exact Or.inr rfl
  | _ => exact Or.inl rfl

/- The preserved source, scan remainder, degree, first-row count input, and current row. -/
def st (x r : List Bool) (n : ℕ) (p a : List Bool) : K → List Bool
  | .source => x
  | .scan => r
  | .copyTmp | .splitTmp | .seedTmp => []
  | .seedInput => p
  | .row k => ClosestRowCheck.st a n 0 0 [] [] k

/- Entry layout for a canonical row word, with empty scratch. -/
abbrev initial (x : List Bool) : K → List Bool := st x [] 0 [] []

private theorem copy_source (x : List Bool) (n : ℕ) (seed v : Bool) :
    RunLe prog (2 * x.length + 2) ⟨some (.copy seed), v, st x [] n [] []⟩
      ⟨some (if seed then .head else .loop), false, st x x n [] []⟩ := by
  have hr := copy_run (M := prog) (a := K.source) (b := K.scan) (t := K.copyTmp)
    (first := .copy seed) (second := .restore seed) (next := if seed then .head else .loop)
    rfl rfl (by decide) (by decide) (by decide) (st x [] n [] []) v rfl
  have he : update (st x [] n [] []) .scan (x ++ []) = st x x n [] [] := by
    funext k
    cases k <;> simp [st]
  exact he ▸ hr

private theorem split_frame (x p r : List Bool) (n : ℕ) (b v : Bool) :
    ∃ v', RunLe prog (2 * p.length + 2)
      ⟨some (.split b .read), v, st x (delimit p ++ r) n [] []⟩
      ⟨some (splitLabel b .good), v',
        st x r n (if b then p else []) (if b then [] else p)⟩ := by
  obtain ⟨v', hr⟩ := split_run (splitKeys b) (splitLabel b) (embeds_split b) p r
    (st x (delimit p ++ r) n [] []) v rfl (by cases b <;> rfl)
  refine ⟨v', ?_⟩
  have he : update (update (st x (delimit p ++ r) n [] []) (splitKeys b).src r) (splitKeys b).dst
      (p ++ st x (delimit p ++ r) n [] [] (splitKeys b).dst) =
        st x r n (if b then p else []) (if b then [] else p) := by
    funext k
    cases b <;> cases k <;> try rfl
    case false.row j =>
      cases j with
      | mem k => cases k <;> simp [splitKeys, st, ClosestRowCheck.st, ClosestCanonicalMember.st]
      | degree | fuel | temp | count k => rfl
    case true.seedInput => simp [splitKeys, st]
  exact he ▸ hr

private theorem count_first (row : List ℕ) (x r : List Bool) (v : Bool) :
    RunLe prog (4 * (bitEncode row).length + 1)
      ⟨some (.count .loop), v, st x r 0 (bitEncode row) []⟩
      ⟨some .clearScan, false, st x r row.length [] []⟩ := by
  apply embed_to embeds_count (ListCount.run_some (bitDecode_bitEncode row) [] v)
  · intro k; cases k <;> simp [countEmb, st, ListCount.st, ClosestRowCheck.st]
  · intro k; cases k <;> simp [countEmb, st, ListCount.st, ClosestRowCheck.st]
  · intro k hk
    cases k with
    | seedInput => exact (hk .input rfl).elim
    | row k => cases k with
      | degree => exact (hk .count rfl).elim
      | fuel | temp | count k | mem k => rfl
    | source | scan | copyTmp | splitTmp | seedTmp => rfl

private theorem clear_scan (x r : List Bool) (n : ℕ) (v : Bool) :
    RunLe prog (r.length + 1) ⟨some .clearScan, v, st x r n [] []⟩
      ⟨some (.copy false), false, st x [] n [] []⟩ := by
  have hr := ClosestValidityTools.clear_run (M := prog) (a := K.scan)
    (self := .clearScan) (next := .copy false) rfl (st x r n [] []) v
  have h : update (st x r n [] []) .scan [] = st x [] n [] [] := by
    funext k
    cases k <;> simp [st]
  exact h ▸ hr

private theorem drop_row (x r a : List Bool) (n : ℕ) (v : Bool) :
    RunLe prog (a.length + 1) ⟨some .dropRow, v, st x r n [] a⟩
      ⟨some .loop, false, st x r n [] []⟩ := by
  have hr := ClosestValidityTools.clear_run (M := prog) (a := K.row ClosestRowCheck.rowStack)
    (self := .dropRow) (next := .loop) rfl (st x r n [] a) v
  have h : update (st x r n [] a) (.row ClosestRowCheck.rowStack) [] = st x r n [] [] := by
    funext k
    cases k with
    | row k => cases k with
      | mem k => cases k <;> rfl
      | degree | fuel | temp | count k => rfl
    | source | scan | copyTmp | splitTmp | seedInput | seedTmp => rfl
  exact h ▸ hr

/- Exact preserved input and unary degree after counting the first canonical row. -/
theorem prepare (row : List ℕ) (rows : List (List ℕ)) (v : Bool) :
    let w := bitEncode (row :: rows)
    RunLe prog (8 * w.length + 10) ⟨some start, v, initial w⟩
      ⟨some .loop, false, st w w row.length [] []⟩ := by
  let w := bitEncode (row :: rows)
  let p := bitEncode row
  let r := bitEncode rows
  have hw : w = delimit p ++ r := rfl
  have first := copy_source w 0 true v
  have peek : RunLe prog 1 ⟨some .head, false, st w w 0 [] []⟩
      ⟨some (.split true .read), true, st w w 0 [] []⟩ := by
    rw [show st w w 0 [] [] = st w (delimit p ++ r) 0 [] [] by rw [← hw]]
    apply (Run.single ?_).le le_rfl
    cases p <;> rfl
  obtain ⟨u, read⟩ := split_frame w p r 0 true true
  rw [← hw] at read
  have hr := (((((first.trans peek).trans read).trans (count_first row w r u)).trans
    (clear_scan w r row.length false)).trans (copy_source w row.length false false))
  refine hr.mono ?_
  change _ ≤ 8 * w.length + 10
  have hlen := congrArg List.length hw
  rw [List.length_append, length_delimit] at hlen
  change (2 * w.length + 2 + 1) + (2 * p.length + 2) + (4 * p.length + 1) +
    (r.length + 1) + (2 * w.length + 2) ≤ _
  omega

/- Uniform per-row bound in the encoded family length. -/
def turnCost (B : ℕ) : ℕ := ClosestRowCheck.tick B * B + 12 * B + 11

private theorem validate_row (row : List ℕ) (x r : List Bool) (n B : ℕ) (v : Bool)
    (hw : (bitEncode row).length ≤ B) (hn : n ≤ B) :
    ∃ v' S, RunLe prog (turnCost B)
      ⟨some .loop, v, st x (delimit (bitEncode row) ++ r) n [] []⟩
      ⟨some (if row.Perm (List.range' 1 n) then .loop else .bad), v', S⟩ ∧
      S .source = x ∧ (row.Perm (List.range' 1 n) → S = st x r n [] []) := by
  let p := bitEncode row
  have first : RunLe prog 1 ⟨some .loop, v, st x (delimit p ++ r) n [] []⟩
      ⟨some (.split false .read), true, st x (delimit p ++ r) n [] []⟩ := by
    apply (Run.single ?_).le le_rfl
    cases p <;> rfl
  obtain ⟨v₁, frame⟩ := split_frame x p r n false true
  obtain ⟨v₂, T, hr, ht⟩ := ClosestRowCheck.run row n B v₁ hw hn
  obtain ⟨S, hm, ha, hf⟩ := runLe_embed rowLabel embeds_row hr
    (S' := st x r n [] p) (by intro k; simp [rowEmb, st, p])
  have hsrc : S .source = x := hf .source (by simp [rowEmb])
  have hmul := Nat.mul_le_mul_left (ClosestRowCheck.tick B) hn
  by_cases h : row.Perm (List.range' 1 n)
  · have he : S = st x r n [] p := by
      rw [ht h] at ha
      funext k
      cases k with
      | row k => simpa [rowEmb, st, p] using ha k
      | source | scan | copyTmp | splitTmp | seedInput | seedTmp =>
        exact hf _ (by intro j; simp [rowEmb])
    rw [he] at hm
    have h₂ : RunLe prog (ClosestRowCheck.tick B * n + (9 * B + 7))
        ⟨some (.row .copyRow), v₁, st x r n [] p⟩
        ⟨some .dropRow, v₂, st x r n [] p⟩ := by simpa [h, rowLabel] using hm
    refine ⟨false, st x r n [] [], ?_, rfl, fun _ => rfl⟩
    simp only [h, ite_true]
    apply (((first.trans frame).trans h₂).trans (drop_row x r p n v₂)).mono
    unfold turnCost
    have hp : p.length ≤ B := hw
    omega
  · have hb : RunLe prog (ClosestRowCheck.tick B * n + (9 * B + 7))
        ⟨some (.row .copyRow), v₁, st x r n [] p⟩
        ⟨some .bad, v₂, S⟩ := by simpa [h, rowLabel] using hm
    refine ⟨v₂, S, ?_, hsrc, fun hh => (h hh).elim⟩
    simp only [h, ite_false]
    apply ((first.trans frame).trans hb).mono
    unfold turnCost
    have hp : p.length ≤ B := hw
    omega

/- Iterate over canonical rows, keeping the complete original word on both outcomes. -/
theorem run_rows (rows : List (List ℕ)) (x : List Bool) (n B : ℕ) (v : Bool)
    (hw : (bitEncode rows).length ≤ B) (hn : n ≤ B) :
    let ok := rows.all fun row => decide (row.Perm (List.range' 1 n))
    ∃ v' S, RunLe prog (turnCost B * rows.length + 1)
      ⟨some .loop, v, st x (bitEncode rows) n [] []⟩
      ⟨some (if ok then .good else .bad), v', S⟩ ∧
      S .source = x ∧ (ok = true → S = st x [] n [] []) := by
  induction rows generalizing v with
  | nil =>
    exact ⟨false, st x [] n [] [], (Run.single rfl).le le_rfl, rfl, fun _ => rfl⟩
  | cons a rows ih =>
    let p := bitEncode a
    let r := bitEncode rows
    have he : bitEncode (a :: rows) = delimit p ++ r := rfl
    rw [he, List.length_append, length_delimit] at hw
    have hp : p.length ≤ B := by omega
    obtain ⟨v', S, step, hs, hT⟩ := validate_row a x r n B v hp hn
    by_cases ha : a.Perm (List.range' 1 n)
    · have hr : r.length ≤ B := by omega
      obtain ⟨v'', T, tail, hsource, hclean⟩ := ih v' hr
      rw [ite_eq_left ha, hT ha] at step
      refine ⟨v'', T, ?_, hsource, ?_⟩
      · simp only [List.all_cons, ha, decide_true, Bool.true_and, he]
        exact (step.trans tail).mono (by rw [List.length_cons, Nat.mul_succ]; omega)
      · simpa only [List.all_cons, ha, decide_true, Bool.true_and] using hclean
    · rw [ite_eq_right ha] at step
      refine ⟨v', S, ?_, hs, ?_⟩
      · simp only [List.all_cons, ha, decide_false, Bool.false_and, Bool.false_eq_true,
          ite_false, he]
        exact step.mono (by rw [List.length_cons, Nat.mul_succ]; omega)
      · simp [ha]

/- A uniform polynomial time bound solely in the canonical input's bit length. -/
def bound (B : ℕ) : ℕ := turnCost B * B + 8 * B + 11

/- The validator accepts exactly `wellFormed`. The input is preserved in both cases; on success
all other stacks but the unary first-row degree are empty. -/
theorem run (rows : List (List ℕ)) (v : Bool) :
    let w := bitEncode rows
    ∃ v' S, RunLe prog (bound w.length) ⟨some start, v, initial w⟩
      ⟨some (if wellFormed rows then .good else .bad), v', S⟩ ∧
      S .source = w ∧ (wellFormed rows = true → S = st w [] (rows.headD []).length [] []) := by
  cases rows with
  | nil =>
    have h := copy_source [] 0 true v
    have e : RunLe prog 1 ⟨some .head, false, initial []⟩ ⟨some .bad, false, initial []⟩ :=
      (Run.single rfl).le le_rfl
    refine ⟨false, initial [], (h.trans e).mono (by decide), rfl, ?_⟩
    simp [wellFormed]
  | cons a rows =>
    let w := bitEncode (a :: rows)
    let B := w.length
    have h₁ : (bitEncode a).length ≤ B := by
      change (bitEncode a).length ≤ (delimit (bitEncode a) ++ bitEncode rows).length
      rw [List.length_append, length_delimit]
      omega
    have hn : a.length ≤ B := (decoded_list_length_le (bitDecode_bitEncode a)).trans h₁
    have hcount : (a :: rows).length ≤ B := decoded_list_length_le (bitDecode_bitEncode _)
    obtain ⟨v', S, hr, hs, hc⟩ := run_rows (a :: rows) w a.length B false le_rfl hn
    have hlen := Nat.mul_le_mul_left (turnCost B) hcount
    refine ⟨v', S, ((prepare a rows v).trans hr).mono ?_, hs, hc⟩
    change 8 * B + 10 + (turnCost B * (a :: rows).length + 1) ≤ bound B
    unfold bound
    omega

/- Callable validation preserves every unrelated host stack and the canonical source on either
outcome. On success, the only additional populated stack is the unary degree. -/
theorem run_embedded {J L : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → L) {M : L → TM2.Stmt Γ L Bool}
    (hm : Embeds E φ prog M) (rows : List (List ℕ)) (v : Bool) (S : ∀ j, List (Γ j))
    (hS : Agree E (initial (bitEncode rows)) S) :
    ∃ v' T, RunLe M (bound (bitEncode rows).length) ⟨some (φ start), v, S⟩
      ⟨some (φ (if wellFormed rows then .good else .bad)), v', T⟩ ∧ Frame E S T ∧
      T (E.e .source) = S (E.e .source) ∧
      (wellFormed rows = true →
        Agree E (st (bitEncode rows) [] (rows.headD []).length [] []) T) := by
  obtain ⟨v', U, hr, hs, hc⟩ := run rows v
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed φ hm hr hS
  refine ⟨v', T, ht, hf, ?_, fun h => hc h ▸ ha⟩
  rw [ha .source, hs, hS .source]
  rfl

/- The row output of the checked raw normalizer is exactly the validator's canonical source. -/
theorem input_from_normalizer (rows : List (List ℕ)) (d : ℕ) :
    initial (ClosestNormalize.outputStacks rows d .rowsOut) = initial (bitEncode rows) := rfl

end Cslib.Complexity.ClosestRowsCheck
