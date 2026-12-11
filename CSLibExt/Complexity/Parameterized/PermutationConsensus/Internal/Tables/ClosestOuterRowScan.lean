/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # A timed canonical row scan with a pluggable radius checker -/

namespace Cslib.Complexity.ClosestOuterRowScan

open Turing Function MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PolynomialEncoding ClosestValidityTools

set_option autoImplicit false

/- Put the canonical candidate, current row, and unary radius on separate stacks. -/
def callStacks {J : Type} [DecidableEq J] (x y d : J) (a b : List Bool) (n : ℕ) : J → List Bool :=
  fun j => if j = x then a else if j = y then b else if j = d then cnt true n else []

/- An actual timed inner routine. Its input/output layout is identical at either return, so the
caller can reuse the same workspace. `Domain` can express the caller's permutation invariant. -/
structure Inner (J A : Type) [DecidableEq J] where
  /- Canonical candidate stack. -/
  candidate : J
  /- Canonical row currently being tested. -/
  tested : J
  /- Unary radius stack. -/
  budget : J
  /- Candidate and tested stacks differ. -/
  xy : candidate ≠ tested
  /- Candidate and radius stacks differ. -/
  xd : candidate ≠ budget
  /- Tested and radius stacks differ. -/
  yd : tested ≠ budget
  /- Inner entry label. -/
  entry : A
  /- Distinct exit labels for successful and failed radius tests. -/
  exit : Bool → A
  /- The local bit expected at entry. -/
  initial : Bool
  /- Distinct verdicts are routed to distinct labels. -/
  exit_injective : Injective exit
  /- The real inner transition program. -/
  prog : A → TM2.Stmt (fun _ : J => Bool) A Bool
  /- A terminal exit can be redirected into the caller. -/
  halt_exit : ∀ b, prog (exit b) = .halt
  /- Domain of the inner correctness claim. -/
  Domain : List ℕ → List ℕ → ℕ → Prop
  /- Pure radius test, with candidate first and tested row second. -/
  radius : List ℕ → List ℕ → ℕ → Bool
  /- The local time envelope on each input. -/
  cost : List ℕ → List ℕ → ℕ → ℕ
  /- The same finite program runs in its stated envelope and restores its whole call layout. -/
  runs : ∀ x y d, Domain x y d →
    ∃ v, RunLe prog (cost x y d)
      ⟨some entry, initial, callStacks candidate tested budget (bitEncode x) (bitEncode y) d⟩
      ⟨some (exit (radius x y d)), v,
        callStacks candidate tested budget (bitEncode x) (bitEncode y) d⟩

/- The untouched original row word, its disposable scan copy, and the inner workspace. -/
inductive K (J : Type) | rows | scan | copyTmp | splitTmp | inner (j : J)
  deriving DecidableEq, Fintype

/- Each row is split once; a false inner return goes directly to suffix cleanup. -/
inductive Lab (A : Type) | copy | restore | loop | split (l : PairSplit.Lab) | enter
  | inner (l : A) | clearY | clearScan | all | firstFail
  deriving DecidableEq, Fintype

variable {J A : Type} [DecidableEq J] (P : Inner J A)

/- The offending canonical row is returned on the inner runner's tested-row stack. -/
abbrev failedRow : K J := .inner P.tested

/- Preserve candidate, radius, original rows, and the row left in the tested slot. -/
def st (original scan candidate : List Bool) (d : ℕ) (tested : List Bool) : K J → List Bool
  | .rows => original
  | .scan => scan
  | .copyTmp | .splitTmp => []
  | .inner k => callStacks P.candidate P.tested P.budget candidate tested d k

/- At entry no disposal or inner scratch stack contains data. -/
abbrev initial (original candidate : List Bool) (d : ℕ) : K J → List Bool :=
  st P original [] candidate d []

/- List order matters: only the first failed radius check is returned. -/
def firstFailing (x : List ℕ) (d : ℕ) (rows : List (List ℕ)) : Option (List ℕ) :=
  rows.find? fun y => !(P.radius x y d)

/- The rows actually submitted to the checker, stopping after the first failure. -/
def inspected (x : List ℕ) (d : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => []
  | y :: ys => y :: if P.radius x y d then inspected x d ys else []

/- The sum of inner clocks, charged only up to and including the first failing row. -/
def charge (x : List ℕ) (d : ℕ) (rows : List (List ℕ)) : ℕ :=
  ((inspected P x d rows).map (fun y => P.cost x y d)).sum

/- The inspected prefix ends immediately at the first failed check. -/
theorem charge_cons (x y : List ℕ) (d : ℕ) (ys : List (List ℕ)) :
    charge P x d (y :: ys) = P.cost x y d +
      if P.radius x y d then charge P x d ys else 0 := by
  cases h : P.radius x y d <;> simp [charge, inspected, h]

/- A uniform per-row envelope also gives the usual number-of-rows times per-row bound. -/
theorem charge_le (x : List ℕ) (d B : ℕ) (rows : List (List ℕ))
    (h : ∀ y ∈ rows, P.cost x y d ≤ B) : charge P x d rows ≤ B * rows.length := by
  induction rows with
  | nil => simp [charge, inspected]
  | cons y ys ih =>
    have h₁ := h y List.mem_cons_self
    have h₂ := ih (fun z hz => h z (List.mem_cons_of_mem y hz))
    rw [charge_cons, List.length_cons, Nat.mul_succ]
    split <;> omega

def splitKeys : SplitKeys (K J) := ⟨.scan, failedRow P, .splitTmp,
  by simp, by simp, by simp⟩

def splitLabel : PairSplit.Lab → Lab A
  | .good => .enter
  | .bad => .firstFail
  | l => .split l

def innerEmb : SEmb (fun _ : J => Bool) (fun _ : K J => Bool) where
  e := K.inner
  inj _ _ h := K.inner.inj h
  ι _ := Equiv.refl Bool

variable [DecidableEq A]

def innerLabel (l : A) : Lab A :=
  if l = P.exit true then .clearY else if l = P.exit false then .clearScan else .inner l

private theorem innerLabel_exit (b : Bool) :
    innerLabel P (P.exit b) = if b then .clearY else .clearScan := by
  cases b <;> simp [innerLabel, P.exit_injective.ne Bool.false_ne_true]

/- The finite host runs one inner call at a time. After a failed call it discards the unused
bit suffix without splitting another row or calling the checker again. -/
def prog : Lab A → TM2.Stmt (fun _ : K J => Bool) (Lab A) Bool
  | .copy => moveB .rows .copyTmp some id .copy .restore
  | .restore => splitB .copyTmp .rows .scan some id id .restore .loop
  | .loop => .peek .scan (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .split .read) (.goto fun _ => .all)
  | .split l => mapS (splitKeys P).emb splitLabel (PairSplit.prog l)
  | .enter => .load (fun _ => P.initial) (.goto fun _ => innerLabel P P.entry)
  | .inner l => mapS innerEmb (innerLabel P) (P.prog l)
  | .clearY => cleanS [failedRow P] .clearY .loop
  | .clearScan => cleanS [.scan] .clearScan .firstFail
  | .all | .firstFail => .halt

private theorem embeds_split : Embeds (splitKeys P).emb splitLabel PairSplit.prog (prog P) := by
  intro l
  cases l with
  | read | copy => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

private theorem embeds_inner : Embeds innerEmb (innerLabel P) P.prog (prog P) := by
  intro l
  by_cases ht : l = P.exit true
  · exact Or.inr (ht ▸ P.halt_exit true)
  by_cases hf : l = P.exit false
  · exact Or.inr (hf ▸ P.halt_exit false)
  exact Or.inl (by simp [innerLabel, ht, hf, prog])

private theorem copy_rows (original x : List Bool) (d : ℕ) (v : Bool) :
    RunLe (prog P) (2 * original.length + 2) ⟨some .copy, v, initial P original x d⟩
      ⟨some .loop, false, st P original original x d []⟩ := by
  have hr := copy_run (M := prog P) (a := K.rows) (b := K.scan) (t := K.copyTmp)
    (first := .copy) (second := .restore) (next := .loop)
    rfl rfl (by simp) (by simp) (by simp) (initial P original x d) v rfl
  have he : update (initial P original x d) .scan (original ++ []) =
      st P original original x d [] := by
    funext k
    cases k <;> simp [st]
  exact he ▸ hr

omit [DecidableEq A] in
/- Read the tested-row stack, which is the offending row on a failed outer scan. -/
theorem tested_content (original scan x y : List Bool) (d : ℕ) :
    st P original scan x d y (failedRow P) = y := by
  simp [st, callStacks, P.xy.symm]

omit [DecidableEq A] in
private theorem update_tested (original scan x y z : List Bool) (d : ℕ) :
    update (st P original scan x d y) (failedRow P) z = st P original scan x d z := by
  funext k
  cases k with
  | inner j =>
    by_cases h : j = P.tested
    · subst j; simp [st, callStacks, P.xy.symm]
    · simp [st, callStacks, h]
  | rows | scan | copyTmp | splitTmp => rfl

omit [DecidableEq A] in
private theorem update_scan (original scan x y r : List Bool) (d : ℕ) :
    update (st P original scan x d y) .scan r = st P original r x d y := by
  funext k
  cases k <;> rfl

private theorem read_one (original p r x : List Bool) (d : ℕ) (v : Bool) :
    ∃ v', RunLe (prog P) (2 * p.length + 2)
      ⟨some (.split .read), v, st P original (delimit p ++ r) x d []⟩
      ⟨some .enter, v', st P original r x d p⟩ := by
  obtain ⟨v', hr⟩ := split_run (splitKeys P) splitLabel (embeds_split P) p r
    (st P original (delimit p ++ r) x d []) v rfl rfl
  change RunLe (prog P) _ _ ⟨some .enter, v',
    update (update (st P original (delimit p ++ r) x d []) .scan r) (failedRow P)
      (p ++ st P original (delimit p ++ r) x d [] (failedRow P))⟩ at hr
  rw [update_scan, tested_content, List.append_nil, update_tested] at hr
  exact ⟨v', hr⟩

private theorem invoke (original scan : List Bool) (x y : List ℕ) (d : ℕ) (v : Bool)
    (h : P.Domain x y d) :
    ∃ v', RunLe (prog P) (1 + P.cost x y d)
      ⟨some .enter, v, st P original scan (bitEncode x) d (bitEncode y)⟩
      ⟨some (if P.radius x y d then .clearY else .clearScan), v',
        st P original scan (bitEncode x) d (bitEncode y)⟩ := by
  let S := st P original scan (bitEncode x) d (bitEncode y)
  have first : RunLe (prog P) 1 ⟨some .enter, v, S⟩
      ⟨some (innerLabel P P.entry), P.initial, S⟩ := (Run.single rfl).le le_rfl
  obtain ⟨v', hr⟩ := P.runs x y d h
  have ha : Agree innerEmb
      (callStacks P.candidate P.tested P.budget (bitEncode x) (bitEncode y) d) S := by
    intro k; simp [innerEmb, S, st]
  have hr' := embed_to (embeds_inner P) hr ha ha (.refl _)
  rw [innerLabel_exit] at hr'
  exact ⟨v', first.trans hr'⟩

private theorem test_one (original tail : List Bool) (x y : List ℕ) (d : ℕ) (v : Bool)
    (h : P.Domain x y d) :
    ∃ v', RunLe (prog P) (2 * (bitEncode y).length + 4 + P.cost x y d)
      ⟨some .loop, v, st P original (delimit (bitEncode y) ++ tail) (bitEncode x) d []⟩
      ⟨some (if P.radius x y d then .clearY else .clearScan), v',
        st P original tail (bitEncode x) d (bitEncode y)⟩ := by
  let p := bitEncode y
  let S := st P original (delimit p ++ tail) (bitEncode x) d []
  have first : RunLe (prog P) 1 ⟨some .loop, v, S⟩ ⟨some (.split .read), true, S⟩ := by
    apply (Run.single ?_).le le_rfl
    have hhead : (delimit p ++ tail).head?.isSome = true := by
      dsimp only [p]
      cases bitEncode y <;> rfl
    simp only [prog, TM2.stepAux, S, st, hhead, id_eq, Bool.cond_true]
  obtain ⟨v₁, frame⟩ := read_one P original p tail (bitEncode x) d true
  obtain ⟨v', call⟩ := invoke P original tail x y d v₁ h
  refine ⟨v', ((first.trans frame).trans call).mono ?_⟩
  dsimp only [p]
  omega

private theorem clear_y (original scan x y : List Bool) (d : ℕ) (v : Bool) :
    RunLe (prog P) (y.length + 1) ⟨some .clearY, v, st P original scan x d y⟩
      ⟨some .loop, false, st P original scan x d []⟩ := by
  have hr := ClosestValidityTools.clear_run (M := prog P) (a := failedRow P)
    (self := .clearY) (next := .loop) rfl (st P original scan x d y) v
  rwa [tested_content, update_tested] at hr

private theorem clear_scan (original scan x y : List Bool) (d : ℕ) (v : Bool) :
    RunLe (prog P) (scan.length + 1) ⟨some .clearScan, v, st P original scan x d y⟩
      ⟨some .firstFail, false, st P original [] x d y⟩ := by
  have hr := ClosestValidityTools.clear_run (M := prog P) (a := K.scan)
    (self := .clearScan) (next := .firstFail) rfl (st P original scan x d y) v
  exact update_scan P original scan x y [] d ▸ hr

private theorem code_cons (y : List ℕ) (ys : List (List ℕ)) :
    bitEncode (y :: ys) = delimit (bitEncode y) ++ bitEncode ys := rfl

/- Scan after copying the outer row word. A false check branches to `clearScan`, which does not
parse or inspect any further row. The measured overhead excludes the inner clocks. -/
theorem run_scan (original : List Bool) (x : List ℕ) (d : ℕ) (rows : List (List ℕ)) (v : Bool)
    (h : ∀ y ∈ rows, P.Domain x y d) :
    let bad := firstFailing P x d rows
    RunLe (prog P) (5 * (bitEncode rows).length + 1 + charge P x d rows)
      ⟨some .loop, v, st P original (bitEncode rows) (bitEncode x) d []⟩
      ⟨some (if bad.isSome then .firstFail else .all), false,
        st P original [] (bitEncode x) d ((bad.map bitEncode).getD [])⟩ := by
  induction rows generalizing v with
  | nil => exact (Run.single rfl).le le_rfl
  | cons y ys ih =>
    let p := bitEncode y
    let r := bitEncode ys
    obtain ⟨v', hr⟩ := test_one P original r x y d v (h y List.mem_cons_self)
    cases hb : P.radius x y d with
    | false =>
      have hf := clear_scan P original r (bitEncode x) p d v'
      simp only [hb, Bool.false_eq_true, ite_false] at hr
      simp only [firstFailing, List.find?_cons, hb, Bool.not_false, Option.isSome_some, ite_true,
        Option.map_some, Option.getD_some, charge_cons, Bool.false_eq_true, ite_false, Nat.add_zero,
        code_cons, List.length_append, length_delimit]
      exact (hr.trans hf).mono (by dsimp only [p, r]; omega)
    | true =>
      have hy := clear_y P original r (bitEncode x) p d v'
      have ht := ih false (fun z hz => h z (List.mem_cons_of_mem y hz))
      simp only [hb, ite_true] at hr
      simp only [firstFailing, List.find?_cons, hb, Bool.not_true, charge_cons, ite_true,
        code_cons, List.length_append, length_delimit]
      exact ((hr.trans hy).trans ht).mono (by dsimp only [p, r]; omega)

/- Copy once, return the exact first failing row (or `all`), and preserve the original row word,
candidate and budget. All tapes except the three original inputs and optional offending row are
empty at exit. Inner time is the sum of the calls made, not a worst-case charge for all rows. -/
theorem run (x : List ℕ) (rows : List (List ℕ)) (d : ℕ) (v : Bool)
    (h : ∀ y ∈ rows, P.Domain x y d) :
    let w := bitEncode rows
    let bad := firstFailing P x d rows
    RunLe (prog P) (7 * w.length + 3 + charge P x d rows)
      ⟨some .copy, v, initial P w (bitEncode x) d⟩
      ⟨some (if bad.isSome then .firstFail else .all), false,
        st P w [] (bitEncode x) d ((bad.map bitEncode).getD [])⟩ := by
  let w := bitEncode rows
  have h₁ := copy_rows P w (bitEncode x) d v
  have h₂ := run_scan P w x d rows false h
  exact (h₁.trans h₂).mono (by dsimp only [w]; omega)

/- The hosted form leaves unrelated stacks unchanged and returns the exact clean scan layout. -/
theorem run_embedded {I L : Type} [DecidableEq I] {Γ : I → Type}
    (E : SEmb (fun _ : K J => Bool) Γ) (φ : Lab A → L) {M : L → TM2.Stmt Γ L Bool}
    (he : Embeds E φ (prog P) M) (x : List ℕ) (rows : List (List ℕ)) (d : ℕ) (v : Bool)
    (h : ∀ y ∈ rows, P.Domain x y d) (S : ∀ j, List (Γ j))
    (hS : Agree E (initial P (bitEncode rows) (bitEncode x) d) S) :
    let w := bitEncode rows
    let bad := firstFailing P x d rows
    ∃ T, RunLe M (7 * w.length + 3 + charge P x d rows) ⟨some (φ .copy), v, S⟩
      ⟨some (φ (if bad.isSome then .firstFail else .all)), false, T⟩ ∧ Frame E S T ∧
      Agree E (st P w [] (bitEncode x) d ((bad.map bitEncode).getD [])) T := by
  obtain ⟨T, hr, ha, hf⟩ := runLe_embed φ he (run P x rows d v h) hS
  exact ⟨T, hr, hf, ha⟩

end Cslib.Complexity.ClosestOuterRowScan
