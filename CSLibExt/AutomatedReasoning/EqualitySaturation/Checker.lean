/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.CongruenceClosure

/-!
# Checked ground merge-log replay over `GTerm`

A small executable replay kernel for ground equality certificates in the style of an
e-graph merge log. Input equations and recorded merges are finite lists of ground pairs;
a certificate step rewrites at a left/right position using one numbered equation, either
forward or backward, and a merge log is checked chronologically so that each entry may only
reuse earlier entries.

## Main definitions

* `Pos`: a position in a ground term, as a list of left/right choices (`false` goes left).
* `subtermAt` and `replaceAt`: checked subterm lookup and replacement, failing on descent
  through a constant or an invalid position.
* `CertStep`: one rewrite step, citing either an input equation (`ruleAt`) or an earlier
  recorded merge (`mergeAt`).
* `applyStep`, `applySteps` and `checkExplanation`: single-step, multi-step and
  endpoint-checked replay, all total via `Option`/`Bool`.
* `checkMergeLogFrom`, `checkMergeLog` and `recordedMerges`: chronological log checking
  from a starting merge list, log checking from the empty log, and the recorded pairs.

## Main results

* `egraph_explanation_sound`: if the log checks and the final explanation checks against
  the recorded merges, then the endpoints are related by `CongClosure` of the input
  equations. No assumption that the logged merges are valid is needed.
* `egraph_explanation_semantic`: the same hypotheses plus an interpretation satisfying
  every input equation give semantic equality of the evaluated endpoints.

## References

* The design specializes the first-order checker of the Isabelle Archive of Formal Proofs
  entry `Equality_Saturation_Checker` (BSD license) to ground binary terms without
  substitution:
  `thys/Equality_Saturation_Checker/Equality_Saturation_Checker.thy` (checked steps and
  explanation soundness) and `thys/Equality_Saturation_Checker/EGraph_Explanations.thy`
  (chronological merge-log soundness).
-/

@[expose] public section

namespace Cslib.AutomatedReasoning.EqualitySaturation

open MetaMathlibExt

/-- A position in a ground term: `[]` is the root, `false` descends left and `true`
descends right through `GTerm.app`. -/
abbrev Pos := List Bool

/-- Boolean equality on ground terms, by structural recursion on both sides. -/
def gtermEq : GTerm → GTerm → Bool
  | .const c₁, .const c₂ => decide (c₁ = c₂)
  | .app l₁ r₁, .app l₂ r₂ => gtermEq l₁ l₂ && gtermEq r₁ r₂
  | _, _ => false

/-- `gtermEq` agrees with propositional equality. -/
theorem gtermEq_eq_true {a b : GTerm} : gtermEq a b = true ↔ a = b := by
  induction a generalizing b with
  | const c₁ =>
    cases b with
    | const c₂ =>
      simp only [gtermEq]
      constructor
      · intro h
        have hc : c₁ = c₂ := of_decide_eq_true h
        rw [hc]
      · intro h
        have hc : c₁ = c₂ := by
          simp only [GTerm.const.injEq] at h
          exact h
        subst hc
        exact decide_eq_true rfl
    | app _ _ =>
      simp only [gtermEq]
      constructor
      · intro h
        simp at h
      · intro h
        cases h
  | app l₁ r₁ ihl ihr =>
    cases b with
    | const _ =>
      simp only [gtermEq]
      constructor
      · intro h
        simp at h
      · intro h
        cases h
    | app l₂ r₂ =>
      simp only [gtermEq]
      rw [Bool.and_eq_true_iff]
      rw [ihl, ihr]
      constructor
      · rintro ⟨rfl, rfl⟩
        rfl
      · intro h
        cases h
        exact ⟨rfl, rfl⟩

/-- Every ground term is `gtermEq`-equal to itself. -/
theorem gtermEq_refl (t : GTerm) : gtermEq t t = true :=
  gtermEq_eq_true.mpr rfl

/-- Checked subterm lookup: follow `p` from `t`, failing (`none`) on descent through a
constant or a position that does not exist. -/
def subtermAt (t : GTerm) : Pos → Option GTerm
  | [] => some t
  | false :: p =>
    match t with
    | .app l _ => subtermAt l p
    | .const _ => none
  | true :: p =>
    match t with
    | .app _ r => subtermAt r p
    | .const _ => none

/-- Checked replacement: replace the subterm of `t` at `p` by `u`, failing (`none`) on
an invalid position. -/
def replaceAt (t : GTerm) : Pos → GTerm → Option GTerm
  | [], u => some u
  | false :: p, u =>
    match t with
    | .app l r =>
      match replaceAt l p u with
      | some l' => some (.app l' r)
      | none => none
    | .const _ => none
  | true :: p, u =>
    match t with
    | .app l r =>
      match replaceAt r p u with
      | some r' => some (.app l r')
      | none => none
    | .const _ => none

/-- Lookup at the root returns the term itself. -/
theorem subtermAt_nil (t : GTerm) : subtermAt t [] = some t := by
  simp only [subtermAt]

/-- Replacement at the root returns the new subterm. -/
theorem replaceAt_nil (t u : GTerm) : replaceAt t [] u = some u := by
  simp only [replaceAt]

/-- Lookup through the left side of an application. -/
theorem subtermAt_app_left (l r : GTerm) (p : Pos) :
    subtermAt (.app l r) (false :: p) = subtermAt l p := by
  simp only [subtermAt]

/-- Lookup through the right side of an application. -/
theorem subtermAt_app_right (l r : GTerm) (p : Pos) :
    subtermAt (.app l r) (true :: p) = subtermAt r p := by
  simp only [subtermAt]

/-- Replacement through the left side of an application. -/
theorem replaceAt_app_left (l r : GTerm) (p : Pos) (u : GTerm) :
    replaceAt (.app l r) (false :: p) u =
      match replaceAt l p u with
      | some l' => some (.app l' r)
      | none => none := by
  simp only [replaceAt]

/-- Replacement through the right side of an application. -/
theorem replaceAt_app_right (l r : GTerm) (p : Pos) (u : GTerm) :
    replaceAt (.app l r) (true :: p) u =
      match replaceAt r p u with
      | some r' => some (.app l r')
      | none => none := by
  simp only [replaceAt]

/-- Lookup through a constant always fails. -/
theorem subtermAt_const (c : ℕ) (b : Bool) (p : Pos) :
    subtermAt (.const c) (b :: p) = none := by
  cases b <;> simp only [subtermAt]

/-- Replacement through a constant always fails. -/
theorem replaceAt_const (c : ℕ) (b : Bool) (p : Pos) (u : GTerm) :
    replaceAt (.const c) (b :: p) u = none := by
  cases b <;> simp only [replaceAt]

/-- Position-context closure: rewriting the subterm at a valid position by a closure step
rewrites the whole term. If `p` selects `s` in `t`, replacing it by `u` yields `t'`, and
`s` and `u` are related by the closure, then so are `t` and `t'`. -/
theorem replaceAt_cong {E : GTerm → GTerm → Prop} {p : Pos} {t s u t' : GTerm}
    (hsub : subtermAt t p = some s)
    (hrep : replaceAt t p u = some t')
    (h : CongClosure E s u) : CongClosure E t t' := by
  induction p generalizing t s u t' with
  | nil =>
    rw [subtermAt_nil] at hsub
    rw [replaceAt_nil] at hrep
    injection hsub with hsub'
    injection hrep with hrep'
    subst hsub'
    subst hrep'
    exact h
  | cons b p ih =>
    cases t with
    | const c =>
      rw [subtermAt_const] at hsub
      simp at hsub
    | app l r =>
      cases b with
      | false =>
        rw [subtermAt_app_left] at hsub
        rw [replaceAt_app_left] at hrep
        cases hr : replaceAt l p u with
        | none =>
          rw [hr] at hrep
          simp at hrep
        | some l' =>
          rw [hr] at hrep
          injection hrep with hrep'
          subst hrep'
          have hl : CongClosure E l l' := ih hsub hr h
          exact CongClosure.congr hl (CongClosure.refl r)
      | true =>
        rw [subtermAt_app_right] at hsub
        rw [replaceAt_app_right] at hrep
        cases hr : replaceAt r p u with
        | none =>
          rw [hr] at hrep
          simp at hrep
        | some r' =>
          rw [hr] at hrep
          injection hrep with hrep'
          subst hrep'
          have hrr : CongClosure E r r' := ih hsub hr h
          exact CongClosure.congr (CongClosure.refl l) hrr

/-- Rewrite orientation: use the cited equation left-to-right or right-to-left. -/
inductive Direction where
  | Forward
  | Backward
  deriving DecidableEq, BEq

/-- Orient a ground pair according to a direction. -/
def orientPair (d : Direction) (ab : GTerm × GTerm) : GTerm × GTerm :=
  match d with
  | .Forward => ab
  | .Backward => (ab.2, ab.1)

/-- One certificate step: rewrite at `pos` with the `idx`-th equation, either an input
equation (`ruleAt`) or an earlier recorded merge (`mergeAt`), in the given direction. -/
inductive CertStep where
  | ruleAt (pos : Pos) (idx : Nat) (dir : Direction)
  | mergeAt (pos : Pos) (idx : Nat) (dir : Direction)
  deriving DecidableEq, BEq

/-- Total list indexing: `nthOpt l i` is `some` of the `i`-th element, or `none` when
`i` is out of bounds. -/
def nthOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthOpt xs n

/-- The result of a successful `nthOpt` lookup is a member of the list. -/
theorem mem_of_nthOpt_eq_some {α : Type} {l : List α} {i : Nat} {x : α}
    (h : nthOpt l i = some x) : x ∈ l := by
  induction l generalizing i with
  | nil =>
    cases i with
    | zero =>
      simp only [nthOpt] at h
      cases h
    | succ n =>
      simp only [nthOpt] at h
      cases h
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [nthOpt, Option.some_inj] at h
      subst h
      exact List.Mem.head _
    | succ n =>
      simp only [nthOpt] at h
      simp only [List.mem_cons]
      exact Or.inr (ih h)

/-- Checked single-step replay: look up the cited equation, check that the source side
matches the subterm at the position, and replace it by the target side. Fails (`none`)
on an out-of-bounds index, an invalid position, or a source mismatch. -/
def applyStep (R Γ : List (GTerm × GTerm)) (st : CertStep) (t : GTerm) :
    Option GTerm :=
  match st with
  | .ruleAt p i d =>
    match nthOpt R i with
    | none => none
    | some ab =>
      match subtermAt t p with
      | none => none
      | some s =>
        match gtermEq s (orientPair d ab).1 with
        | true => replaceAt t p (orientPair d ab).2
        | false => none
  | .mergeAt p i d =>
    match nthOpt Γ i with
    | none => none
    | some ab =>
      match subtermAt t p with
      | none => none
      | some s =>
        match gtermEq s (orientPair d ab).1 with
        | true => replaceAt t p (orientPair d ab).2
        | false => none

/-- Checked multi-step replay: fold `applyStep` over the list, failing if any step fails. -/
def applySteps (R Γ : List (GTerm × GTerm)) : List CertStep → GTerm → Option GTerm
  | [], t => some t
  | st :: sts, t =>
    match applyStep R Γ st t with
    | none => none
    | some u => applySteps R Γ sts u

/-- Checked explanation: replay `sts` from `t` and check that the result equals `u`. -/
def checkExplanation (R Γ : List (GTerm × GTerm)) (sts : List CertStep)
    (t u : GTerm) : Bool :=
  match applySteps R Γ sts t with
  | some v => gtermEq v u
  | none => false

/-- The equations of a list of ground pairs, as a relation. -/
def eqsOf (R : List (GTerm × GTerm)) (t s : GTerm) : Prop :=
  (t, s) ∈ R

/-- Forward orientation keeps the pair as is. -/
theorem orientPair_forward (ab : GTerm × GTerm) :
    orientPair .Forward ab = ab := by
  simp only [orientPair]

/-- Backward orientation swaps the pair. -/
theorem orientPair_backward (ab : GTerm × GTerm) :
    orientPair .Backward ab = (ab.2, ab.1) := by
  simp only [orientPair]

/-- An oriented input equation is in the closure: forward uses the hypothesis, backward
uses symmetry. -/
theorem oriented_rule_cong {R : List (GTerm × GTerm)} {d : Direction}
    {ab : GTerm × GTerm} (hmem : ab ∈ R) :
    CongClosure (eqsOf R) (orientPair d ab).1 (orientPair d ab).2 := by
  cases d with
  | Forward =>
    simp only [orientPair] at *
    obtain ⟨a, b⟩ := ab
    simp only at hmem ⊢
    exact CongClosure.hyp hmem
  | Backward =>
    simp only [orientPair] at *
    obtain ⟨a, b⟩ := ab
    simp only at hmem ⊢
    exact CongClosure.symm (CongClosure.hyp hmem)

/-- An oriented merge whose unoriented pair is in the closure is itself in the closure. -/
theorem oriented_merge_cong {R : List (GTerm × GTerm)} {d : Direction}
    {ab : GTerm × GTerm} (h : CongClosure (eqsOf R) ab.1 ab.2) :
    CongClosure (eqsOf R) (orientPair d ab).1 (orientPair d ab).2 := by
  cases d with
  | Forward =>
    simp only [orientPair] at *
    obtain ⟨a, b⟩ := ab
    simp only at h ⊢
    exact h
  | Backward =>
    simp only [orientPair] at *
    obtain ⟨a, b⟩ := ab
    simp only at h ⊢
    exact CongClosure.symm h

/-- Single-step soundness: if every merge in `Γ` is in the closure of the input equations
and the step succeeds, then its endpoints are in the closure. -/
theorem applyStep_sound {R Γ : List (GTerm × GTerm)} {st : CertStep} {t u : GTerm}
    (hΓ : ∀ ab ∈ Γ, CongClosure (eqsOf R) ab.1 ab.2)
    (hstep : applyStep R Γ st t = some u) :
    CongClosure (eqsOf R) t u := by
  cases st with
  | ruleAt p i d =>
    simp only [applyStep] at hstep
    cases hR : nthOpt R i with
    | none =>
      simp [hR] at hstep
    | some ab =>
      simp only [hR] at hstep
      cases hsub : subtermAt t p with
      | none =>
        simp [hsub] at hstep
      | some s =>
        simp only [hsub] at hstep
        cases heq : gtermEq s (orientPair d ab).1 with
        | false =>
          simp [heq] at hstep
        | true =>
          simp only [heq] at hstep
          have hseq : s = (orientPair d ab).1 := gtermEq_eq_true.mp heq
          subst hseq
          have hmem : ab ∈ R := mem_of_nthOpt_eq_some hR
          have hbase : CongClosure (eqsOf R) (orientPair d ab).1 (orientPair d ab).2 :=
            oriented_rule_cong hmem
          exact replaceAt_cong hsub hstep hbase
  | mergeAt p i d =>
    simp only [applyStep] at hstep
    cases hG : nthOpt Γ i with
    | none =>
      simp [hG] at hstep
    | some ab =>
      simp only [hG] at hstep
      cases hsub : subtermAt t p with
      | none =>
        simp [hsub] at hstep
      | some s =>
        simp only [hsub] at hstep
        cases heq : gtermEq s (orientPair d ab).1 with
        | false =>
          simp [heq] at hstep
        | true =>
          simp only [heq] at hstep
          have hseq : s = (orientPair d ab).1 := gtermEq_eq_true.mp heq
          subst hseq
          have hmem : ab ∈ Γ := mem_of_nthOpt_eq_some hG
          have hbase : CongClosure (eqsOf R) (orientPair d ab).1 (orientPair d ab).2 :=
            oriented_merge_cong (hΓ ab hmem)
          exact replaceAt_cong hsub hstep hbase

/-- Multi-step soundness: replaying a list of steps stays in the closure. -/
theorem applySteps_sound {R Γ : List (GTerm × GTerm)} {sts : List CertStep}
    {t u : GTerm}
    (hΓ : ∀ ab ∈ Γ, CongClosure (eqsOf R) ab.1 ab.2)
    (hrun : applySteps R Γ sts t = some u) :
    CongClosure (eqsOf R) t u := by
  induction sts generalizing t with
  | nil =>
    simp only [applySteps, Option.some_inj] at hrun
    subst hrun
    exact CongClosure.refl _
  | cons st sts ih =>
    simp only [applySteps] at hrun
    cases hfirst : applyStep R Γ st t with
    | none =>
      simp [hfirst] at hrun
    | some v =>
      simp only [hfirst] at hrun
      have htv : CongClosure (eqsOf R) t v := applyStep_sound hΓ hfirst
      have hvu : CongClosure (eqsOf R) v u := ih hrun
      exact CongClosure.trans htv hvu

/-- Explanation soundness: a successful explanation proves the endpoints are related,
provided the merges it reuses are valid. -/
theorem checkExplanation_sound {R Γ : List (GTerm × GTerm)} {sts : List CertStep}
    {t u : GTerm}
    (hΓ : ∀ ab ∈ Γ, CongClosure (eqsOf R) ab.1 ab.2)
    (hcheck : checkExplanation R Γ sts t u = true) :
    CongClosure (eqsOf R) t u := by
  simp only [checkExplanation] at hcheck
  cases hrun : applySteps R Γ sts t with
  | none =>
    simp [hrun] at hcheck
  | some v =>
    simp only [hrun] at hcheck
    have hvu : v = u := gtermEq_eq_true.mp hcheck
    subst hvu
    exact applySteps_sound hΓ hrun

/-- A merge-log entry: the recorded ground pair together with its explanation, which may
only cite input equations and earlier entries. -/
abbrev MergeEntry := (GTerm × GTerm) × List CertStep

/-- Chronological log checking from a starting merge list: each entry's explanation must
succeed against the merges accumulated so far, which grow by appending the new pair. -/
def checkMergeLogFrom (R Γ : List (GTerm × GTerm)) : List MergeEntry → Bool
  | [] => true
  | (ab, sts) :: es =>
    checkExplanation R Γ sts ab.1 ab.2 && checkMergeLogFrom R (Γ ++ [ab]) es

/-- Log checking from the empty initial log. -/
def checkMergeLog (R : List (GTerm × GTerm)) (log : List MergeEntry) : Bool :=
  checkMergeLogFrom R [] log

/-- The recorded pairs of a merge log, in order. -/
def recordedMerges (log : List MergeEntry) : List (GTerm × GTerm) :=
  log.map (·.1)

/-- Chronological log soundness: if checking `es` from `Γ` succeeds and every merge of
`Γ` is in the closure, then every merge of `Γ` plus the entries of `es` is in the
closure. Each entry becomes usable only after its own explanation succeeds. -/
theorem checkMergeLogFrom_sound {R Γ : List (GTerm × GTerm)} {es : List MergeEntry}
    (hcheck : checkMergeLogFrom R Γ es = true)
    (hbase : ∀ ab ∈ Γ, CongClosure (eqsOf R) ab.1 ab.2) :
    ∀ ab ∈ Γ ++ es.map (·.1), CongClosure (eqsOf R) ab.1 ab.2 := by
  induction es generalizing Γ with
  | nil =>
    simp only [checkMergeLogFrom, List.map_nil, List.append_nil] at hcheck ⊢
    exact hbase
  | cons e es ih =>
    obtain ⟨ab, sts⟩ := e
    simp only [checkMergeLogFrom, Bool.and_eq_true_iff] at hcheck
    obtain ⟨hcert, hrest⟩ := hcheck
    have hab : CongClosure (eqsOf R) ab.1 ab.2 :=
      checkExplanation_sound hbase hcert
    have hext : ∀ ab' ∈ Γ ++ [ab], CongClosure (eqsOf R) ab'.1 ab'.2 := by
      intro ab' hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      cases hmem with
      | inl h => exact hbase _ h
      | inr h =>
        subst h
        exact hab
    have hall := ih hrest hext
    have heq : Γ ++ ((ab, sts) :: es).map (·.1) = (Γ ++ [ab]) ++ es.map (·.1) := by
      simp
    intro ab' hmem
    rw [heq] at hmem
    exact hall _ hmem

/-- Every recorded merge of a checked log is in the closure of the input equations. -/
theorem checked_merge_log_sound {R : List (GTerm × GTerm)} {log : List MergeEntry}
    {ab : GTerm × GTerm}
    (hlog : checkMergeLog R log = true)
    (hmem : ab ∈ recordedMerges log) :
    CongClosure (eqsOf R) ab.1 ab.2 := by
  simp only [checkMergeLog] at hlog
  have hbase : ∀ ab ∈ ([] : List (GTerm × GTerm)), CongClosure (eqsOf R) ab.1 ab.2 := by
    intro ab h
    simp at h
  have hall := checkMergeLogFrom_sound hlog hbase
  simp only [List.nil_append] at hall
  simp only [recordedMerges] at hmem
  exact hall ab hmem

/-- Main soundness: a checked log plus a checked final explanation against its recorded
merges prove the endpoints are related by the congruence closure of the input equations.
No assumption that the logged merges are valid is needed. -/
theorem egraph_explanation_sound {R : List (GTerm × GTerm)} {mlog : List MergeEntry}
    {sts : List CertStep} {t u : GTerm}
    (hlog : checkMergeLog R mlog = true)
    (hcert : checkExplanation R (recordedMerges mlog) sts t u = true) :
    CongClosure (eqsOf R) t u := by
  have hΓ : ∀ ab ∈ recordedMerges mlog, CongClosure (eqsOf R) ab.1 ab.2 := by
    intro ab hmem
    exact checked_merge_log_sound hlog hmem
  exact checkExplanation_sound hΓ hcert

/-- Semantic soundness: under an interpretation satisfying every input equation, a
checked log and final explanation give equal values. -/
theorem egraph_explanation_semantic {R : List (GTerm × GTerm)} {mlog : List MergeEntry}
    {sts : List CertStep} {t u : GTerm} {D : Type*} {f : ℕ → D} {op : D → D → D}
    (hsat : ∀ t s, (t, s) ∈ R → GTerm.eval f op t = GTerm.eval f op s)
    (hlog : checkMergeLog R mlog = true)
    (hcert : checkExplanation R (recordedMerges mlog) sts t u = true) :
    GTerm.eval f op t = GTerm.eval f op u := by
  have hclosure : CongClosure (eqsOf R) t u := egraph_explanation_sound hlog hcert
  have hE : ∀ t s, eqsOf R t s → GTerm.eval f op t = GTerm.eval f op s := by
    intro t s h
    simp only [eqsOf] at h
    exact hsat t s h
  exact congClosure_sound hE hclosure

end Cslib.AutomatedReasoning.EqualitySaturation
