/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.CTLStarFreshAtom
public import CSLibExt.Logics.LTL.DecidableModelChecking
public import CSLibExt.Logics.LTL.BuchiSize
public import Mathlib.Computability.TuringMachine.StackTuringMachine

/-!
# CTL* model checking by reduction to LTL

The reduction visits quantified state-formula occurrences in postorder. Original atoms
and fresh indices have disjoint types. Each new label is a materialized Boolean row;
universal quantifiers are processed as negated existential quantifiers of negated paths.

The complexity statement uses finite binary encodings and actual steps of finite-memory,
finite-alphabet stack machines. Model size is the length of the explicit transition and
labelling tables, including their dimensions. Only the finitely many original propositions
relevant to an input need be enumerated; there is no finite-universe assumption on CTL* atoms.
-/

@[expose] public section

namespace Cslib.CTLStarModelCheckingWanted

open CTLStar

/-- Existential LTL satisfaction, computed by complementing a universal check of its negation. -/
def existsB {S A : Type*} [Fintype S] [DecidableEq S]
    (lts : LTS S Unit) [∀ s a t, Decidable (lts.Tr s a t)]
    (v : S → A → Bool) (π : LTL.Formula A) (s : S) : Bool :=
  !LTL.ModelChecking.checkB lts {s} (fun t a => v t a = true) (.not π)

/-- The executable existential test at `s` is true exactly when some path from `s` satisfies the
embedded LTL formula, in CTL* semantics. -/
theorem existsB_iff {S A : Type*} [Fintype S] [DecidableEq S]
    (lts : LTS S Unit) [∀ s a t, Decidable (lts.Tr s a t)]
    (v : S → A → Bool) (π : LTL.Formula A) (s : S) :
    existsB lts v π s = true ↔
      StateSat lts (fun t a => v t a = true) (.exists (embedLTL π)) s := by
  classical
  rw [existsB, Bool.not_eq_true', Bool.eq_false_iff]
  change (¬ LTL.ModelChecking.checkB lts {s} (fun t a => v t a = true) (.not π) = true) ↔ _
  rw [LTL.ModelChecking.checkB_iff]
  constructor
  · intro h
    by_contra hn
    apply h
    intro w hw
    obtain ⟨h0, hrun⟩ := (LTL.ModelChecking.isRun_iff lts {s} w).mp hw
    change ¬ LTL.Word.Satisfies (fun t a => v t a = true) w π
    intro hπ
    apply hn
    refine ⟨fun i => w i, ?_, hrun, ?_⟩
    · simpa using h0
    · exact (embedLTL_sat π _).mpr hπ
  · rintro ⟨run, h0, hrun, hπ⟩ h
    have hw : LTL.ModelChecking.IsRun lts {s} ⟨run⟩ :=
      (LTL.ModelChecking.isRun_iff lts {s} ⟨run⟩).mpr
        ⟨by simpa using h0, hrun⟩
    exact h ⟨run⟩ hw ((embedLTL_sat π run).mp hπ)

/-- The fresh-atom abstraction lemma holds when the fresh atom's label is computed by the LTL
checker. -/
theorem replace_with_existsB {S A : Type*} [Fintype S] [DecidableEq S]
    (lts : LTS S Unit) [∀ s a t, Decidable (lts.Tr s a t)]
    (v : S → A → Bool) (π : LTL.Formula A) :
    (∀ φ s, StateSat lts (fun t a => v t a = true) φ s ↔
      StateSat lts (fun t a => Option.elim a (existsB lts v π t = true)
        (fun b => v t b = true))
        (φ.replaceStateSubformula (.exists (embedLTL π))) s) ∧
    (∀ ρ run, PathSat lts (fun t a => v t a = true) ρ run ↔
      PathSat lts (fun t a => Option.elim a (existsB lts v π t = true)
        (fun b => v t b = true))
        (ρ.replaceStateSubformula (.exists (embedLTL π))) run) := by
  have hv : (fun t a => Option.elim a
      (StateSat lts (fun s b => v s b = true) (.exists (embedLTL π)) t)
      (fun b => v t b = true)) =
      (fun t a => Option.elim a (existsB lts v π t = true)
        (fun b => v t b = true)) := by
    funext t a
    cases a with
    | none => exact propext (existsB_iff lts v π t).symm
    | some b => rfl
  simpa only [hv] using stateSat_pathSat_replace_state_subformula lts
    (fun t a => v t a = true) (.exists (embedLTL π))

mutual
/-- Number of occurrences in a CTL* state-formula syntax tree. -/
def stateSize {A : Type*} : StateFormula A → ℕ
  | .atom _ | .top => 1
  | .not φ => stateSize φ + 1
  | .and φ ψ => stateSize φ + stateSize ψ + 1
  | .exists π | .forall π => pathSize π + 1

/-- Number of occurrences in a CTL* path-formula syntax tree. -/
def pathSize {A : Type*} : PathFormula A → ℕ
  | .state φ => stateSize φ + 1
  | .not π | .next π => pathSize π + 1
  | .and π ρ | .until π ρ => pathSize π + pathSize ρ + 1
end

/-- A finite state-labelled transition system presented by Boolean transition and proposition
tables; totality is not required here. -/
structure Model (n k : ℕ) where
  transition : Fin n → Fin n → Bool
  label : Fin n → Fin k → Bool

/-- The canonical LTS associated with a Kripke transition table. -/
def Model.lts {n k : ℕ} (M : Model n k) : LTS (Fin n) Unit where
  Tr s _ t := M.transition s t = true

instance Model.ltsTrDecidable {n k : ℕ} (M : Model n k) (s : Fin n) (a : Unit)
    (t : Fin n) : Decidable (M.lts.Tr s a t) :=
  inferInstanceAs (Decidable (M.transition s t = true))

/-- The current valuation, retaining original labels and looking up materialized fresh rows. -/
def valuation {n k : ℕ} (M : Model n k) (rows : List (List Bool))
    (s : Fin n) : Fin k ⊕ ℕ → Bool
  | .inl a => M.label s a
  | .inr i => (rows.getD i []).getD s.val false

/-- Reduction data: the compiled formula, fresh label rows, and the paths checked in order. -/
structure Reduction (n k : ℕ) where
  formula : LTL.Formula (Fin k ⊕ ℕ)
  rows : List (List Bool)
  queries : List (LTL.Formula (Fin k ⊕ ℕ))

/-- Process one quantified path after its inner quantified state formulas have been eliminated. -/
def abstractPath {n k : ℕ} (M : Model n k) (r : Reduction n k)
    (universal : Bool) : Reduction n k :=
  let π := if universal then .not r.formula else r.formula
  let row := List.ofFn fun s : Fin n => existsB M.lts (valuation M r.rows) π s
  let atom := LTL.Formula.atom (.inr r.rows.length)
  ⟨if universal then .not atom else atom, r.rows ++ [row], r.queries ++ [π]⟩

mutual
/-- Postorder elimination of path quantifiers from a CTL* state formula. -/
def reduceState {n k : ℕ} (M : Model n k) :
    StateFormula (Fin k) → Reduction n k → Reduction n k
  | .atom a, r => { r with formula := .atom (.inl a) }
  | .top, r => { r with formula := .top }
  | .not φ, r =>
      let q := reduceState M φ r
      { q with formula := .not q.formula }
  | .and φ ψ, r =>
      let q := reduceState M φ r
      let t := reduceState M ψ q
      { t with formula := .and q.formula t.formula }
  | .exists π, r => abstractPath M (reducePath M π r) false
  | .forall π, r => abstractPath M (reducePath M π r) true

/-- Compile a path into LTL, processing embedded state formulas before the enclosing quantifier. -/
def reducePath {n k : ℕ} (M : Model n k) :
    PathFormula (Fin k) → Reduction n k → Reduction n k
  | .state φ, r => reduceState M φ r
  | .not π, r =>
      let q := reducePath M π r
      { q with formula := .not q.formula }
  | .and π ρ, r =>
      let q := reducePath M π r
      let t := reducePath M ρ q
      { t with formula := .and q.formula t.formula }
  | .next π, r =>
      let q := reducePath M π r
      { q with formula := .next q.formula }
  | .until π ρ, r =>
      let q := reducePath M π r
      let t := reducePath M ρ q
      { t with formula := .until q.formula t.formula }
end

/-- The complete reduction, starting with no fresh propositions. -/
def reduce {n k : ℕ} (M : Model n k) (φ : StateFormula (Fin k)) : Reduction n k :=
  reduceState M φ ⟨.top, [], []⟩

/-- Evaluation on a constant word; on the propositional fragment this reads only its labels. -/
def evalLabels {A : Type*} (v : A → Bool) : LTL.Formula A → Bool
  | .atom a => v a
  | .top => true
  | .not φ => !evalLabels v φ
  | .and φ ψ => evalLabels v φ && evalLabels v ψ
  | .next φ => evalLabels v φ
  | .until _ ψ => evalLabels v ψ

/-- Recognize the propositional fragment of the existing LTL syntax. -/
def propositional {A : Type*} : LTL.Formula A → Prop
  | .atom _ | .top => True
  | .not φ => propositional φ
  | .and φ ψ => propositional φ ∧ propositional ψ
  | .next _ | .until _ _ => False

/-- All fresh references in a compiled formula precede a given fresh index. -/
def referencesBefore {k : ℕ} (i : ℕ) : LTL.Formula (Fin k ⊕ ℕ) → Prop
  | .atom (.inl _) | .top => True
  | .atom (.inr j) => j < i
  | .not φ | .next φ => referencesBefore i φ
  | .and φ ψ | .until φ ψ => referencesBefore i φ ∧ referencesBefore i ψ

/-- A prefix-free unary natural-number code. -/
def codeNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

mutual
/-- Prefix encoding of CTL* state formulas over a finite atom alphabet. -/
def codeState {k : ℕ} : StateFormula (Fin k) → List Bool
  | .atom a => codeNat 0 ++ codeNat a.val
  | .top => codeNat 1
  | .not φ => codeNat 2 ++ codeState φ
  | .and φ ψ => codeNat 3 ++ codeState φ ++ codeState ψ
  | .exists π => codeNat 4 ++ codePath π
  | .forall π => codeNat 5 ++ codePath π

/-- Prefix encoding of CTL* path formulas. -/
def codePath {k : ℕ} : PathFormula (Fin k) → List Bool
  | .state φ => codeNat 0 ++ codeState φ
  | .not π => codeNat 1 ++ codePath π
  | .and π ρ => codeNat 2 ++ codePath π ++ codePath ρ
  | .next π => codeNat 3 ++ codePath π
  | .until π ρ => codeNat 4 ++ codePath π ++ codePath ρ
end

/-- Prefix encoding of compiled LTL; even atom codes are original, odd codes are fresh. -/
def codeLTL {k : ℕ} : LTL.Formula (Fin k ⊕ ℕ) → List Bool
  | .atom (.inl a) => codeNat 0 ++ codeNat (2 * a.val)
  | .atom (.inr i) => codeNat 0 ++ codeNat (2 * i + 1)
  | .top => codeNat 1
  | .not φ => codeNat 2 ++ codeLTL φ
  | .and φ ψ => codeNat 3 ++ codeLTL φ ++ codeLTL ψ
  | .next φ => codeNat 4 ++ codeLTL φ
  | .until φ ψ => codeNat 5 ++ codeLTL φ ++ codeLTL ψ

/-- Explicit model encoding, with transition and valuation matrices in row order. -/
def codeModel {n k : ℕ} (M : Model n k) : List Bool :=
  codeNat n ++ codeNat k ++
    (List.ofFn fun s : Fin n => List.ofFn fun t : Fin n => M.transition s t).flatten ++
    (List.ofFn fun s : Fin n => List.ofFn fun a : Fin k => M.label s a).flatten

/-- Encoding of a universal LTL check of a negated query at one initial state. -/
def codeCheck {n k : ℕ} (M : Model n k) (rows : List (List Bool))
    (π : LTL.Formula (Fin k ⊕ ℕ)) (s : Fin n) : List Bool :=
  codeModel M ++ codeNat rows.length ++ rows.flatten ++ codeNat s.val ++ codeLTL (.not π)

/-- Observable reduction output: final labels, propositional formula, queries, and fresh rows. -/
def codeOutput {n k : ℕ} (M : Model n k) (r : Reduction n k) : List Bool :=
  (List.ofFn fun s : Fin n => evalLabels (valuation M r.rows s) r.formula) ++
    codeLTL r.formula ++ codeNat r.queries.length ++
    (r.queries.map codeLTL).flatten ++ r.rows.flatten

/-- A stack machine with finite control, finite internal memory, and binary stacks. -/
structure Machine where
  stackCount : ℕ
  controlCount : ℕ
  memoryCount : ℕ
  stackCount_pos : 0 < stackCount
  controlCount_pos : 0 < controlCount
  memoryCount_pos : 0 < memoryCount
  program : Fin controlCount → Turing.TM2.Stmt (fun _ : Fin stackCount => Bool)
    (Fin controlCount) (Fin memoryCount)

/-- Initial configuration, with the input on stack zero. -/
def Machine.initial (P : Machine) (input : List Bool) :
    Turing.TM2.Cfg (fun _ : Fin P.stackCount => Bool) (Fin P.controlCount) (Fin P.memoryCount) :=
  ⟨some ⟨0, P.controlCount_pos⟩, ⟨0, P.memoryCount_pos⟩,
    fun i => if i.val = 0 then input else []⟩

/-- One real stack-machine step, leaving a halted configuration unchanged. -/
def Machine.advance (P : Machine)
    (c : Turing.TM2.Cfg (fun _ : Fin P.stackCount => Bool) (Fin P.controlCount)
      (Fin P.memoryCount)) :
    Turing.TM2.Cfg (fun _ : Fin P.stackCount => Bool) (Fin P.controlCount) (Fin P.memoryCount) :=
  (Turing.TM2.step P.program c).getD c

/-- Exact halting time and output on stack zero, measured by iteration of the machine's step
function. -/
def Runs (P : Machine) (input output : List Bool) (time : ℕ) : Prop :=
  let c := P.advance^[time] (P.initial input)
  c.l = none ∧ c.stk ⟨0, P.stackCount_pos⟩ = output ∧
    ∀ j < time, (P.advance^[j] (P.initial input)).l ≠ none

/-- **CTL* model checking by reduction to LTL.** On every finite total Kripke structure,
postorder abstraction terminates, leaves a propositional formula, and computes exactly
the states satisfying the input. Fresh rows contain precisely the existential answers to
the recorded LTL queries, and every query uses only earlier fresh propositions.

There are uniform finite stack machines for the reduction and its universal LTL checks.
Their exact halting times are polynomial in the explicit model size and exponential in
the CTL* syntax-tree size. The reduction's time is bounded by polynomial bookkeeping plus
the sum of the actual LTL-check times, with at most one batch of checks per state-subformula
occurrence. The finite proposition alphabet enumerates the input's relevant propositions;
it is a finite presentation, not a restriction on an ambient atom universe.

Source for the CTL* syntax and semantics and the path quantifiers: T. Willemse, *Algorithms for
Model Checking (2IW55)*, Lecture 1, “The temporal logics CTL*, CTL and LTL: syntax and
semantics”, Eindhoven University of Technology, 2008,
https://www.win.tue.nl/%7Etimw/teaching/amc/2008/week1.pdf.
The reduction combines the fresh-atom abstraction lemma with effective LTL model checking. -/
public theorem_wanted ctlstar_model_checking_wanted :
    ∃ (checker reducer : Machine) (C d e : ℕ), 0 < C ∧ 0 < e ∧
      ∀ (n k : ℕ) (M : Model n k) (φ : StateFormula (Fin k)), CTL.Serial M.lts →
        let r := reduce M φ
        propositional r.formula ∧ referencesBefore r.rows.length r.formula ∧
        r.rows.length = r.queries.length ∧ r.queries.length ≤ stateSize φ ∧
        (∀ row ∈ r.rows, row.length = n) ∧
        (∀ i : Fin r.queries.length,
          referencesBefore i.val (r.queries.get i) ∧
          (r.queries.get i).size ≤ stateSize φ + 1 ∧
          ∀ s : Fin n, (r.rows.getD i.val []).getD s.val false =
            existsB M.lts (valuation M (r.rows.take i.val)) (r.queries.get i) s) ∧
        (∀ s : Fin n, evalLabels (valuation M r.rows s) r.formula = true ↔
          StateSat M.lts (fun t a => M.label t a = true) φ s) ∧
        ∃ (time : ℕ) (checkTime : Fin r.queries.length → Fin n → ℕ),
          Runs reducer (codeModel M ++ codeState φ) (codeOutput M r) time ∧
          (∀ (i : Fin r.queries.length) (s : Fin n),
            Runs checker (codeCheck M (r.rows.take i.val) (r.queries.get i) s)
              [LTL.ModelChecking.checkB M.lts {s}
                (fun t a => valuation M (r.rows.take i.val) t a = true)
                (.not (r.queries.get i))] (checkTime i s) ∧
            checkTime i s ≤ C * ((codeModel M).length + n * i.val + 1) ^ d *
              2 ^ (e * (r.queries.get i).size)) ∧
          time ≤ C * ((codeModel M).length + 1) ^ d * (stateSize φ + 1) ^ d +
            C * (List.ofFn fun i : Fin r.queries.length =>
              (List.ofFn fun s : Fin n => checkTime i s).sum).sum ∧
          time ≤ C * ((codeModel M).length + 1) ^ d * 2 ^ (e * stateSize φ)

end Cslib.CTLStarModelCheckingWanted
