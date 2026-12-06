/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.LTL.Syntax
public import CSLibExt.Logics.KripkeStructure
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

namespace MathlibExt.Logic.LTLPercentageOperatorsWanted

universe u v

/-- Atoms of LTL with percentage operators: a letter `a`; `Mφ` (majority in the past) and
`Hφ` (exactly half in the past) for a formula `φ`; and `MF a` (the letter `a` is the most
frequent in the past) for a letter `a`. -/
inductive PercentageAtom (Atom : Type u) : Type u where
  | letter (a : Atom)
  | majority (φ : Cslib.LTL.Formula (PercentageAtom Atom))
  | half (φ : Cslib.LTL.Formula (PercentageAtom Atom))
  | mostFrequent (a : Atom)

/-- LTL syntax with recursive past-counting expressions. -/
abbrev Formula (Atom : Type u) := Cslib.LTL.Formula (PercentageAtom Atom)

/-- The three percentage operators, each admitted separately: majority in the past `M`,
exactly half in the past `H`, and most frequent letter `MF`. -/
inductive Operator where
  | majority
  | half
  | mostFrequent

/-- The finally-only grammar; `none` is the base logic and `some op` adds only `op`. -/
inductive InFragment (Atom : Type u) (op : Option Operator) : Formula Atom → Prop where
  | letter (a : Atom) : InFragment Atom op (.atom (.letter a))
  | neg {φ : Formula Atom} :
      InFragment Atom op φ → InFragment Atom op (.not φ)
  | conj {φ ψ : Formula Atom} :
      InFragment Atom op φ → InFragment Atom op ψ → InFragment Atom op (.and φ ψ)
  | eventually {φ : Formula Atom} :
      InFragment Atom op φ → InFragment Atom op φ.eventually
  | majority {φ : Formula Atom} :
      op = some .majority → InFragment Atom op φ →
        InFragment Atom op (.atom (.majority φ))
  | half {φ : Formula Atom} :
      op = some .half → InFragment Atom op φ →
        InFragment Atom op (.atom (.half φ))
  | mostFrequent (a : Atom) :
      op = some .mostFrequent → InFragment Atom op (.atom (.mostFrequent a))

/-- Position satisfaction on words of length `n + 1` over sets of letters. -/
abbrev Satisfaction (Atom : Type u) :=
  (n : ℕ) → (Fin (n + 1) → Set Atom) → Fin (n + 1) → Formula Atom → Prop

/-- Number of satisfying positions strictly before the current position. -/
noncomputable def pastCount {Atom : Type u} (S : Satisfaction Atom) {n : ℕ}
    (w : Fin (n + 1) → Set Atom) (i : Fin (n + 1)) (φ : Formula Atom) : ℕ :=
  Nat.card {j : Fin (n + 1) // j < i ∧ S n w j φ}

/-- A word satisfies a formula at its first position. -/
def WordSatisfies {Atom : Type u} (S : Satisfaction Atom) {n : ℕ}
    (w : Fin (n + 1) → Set Atom) (φ : Formula Atom) : Prop :=
  S n w 0 φ

/-- Satisfiability in the selected fragment by a nonempty finite word. -/
def Satisfiable {Atom : Type u} (S : Satisfaction Atom) (op : Option Operator)
    (φ : Formula Atom) : Prop :=
  InFragment Atom op φ ∧ ∃ (n : ℕ) (w : Fin (n + 1) → Set Atom), WordSatisfies S w φ

/-- Finite states, total transitions, and finite labels, as required for model checking. -/
def ValidKripke {Atom : Type u} {State : Type v}
    (K : Cslib.KripkeStructure State Atom) : Prop :=
  Finite State ∧ Cslib.CTL.Serial K.lts ∧ ∀ s, Set.Finite {a | K.label s a}

/-- A trace labels an initialized finite run with `n` transitions and `n + 1` states. -/
def FiniteTrace {Atom : Type u} {State : Type v}
    (K : Cslib.KripkeStructure State Atom) (n : ℕ) (w : Fin (n + 1) → Set Atom) : Prop :=
  ∃ ss : ℕ → State, ss 0 ∈ K.initial ∧ K.lts.FiniteRun ss n ∧
    ∀ j : Fin (n + 1), w j = {a | K.label (ss j.val) a}

/-- Existential finite-trace model checking for a valid Kripke structure and fragment. -/
def ModelChecking {Atom : Type u} {State : Type v} (S : Satisfaction Atom)
    (K : Cslib.KripkeStructure State Atom) (op : Option Operator) (φ : Formula Atom) : Prop :=
  ValidKripke K ∧ InFragment Atom op φ ∧
    ∃ (n : ℕ) (w : Fin (n + 1) → Set Atom), FiniteTrace K n w ∧ WordSatisfies S w φ

/-- The clauses of the finite-word semantics, for a word `w` with positions `0, …, n` and a
position `i`, where `#φ(i)` counts the positions `j < i` satisfying `φ`: `w, i ⊨ a` iff
`a ∈ wᵢ`; negation and conjunction are Boolean; `F φ` holds iff `φ` holds at some `j` with
`i ≤ j ≤ n`, and `G φ` iff `φ` holds at every such `j`; `M φ` holds iff `i ≤ 2 #φ(i)`;
`H φ` holds iff `2 #φ(i) = i`; `MF a` holds iff `#b(i) ≤ #a(i)` for every letter `b`.
It also includes the identities `#φ(0) = 0`, that `M φ` and `H φ` hold at position `0`,
that `H φ` holds only at even positions, and that `H φ` holds iff both `M φ` and `M ¬φ`
hold. -/
structure SemanticsLaws {Atom : Type u} (S : Satisfaction Atom) : Prop where
  letter {n : ℕ} (w : Fin (n + 1) → Set Atom) (i : Fin (n + 1)) (a : Atom) :
    S n w i (.atom (.letter a)) ↔ a ∈ w i
  neg {n : ℕ} (w : Fin (n + 1) → Set Atom) (i : Fin (n + 1)) (φ : Formula Atom) :
    S n w i (.not φ) ↔ ¬S n w i φ
  conj {n : ℕ} (w : Fin (n + 1) → Set Atom) (i : Fin (n + 1)) (φ ψ : Formula Atom) :
    S n w i (.and φ ψ) ↔ S n w i φ ∧ S n w i ψ
  eventually {n : ℕ} (w : Fin (n + 1) → Set Atom) (i : Fin (n + 1)) (φ : Formula Atom) :
    S n w i φ.eventually ↔ ∃ j : Fin (n + 1), i ≤ j ∧ S n w j φ
  globally {n : ℕ} (w : Fin (n + 1) → Set Atom) (i : Fin (n + 1)) (φ : Formula Atom) :
    S n w i φ.always ↔ ∀ j : Fin (n + 1), i ≤ j → S n w j φ
  majority {n : ℕ} (w : Fin (n + 1) → Set Atom) (i : Fin (n + 1)) (φ : Formula Atom) :
    S n w i (.atom (.majority φ)) ↔ i.val ≤ 2 * pastCount S w i φ
  half {n : ℕ} (w : Fin (n + 1) → Set Atom) (i : Fin (n + 1)) (φ : Formula Atom) :
    S n w i (.atom (.half φ)) ↔ 2 * pastCount S w i φ = i.val
  mostFrequent {n : ℕ} (w : Fin (n + 1) → Set Atom) (i : Fin (n + 1)) (a : Atom) :
    S n w i (.atom (.mostFrequent a)) ↔
      ∀ b : Atom, pastCount S w i (.atom (.letter b)) ≤
        pastCount S w i (.atom (.letter a))
  countZero {n : ℕ} (w : Fin (n + 1) → Set Atom) (φ : Formula Atom) :
    pastCount S w 0 φ = 0
  majorityZero {n : ℕ} (w : Fin (n + 1) → Set Atom) (φ : Formula Atom) :
    S n w 0 (.atom (.majority φ))
  halfZero {n : ℕ} (w : Fin (n + 1) → Set Atom) (φ : Formula Atom) :
    S n w 0 (.atom (.half φ))
  halfEven {n : ℕ} (w : Fin (n + 1) → Set Atom) (i : Fin (n + 1)) (φ : Formula Atom) :
    S n w i (.atom (.half φ)) → Even i.val
  halfMajorities {n : ℕ} (w : Fin (n + 1) → Set Atom) (i : Fin (n + 1)) (φ : Formula Atom) :
    S n w i (.atom (.half φ)) ↔
      S n w i (.and (.atom (.majority φ)) (.atom (.majority (.not φ))))

/-- **LTL with percentage operators over finite words.** For a countably infinite alphabet,
supply position satisfaction with the atom, Boolean, inclusive-finally, majority-in-the-past,
exactly-half-in-the-past, and most-frequent-letter clauses in `SemanticsLaws`.
Counts exclude the current position; Half is stated as `2 #φ(i) = i`, so it never holds at
odd positions.
The zero-position, parity, and two-majorities identities are included.

`InFragment Atom none` is LTL_F; `InFragment Atom (some op)` adds only the chosen operator,
with arbitrary nesting. The ambient syntax reuses `Cslib.LTL.Formula`; its other constructors
are excluded by `InFragment`. The existing `Formula.always` is negated finally of negation.
`WordSatisfies` evaluates at zero, `Satisfiable` asks for a nonempty finite word, and
`ModelChecking` asks for some initialized finite trace of a `ValidKripke` structure.
Kripke structures reuse `Cslib.KripkeStructure` with finite states, total transitions, and
finite labels; no nonemptiness of the initial-state set is imposed.

Source: Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability:
Failure of adding frequencies to LTL", FoSSaCS 2021, pp. 82–101,
doi:10.1007/978-3-030-71995-1_5; arXiv:2007.01233v4, Section 2.
https://arxiv.org/abs/2007.01233v4 -/
public def_wanted percentageSemantics (Atom : Type u) [Countable Atom] [Infinite Atom] :
    {S : Satisfaction Atom // SemanticsLaws S}

end MathlibExt.Logic.LTLPercentageOperatorsWanted
