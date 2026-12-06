/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.Basic

/-!
# Register automata with guessing

Example 3 and Section 4 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021) consider register automata
"additionally equipped with the ability of guessing, that is, of updating the contents of their
registers with arbitrary atoms, possibly different from the one that comes with the current input
letter". The paper gives no further syntax. This module fixes a finite syntax that extends the
transition rules `(p, s, φ, st, q)` of Section 2 by one guessed atom per step.

A guessing rule `(p, s, φ, st, gs, q)` has, besides the data of an ordinary rule, an optional
register `gs` that receives a guessed atom `y`. Its guard `φ` is a quantifier-free formula over
the old registers `x₁, …, x_r`, the current input atom `x`, and the guessed atom `y`: in
`QFFormula Sig (r + 1)`, register variable `i.castSucc` is the old register `i`, register variable
`Fin.last r` is `y`, and the distinguished variable is `x`. A step from `p(a)` on `(s, x)` exists
when some atom `y` satisfies `φ` (with the partial semantics of Section 2: every register variable
used must be defined) and leads to `q(b)`, where `b` stores `x` into `st` and then `y` into `gs`.
Runs start with all registers empty, as in Section 2; acceptance is by a final accepting state.
A rule with `gs = none` may still constrain `y` in its guard without storing it; such a rule
behaves like one with the existential quantifier over `y` absorbed into the guard.

One atom is guessed per step, as in the nondeterministic reassignment of Kaminski and Zeitlin.
This suffices for Example 3, and the negative results built on it
(`CSLibExt.Computability.Automata.Register.GuessingRepeatedLetter`) hold for every stronger
model of guessing that contains these automata.

Guessing is the only change: there is a finite set of rules, and the guards are the same
quantifier-free formulas, now with one more variable. Ordinary register automata embed by lifting
their guards and never guessing (`RegisterAutomaton.toGuessing`).

## Main definitions

* `Cslib.Automata.Register.GuessingRule`, `Cslib.Automata.Register.GuessingAutomaton`: the syntax.
* `GuessingAutomaton.Step`, `GuessingAutomaton.Run`, `GuessingAutomaton.language`: the semantics.
* `Cslib.Automata.Register.IsGuessingNRARecognizable`,
  `Cslib.Automata.Register.IsOneGuessingNRARecognizable`: recognizability with guessing.
* `Cslib.Automata.Register.QFFormula.liftRegs`: a guard over `r` registers read over `r + 1`.
* `Cslib.Automata.Register.RegisterAutomaton.toGuessing`: the embedding of automata without
  guessing.

## Main results

* `QFFormula.evalPartial_liftRegs`: a lifted guard ignores the guessed atom.
* `RegisterAutomaton.language_toGuessing`: the embedding preserves the language, hence
  `IsNRARecognizable.toGuessing` and `IsOneNRARecognizable.toGuessing`.
* `GuessingAutomaton.language_equivariant`: languages of automata with guessing are equivariant.

Closure of automata with guessing under reversal, cited by the paper from Kaminski and Zeitlin,
is not formalized here.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 2–4 and Example 3.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal
open scoped Pointwise

/-! ### Guards over old registers, input, and one guessed atom -/

namespace QFFormula

variable {Sig : ℕ → Type*} {Atom : Type*} {r : ℕ}

/-- Read a guard over `r` registers as a guard over `r + 1` registers that does not mention the
last one (the guessed atom). -/
def liftRegs : QFFormula Sig r → QFFormula Sig (r + 1)
  | .top => .top
  | .bot => .bot
  | .eq u v => .eq (u.map Fin.castSucc) (v.map Fin.castSucc)
  | .rel R args => .rel R fun j => (args j).map Fin.castSucc
  | .neg φ => .neg φ.liftRegs
  | .and φ ψ => .and φ.liftRegs ψ.liftRegs
  | .or φ ψ => .or φ.liftRegs ψ.liftRegs

theorem evalVar_map_castSucc (reg : Fin (r + 1) → Atom) (x : Atom) (v : Option (Fin r)) :
    evalVar reg x (v.map Fin.castSucc) = evalVar (fun i => reg i.castSucc) x v := by
  cases v <;> rfl

theorem evalTotal_liftRegs (M : RelStructure Sig Atom) (reg : Fin (r + 1) → Atom) (x : Atom)
    (φ : QFFormula Sig r) :
    evalTotal M reg x φ.liftRegs ↔ evalTotal M (fun i => reg i.castSucc) x φ := by
  induction φ with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | eq u v => simp only [liftRegs, evalTotal, evalVar_map_castSucc]
  | rel R args => simp only [liftRegs, evalTotal, evalVar_map_castSucc]
  | neg φ ih => exact not_congr ih
  | and φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂

theorem mem_usedRegs_liftRegs {φ : QFFormula Sig r} {i : Fin (r + 1)} :
    i ∈ φ.liftRegs.usedRegs ↔ ∃ j ∈ φ.usedRegs, j.castSucc = i := by
  induction φ with
  | top => simp [liftRegs, usedRegs]
  | bot => simp [liftRegs, usedRegs]
  | eq u v =>
    cases u <;> cases v <;> simp [liftRegs, usedRegs, eq_comm]
  | rel R args =>
    simp only [liftRegs, usedRegs, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩
      cases h : args k with
      | none => simp [h] at hk
      | some j =>
        simp only [h, Option.map_some, Option.mem_toFinset, Option.mem_def,
          Option.some.injEq] at hk
        exact ⟨j, ⟨k, by simp [h]⟩, hk⟩
    · rintro ⟨j, ⟨k, hk⟩, rfl⟩
      refine ⟨k, ?_⟩
      cases h : args k with
      | none => simp [h] at hk
      | some j' =>
        simp only [h, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at hk
        simp [hk]
  | neg φ ih => exact ih
  | and φ ψ ih₁ ih₂ =>
    simp only [liftRegs, usedRegs, Finset.mem_union, ih₁, ih₂]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨j, Or.inl hj, rfl⟩
      · exact ⟨j, Or.inr hj, rfl⟩
    · rintro ⟨j, hj | hj, rfl⟩
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr ⟨j, hj, rfl⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [liftRegs, usedRegs, Finset.mem_union, ih₁, ih₂]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨j, Or.inl hj, rfl⟩
      · exact ⟨j, Or.inr hj, rfl⟩
    · rintro ⟨j, hj | hj, rfl⟩
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr ⟨j, hj, rfl⟩

/-- The valuation of guard variables: the old registers `a`, then the guessed atom `y`. -/
def guessVal (a : Fin r → Option Atom) (y : Atom) : Fin (r + 1) → Option Atom :=
  Fin.snoc (α := fun _ => Option Atom) a (some y)

@[simp]
theorem guessVal_castSucc (a : Fin r → Option Atom) (y : Atom) (i : Fin r) :
    guessVal a y i.castSucc = a i := by
  simp [guessVal]

@[simp]
theorem guessVal_last (a : Fin r → Option Atom) (y : Atom) :
    guessVal a y (Fin.last r) = some y := by
  simp [guessVal]

@[simp]
theorem guessVal_one (a : Fin 1 → Option Atom) (y : Atom) : guessVal a y 1 = some y :=
  guessVal_last a y

/-- A lifted guard ignores the guessed atom. -/
theorem evalPartial_liftRegs (M : RelStructure Sig Atom) (a : Fin r → Option Atom) (y x : Atom)
    (φ : QFFormula Sig r) :
    evalPartial M (guessVal a y) x φ.liftRegs ↔ evalPartial M a x φ := by
  unfold evalPartial
  refine and_congr ⟨fun h j hj => ?_, fun h i hi => ?_⟩ ?_
  · simpa using h j.castSucc (mem_usedRegs_liftRegs.mpr ⟨j, hj, rfl⟩)
  · obtain ⟨j, hj, rfl⟩ := mem_usedRegs_liftRegs.mp hi
    simpa using h j hj
  · rw [evalTotal_liftRegs]
    simp

end QFFormula

/-! ### Syntax and semantics of automata with guessing -/

/-- A transition rule `(p, s, φ, st, gs, q)` of a register automaton with guessing and `r`
registers. The guard `φ` is a quantifier-free formula over the old registers (register variables
`i.castSucc`), the guessed atom `y` (register variable `Fin.last r`), and the current input atom
(the distinguished variable). -/
structure GuessingRule (Q S : Type*) (Sig : ℕ → Type*) (r : ℕ) where
  /-- Source control state. -/
  src : Q
  /-- Finite input label. -/
  label : S
  /-- Quantifier-free guard over the old registers, the guessed atom, and the input atom. -/
  guard : QFFormula Sig (r + 1)
  /-- Optional register receiving the current input atom. -/
  store : Option (Fin r)
  /-- Optional register receiving the guessed atom; it is written after `store`. -/
  guess : Option (Fin r)
  /-- Target control state. -/
  dst : Q

/-- A nondeterministic register automaton with guessing over relational structure `M`, finite label
alphabet `S`, control states `Q`, and `r` registers. -/
structure GuessingAutomaton {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom)
    (S Q : Type*) (r : ℕ) where
  /-- Initial control states. -/
  init : Set Q
  /-- Accepting control states. -/
  accept : Set Q
  /-- Set of transition rules. -/
  rules : Set (GuessingRule Q S Sig r)
  /-- Finiteness of the transition rule set. -/
  rules_finite : rules.Finite

namespace GuessingAutomaton

variable {Sig : ℕ → Type*} {Atom S Q : Type*} {M : RelStructure Sig Atom} {r : ℕ}

/-- One step `c --(s, x)--> c'` with guessing: some rule applies with some guessed atom `y`. -/
def Step (A : GuessingAutomaton M S Q r) (c : Config Q Atom r) (p : S × Atom)
    (c' : Config Q Atom r) : Prop :=
  ∃ t ∈ A.rules, t.src = c.state ∧ t.label = p.1 ∧ t.dst = c'.state ∧
    ∃ y : Atom, QFFormula.evalPartial M (QFFormula.guessVal c.regs y) p.2 t.guard ∧
      c'.regs = Config.update (Config.update c.regs t.store p.2) t.guess y

/-- Multi-step run from configuration `c` to configuration `c'` along data word `w`. -/
inductive Run (A : GuessingAutomaton M S Q r) :
    Config Q Atom r → List (S × Atom) → Config Q Atom r → Prop
  | nil (c : Config Q Atom r) : Run A c [] c
  | cons {c c₁ c₂ : Config Q Atom r} {p : S × Atom} {w : List (S × Atom)} :
      Step A c p c₁ → Run A c₁ w c₂ → Run A c (p :: w) c₂

/-- Language of `A`: the words with a run from an initial state with empty registers to an
accepting state. -/
def language (A : GuessingAutomaton M S Q r) : Language (S × Atom) :=
  {w | ∃ q₀ ∈ A.init, ∃ c, A.Run (Config.init q₀) w c ∧ c.state ∈ A.accept}

theorem mem_language_iff (A : GuessingAutomaton M S Q r) (w : List (S × Atom)) :
    w ∈ A.language ↔ ∃ q₀ ∈ A.init, ∃ c, A.Run (Config.init q₀) w c ∧ c.state ∈ A.accept :=
  Iff.rfl

theorem guessVal_smul (π : RelAut M) (a : Fin r → Option Atom) (y : Atom) :
    QFFormula.guessVal (π • a) (π • y) = π • QFFormula.guessVal a y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [QFFormula.guessVal_last]
    change some (π • y) = Option.map (π • ·) (QFFormula.guessVal a y (Fin.last r))
    simp
  · simp only [QFFormula.guessVal_castSucc]
    change Option.map (π • ·) (a j) = Option.map (π • ·) (QFFormula.guessVal a y j.castSucc)
    simp

/-- Steps with guessing are equivariant: apply `π` also to the guessed atom. -/
theorem step_aut (A : GuessingAutomaton M S Q r) (π : RelAut M) {c c' : Config Q Atom r}
    {p : S × Atom} (h : A.Step c p c') : A.Step (π • c) (actLetter π p) (π • c') := by
  obtain ⟨t, ht, hsrc, hlab, hdst, y, hguard, hregs⟩ := h
  refine ⟨t, ht, hsrc, hlab, hdst, π • y, ?_, ?_⟩
  · change QFFormula.evalPartial M (QFFormula.guessVal (π • c.regs) (π • y)) (π • p.2) t.guard
    rw [guessVal_smul, QFFormula.evalPartial_aut]
    exact hguard
  · change π • c'.regs = Config.update (Config.update (π • c.regs) t.store (π • p.2)) t.guess
      (π • y)
    rw [Config.update_smul, Config.update_smul, hregs]

theorem run_aut (A : GuessingAutomaton M S Q r) (π : RelAut M) {c c' : Config Q Atom r}
    {w : List (S × Atom)} (h : A.Run c w c') : A.Run (π • c) (actWord π w) (π • c') := by
  induction h with
  | nil c => exact .nil _
  | cons hs _ ih => exact .cons (A.step_aut π hs) ih

/-- Every register automaton with guessing recognizes an equivariant data language. -/
theorem language_equivariant (A : GuessingAutomaton M S Q r) :
    IsEquivariantLang (RelAut M) A.language := by
  have key : ∀ (π : RelAut M) (w : List (S × Atom)), w ∈ A.language →
      actWord π w ∈ A.language := by
    rintro π w ⟨q₀, hq₀, c, hr, hacc⟩
    refine ⟨q₀, hq₀, π • c, ?_, hacc⟩
    have h := A.run_aut π hr
    rwa [Config.smul_init] at h
  rw [isEquivariantLang_iff]
  intro π w
  refine ⟨fun h => ?_, key π w⟩
  have h' := key π⁻¹ _ h
  rwa [actWord_inv_cancel] at h'

end GuessingAutomaton

/-! ### Recognizability with guessing -/

/-- A data language is recognizable with guessing over `M` if it is recognized by some register
automaton with guessing, a positive number of registers, and finitely many control states. -/
def IsGuessingNRARecognizable {Sig : ℕ → Type*} {Atom S : Type*} (M : RelStructure Sig Atom)
    (L : Language (S × Atom)) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (Q : Type) (_ : Finite Q) (A : GuessingAutomaton M S Q r),
    A.language = L

/-- A data language is recognizable with guessing and one register over `M`. -/
def IsOneGuessingNRARecognizable {Sig : ℕ → Type*} {Atom S : Type*} (M : RelStructure Sig Atom)
    (L : Language (S × Atom)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : GuessingAutomaton M S Q 1), A.language = L

theorem IsOneGuessingNRARecognizable.toGuessingNRA {Sig : ℕ → Type*} {Atom S : Type*}
    {M : RelStructure Sig Atom} {L : Language (S × Atom)}
    (h : IsOneGuessingNRARecognizable M L) : IsGuessingNRARecognizable M L := by
  obtain ⟨Q, hQ, A, hA⟩ := h
  exact ⟨1, Nat.one_pos, Q, hQ, A, hA⟩

/-! ### Automata without guessing embed -/

section Embedding

variable {Sig : ℕ → Type*} {Atom S Q : Type*} {M : RelStructure Sig Atom} {r : ℕ}

/-- An ordinary rule as a guessing rule: lift the guard and never guess. -/
def TransitionRule.toGuessing (t : TransitionRule Q S Sig r) : GuessingRule Q S Sig r :=
  ⟨t.src, t.label, t.guard.liftRegs, t.store, none, t.dst⟩

/-- An automaton without guessing, read as an automaton with guessing that never guesses. -/
def RegisterAutomaton.toGuessing (A : RegisterAutomaton M S Q r) : GuessingAutomaton M S Q r where
  init := A.init
  accept := A.accept
  rules := TransitionRule.toGuessing '' A.rules
  rules_finite := A.rules_finite.image _

theorem RegisterAutomaton.step_toGuessing_iff (A : RegisterAutomaton M S Q r)
    {c c' : Config Q Atom r} {p : S × Atom} :
    A.toGuessing.Step c p c' ↔ A.Step c p c' := by
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hsrc, hlab, hdst, y, hguard, hregs⟩
    exact ⟨t, ht, hsrc, hlab, hdst,
      (QFFormula.evalPartial_liftRegs M c.regs y p.2 t.guard).mp hguard, hregs⟩
  · rintro ⟨t, ht, hsrc, hlab, hdst, hguard, hregs⟩
    exact ⟨t.toGuessing, ⟨t, ht, rfl⟩, hsrc, hlab, hdst, p.2,
      (QFFormula.evalPartial_liftRegs M c.regs p.2 p.2 t.guard).mpr hguard, hregs⟩

theorem RegisterAutomaton.run_toGuessing_iff (A : RegisterAutomaton M S Q r)
    {c c' : Config Q Atom r} {w : List (S × Atom)} :
    A.toGuessing.Run c w c' ↔ A.Run c w c' := by
  constructor
  · intro h
    induction h with
    | nil c => exact .nil _
    | cons hs _ ih => exact .cons (A.step_toGuessing_iff.mp hs) ih
  · intro h
    induction h with
    | nil c => exact .nil _
    | cons hs _ ih => exact .cons (A.step_toGuessing_iff.mpr hs) ih

/-- The embedding of automata without guessing preserves the language. -/
theorem RegisterAutomaton.language_toGuessing (A : RegisterAutomaton M S Q r) :
    A.toGuessing.language = A.language := by
  ext w
  rw [GuessingAutomaton.mem_language_iff, RegisterAutomaton.mem_language_iff]
  simp only [run_toGuessing_iff]
  rfl

/-- Every NRA-recognizable language is recognizable with guessing. -/
theorem IsNRARecognizable.toGuessing {L : Language (S × Atom)} (h : IsNRARecognizable M L) :
    IsGuessingNRARecognizable M L := by
  obtain ⟨r, hr, Q, hQ, A, rfl⟩ := h
  exact ⟨r, hr, Q, hQ, A.toGuessing, A.language_toGuessing⟩

/-- Every `1`-NRA-recognizable language is recognizable with guessing and one register. -/
theorem IsOneNRARecognizable.toGuessing {L : Language (S × Atom)}
    (h : IsOneNRARecognizable M L) : IsOneGuessingNRARecognizable M L := by
  obtain ⟨Q, hQ, A, rfl⟩ := h
  exact ⟨Q, hQ, A.toGuessing, A.language_toGuessing⟩

end Embedding

end Cslib.Automata.Register
