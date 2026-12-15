/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.Coincidence
public import CSLibExt.Security.InformationFlow.LowEquivalence
public import Mathlib.Data.List.Forall2

/-!
# Robust declassification

We use IMP's natural-number variable identifiers, values and expression evaluation. Commands
extend that syntax with level-labelled declassification assignments. Finite terminating traces
retain their initial memory and the memory after every visible assignment, including assignments
that leave the value unchanged. Context indices count syntactic holes in left-to-right order.

`robustDeclassification` gives the robustness predicate of Myers, Sabelfeld and Zdancewic on
high-integrity contexts. It is defined by the formula of its statement, so its law holds by
`Iff.rfl`.

## References

* [A. C. Myers, A. Sabelfeld and S. Zdancewic, *Enforcing robust declassification and qualified
  robustness* (§3 and §4, Definitions 2–5 and 7–9)][myers2006robust].
-/

@[expose] public section

namespace Cslib.Security.InformationFlow.RobustDeclassification

open Cslib.IMP

/-- While commands with assignments `x := declassify(e, ℓ)`. -/
inductive Command (L : Type*) where
  | skip
  | assign (x : Nat) (e : AExp)
  | declassify (x : Nat) (e : AExp) (level : L)
  | seq (first second : Command L)
  | ite (guard : BExp) (thenBranch elseBranch : Command L)
  | while (guard : BExp) (body : Command L)

/-- Embed a declassification-free IMP command. -/
def ofAttack {L : Type*} : Cmd → Command L
  | .skip => .skip
  | .assign x e => .assign x e
  | .seq c d => .seq (ofAttack c) (ofAttack d)
  | .ite b c d => .ite b (ofAttack c) (ofAttack d)
  | .while b c => .while b (ofAttack c)

/-- All syntactically occurring variables, including targets, expressions and guards, have `ℓ`. -/
def AttackAtLevel {L : Type*} (Γ : Nat → L) (ℓ : L) : Cmd → Prop
  | .skip => True
  | .assign x e => Γ x = ℓ ∧ ∀ y, AExp.Occurs y e → Γ y = ℓ
  | .seq c d => AttackAtLevel Γ ℓ c ∧ AttackAtLevel Γ ℓ d
  | .ite b c d => (∀ y, BExp.Occurs y b → Γ y = ℓ) ∧
      AttackAtLevel Γ ℓ c ∧ AttackAtLevel Γ ℓ d
  | .while b c => (∀ y, BExp.Occurs y b → Γ y = ℓ) ∧ AttackAtLevel Γ ℓ c

/-- The attacker observes variables at or below `(C(A), ⊤)`. -/
def readLevel {C I : Type*} [LE I] [OrderTop I] (A : C × I) : C × I := (A.1, ⊤)

/-- The attacker may modify variables at or above `(⊥, I(A))`. -/
def writeLevel {C I : Type*} [LE C] [OrderBot C] (A : C × I) : C × I := (⊥, A.2)

/-- A fair attack has no declassification and one common variable level within the attacker's
read and write capabilities: `C(ℓ) ≤ C(A)` and `I(A) ≤ I(ℓ)`. -/
def FairAttack {C I : Type*} [Lattice C] [OrderBot C] [Lattice I] [OrderTop I]
    (Γ : Nat → C × I) (A : C × I) (a : Cmd) : Prop :=
  ∃ ℓ : C × I, ℓ.1 ≤ A.1 ∧ A.2 ≤ ℓ.2 ∧ AttackAtLevel Γ ℓ a

/-- A high-integrity context with exactly `n` holes. Closed blocks may contain declassification. -/
inductive Context (L : Type*) : Nat → Type _ where
  | closed (c : Command L) : Context L 0
  | hole : Context L 1
  | seq {m n : Nat} (first : Context L m) (second : Context L n) : Context L (m + n)
  | ite {m n : Nat} (guard : BExp) (thenBranch : Context L m) (elseBranch : Context L n) :
      Context L (m + n)
  | while {n : Nat} (guard : BExp) (body : Context L n) : Context L n

/-- Fill each syntactic hole with its corresponding attack; the vector length is fixed by `c`. -/
def fill {L : Type*} {n : Nat} (c : Context L n) (a : Fin n → Cmd) : Command L :=
  match c with
  | .closed d => d
  | .hole => ofAttack (a 0)
  | .seq c d => .seq (fill c (fun i => a (Fin.castAdd _ i)))
      (fill d (fun i => a (Fin.natAdd _ i)))
  | .ite b c d => .ite b (fill c (fun i => a (Fin.castAdd _ i)))
      (fill d (fun i => a (Fin.natAdd _ i)))
  | .while b c => .while b (fill c a)

/-- A configuration consists of the residual command and its memory. -/
abbrev Configuration (L : Type*) := Command L × State

/-- Transition labels distinguish internal steps, assignments and level-labelled releases. -/
inductive Label (L : Type*) where
  | internal
  | assign (x : Nat)
  | declassify (x : Nat) (level : L)

/-- Labelled small-step semantics. Declassification evaluates its expression and writes its
value; control steps preserve memory, and sequencing propagates the executed step's label. -/
inductive Step {L : Type*} : Configuration L → Label L → Configuration L → Prop where
  | assign (M : State) (x : Nat) (e : AExp) :
      Step (.assign x e, M) (.assign x) (.skip, Function.update M x (e.eval M))
  | declassify (M : State) (x : Nat) (e : AExp) (ℓ : L) :
      Step (.declassify x e ℓ, M) (.declassify x ℓ)
        (.skip, Function.update M x (e.eval M))
  | seqSkip (d : Command L) (M : State) : Step (.seq .skip d, M) .internal (d, M)
  | seqStep {c c' d : Command L} {M M' : State} {label : Label L}
      (h : Step (c, M) label (c', M')) :
      Step (.seq c d, M) label (.seq c' d, M')
  | iteTrue {b : BExp} {c d : Command L} {M : State} (h : b.eval M = true) :
      Step (.ite b c d, M) .internal (c, M)
  | iteFalse {b : BExp} {c d : Command L} {M : State} (h : b.eval M = false) :
      Step (.ite b c d, M) .internal (d, M)
  | whileStep (b : BExp) (c : Command L) (M : State) :
      Step (.while b c, M) .internal (.ite b (.seq c (.while b c)) .skip, M)

/-- A finite execution records every transition label and its destination configuration. -/
inductive Execution {L : Type*} :
    Configuration L → List (Label L × Configuration L) → Configuration L → Prop where
  | nil (q : Configuration L) : Execution q [] q
  | cons {q q' q'' : Configuration L} {label : Label L}
      {t : List (Label L × Configuration L)} (h : Step q label q') (ht : Execution q' t q'') :
      Execution q ((label, q') :: t) q''

/-- A terminating trace reaches `skip` after all its recorded steps. -/
def TerminatingTrace {L : Type*} (q : Configuration L)
    (t : List (Label L × Configuration L)) : Prop :=
  ∃ M : State, Execution q t (.skip, M)

/-- Termination means that a finite terminating trace exists. -/
def Terminates {L : Type*} (q : Configuration L) : Prop :=
  ∃ t, TerminatingTrace q t

/-- A transition label is visible at level `ℓ` under policy `Γ` when it assigns, plainly or by
declassification, a variable `x` with `Γ x ≤ ℓ`, whatever value it writes; internal steps are
not visible. -/
def Visible {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L) : Label L → Prop
  | .internal => False
  | .assign x => Γ x ≤ ℓ
  | .declassify x _ => Γ x ≤ ℓ

/-- Keep the destination memory of every visible assignment, without removing duplicates. -/
noncomputable def observations {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (t : List (Label L × Configuration L)) : List State := by
  classical
  exact t.filterMap fun event => if Visible Γ ℓ event.1 then some event.2.2 else none

/-- High-stutter equivalence compares the initial memories and the memories after visible
assignments pointwise by the shared `LowEquiv` relation. -/
def HighStutterEquiv {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (q₁ q₂ : Configuration L) (t₁ t₂ : List (Label L × Configuration L)) : Prop :=
  List.Forall₂ (LowEquiv Γ ℓ) (q₁.2 :: observations Γ ℓ t₁) (q₂.2 :: observations Γ ℓ t₂)

/-- Two configurations are weakly indistinguishable at level `ℓ` under policy `Γ` when, whenever
both terminate, their traces are high-stutter equivalent up to `ℓ`: every terminating trace of
the first and every terminating trace of the second are high-stutter equivalent at `ℓ`. -/
def WeakIndistinguishable {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (q₁ q₂ : Configuration L) : Prop :=
  ∀ t₁ t₂, TerminatingTrace q₁ t₁ → TerminatingTrace q₂ t₂ →
    HighStutterEquiv Γ ℓ q₁ q₂ t₁ t₂

/-- Two configurations are strongly indistinguishable at level `ℓ` under policy `Γ` when both
terminate and they are weakly indistinguishable at `ℓ`. -/
def StrongIndistinguishable {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (q₁ q₂ : Configuration L) : Prop :=
  Terminates q₁ ∧ Terminates q₂ ∧ WeakIndistinguishable Γ ℓ q₁ q₂

/-- **Robust declassification.** For confidentiality and integrity lattices, policy `Γ` and
attacker `A`, define the predicate on high-integrity contexts by the following equivalence.
For all memories and two vectors of fair attacks, strong indistinguishability at `(C(A), ⊤)`
after filling with the first vector implies weak indistinguishability at that same observer
level after filling with the second vector. Each comparison uses the same vector in both
memories. Fairness requires one common level for every variable of an individual attack,
including its expressions and guards, with `C(ℓ) ≤ C(A)` and `I(A) ≤ I(ℓ)`.

This is the definition for the existing natural-number IMP expressions, extended by labelled
declassification assignments. It does not assert that every context is robust. The subtype
specifies the missing predicate exactly, rather than postulating robustness as a theorem.

Source: A. C. Myers, A. Sabelfeld and S. Zdancewic, "Enforcing robust declassification and
qualified robustness", Journal of Computer Security 14(2), 2006, §3 and §4, Definitions 2–5
and 7–9; <https://www.cse.chalmers.se/~andrei/msz-jcs.pdf>. -/
def robustDeclassification {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] (Γ : Nat → C × I) (A : C × I) :
    { robust : (n : Nat) → Context (C × I) n → Prop //
      ∀ (n : Nat) (c : Context (C × I) n), robust n c ↔
        ∀ (M₁ M₂ : State) (a a' : Fin n → Cmd),
          (∀ i, FairAttack Γ A (a i)) → (∀ i, FairAttack Γ A (a' i)) →
            StrongIndistinguishable Γ (readLevel A) (fill c a, M₁) (fill c a, M₂) →
              WeakIndistinguishable Γ (readLevel A) (fill c a', M₁) (fill c a', M₂) } :=
  ⟨fun n c => ∀ (M₁ M₂ : State) (a a' : Fin n → Cmd),
      (∀ i, FairAttack Γ A (a i)) → (∀ i, FairAttack Γ A (a' i)) →
        StrongIndistinguishable Γ (readLevel A) (fill c a, M₁) (fill c a, M₂) →
          WeakIndistinguishable Γ (readLevel A) (fill c a', M₁) (fill c a', M₂),
    fun _ _ => Iff.rfl⟩

-- `FairAttack` keeps the order instances of the levels it ranges over; its formula needs none.
attribute [nolint unusedArguments] FairAttack

end Cslib.Security.InformationFlow.RobustDeclassification
