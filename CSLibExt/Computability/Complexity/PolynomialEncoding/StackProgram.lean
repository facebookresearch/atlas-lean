/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.TuringMachine.Program
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-!
# Composing verified finite-control bit-stack programs

These combinators separate a finite subprogram's local labels from the labels in the final
machine. A run contract is valid under any consistent assignment of those labels. Sequential
composition adds the two step bounds; iteration adds the bounds for each successful or
failing iteration. The combinators are factored from the monotone 3SAT machine proofs.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackProgram

open Turing MetaMathlibExt.TM2Program

variable {K : Type} [DecidableEq K] {Γ : K → Type}

/-- **Finite TM2 subprogram with typed exits.**
A finite TM2 subprogram with a family of exits indexed by its result type.

Adapted from
`MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.Machine.Code`.

Source: introduced here. -/
structure Code (Γ : K → Type) (α : Type) where
  /-- Local instruction labels. -/
  Lab : Type
  [fin : Fintype Lab]
  /-- The first local instruction. -/
  start : Lab
  /-- Compile a local instruction after giving its local labels and exits host labels. -/
  prog {L : Type} : (Lab → L) → (α → L) → Lab → TM2.Stmt Γ L Bool

attribute [instance] Code.fin

namespace Code

variable {α β : Type}

-- The contents of all stacks, listed top-first.
abbrev Stores (Γ : K → Type) := ∀ k, List (Γ k)

/-- **Bounded subprogram runs under any host embedding.**
A subprogram's verified run bound and postcondition under any embedding into a host.

Adapted from
`MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.Machine.Code.Runs`.

Source: introduced here. -/
def Runs (p : Code Γ α) (B : Nat) (S : Stores Γ) (post : α → Stores Γ → Prop) : Prop :=
  ∀ (L : Type) (prog : L → TM2.Stmt Γ L Bool) (pc : p.Lab → L) (ret : α → L),
    (∀ l, prog (pc l) = p.prog pc ret l) → ∀ v : Bool,
    ∃ a T w, RunLe prog B ⟨some (pc p.start), v, S⟩ ⟨some (ret a), w, T⟩ ∧ post a T

theorem Runs.weaken {p : Code Γ α} {B B' : Nat} {S : Stores Γ} {P Q : α → Stores Γ → Prop}
    (h : p.Runs B S P) (hB : B ≤ B') (hPQ : ∀ a T, P a T → Q a T) :
    p.Runs B' S Q := by
  intro L m pc ret hm v
  obtain ⟨a, T, w, run, hp⟩ := h L m pc ret hm v
  exact ⟨a, T, w, run.mono hB, hPQ _ _ hp⟩

-- A single instruction whose destinations are exits.
def atom (f : {L : Type} → (α → L) → TM2.Stmt Γ L Bool) : Code Γ α where
  Lab := Unit
  start := ()
  prog _ ret _ := f ret

-- Return a fixed result without changing the stacks.
def pure (a : α) : Code Γ α := atom fun ret => .goto fun _ => ret a

theorem pure_run {a : α} (S : Stores Γ) : (pure a).Runs 1 S (fun a' T => a' = a ∧ T = S) := by
  intro L m pc ret hm v
  exact ⟨a, S, v, (Run.single (by rw [hm]; rfl)).le le_rfl, rfl, rfl⟩

-- A finite-control program with an additional failure exit.
abbrev Partial (Γ : K → Type) (α : Type) := Code Γ (Option α)

namespace Partial

/-- **Bounded runs with success and failure exits.**
A successful subprogram returns its value and stacks; a failing subprogram need only
reach its failure exit.

Adapted from
`MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.Machine.Code.Partial.Works`.

Source: introduced here. -/
def Works (p : Partial Γ α) (B : Nat) (S : Stores Γ) (out : Option (α × Stores Γ)) :=
  p.Runs B S fun a T => (a.map (·, T)) = out

theorem Works.mono {p : Partial Γ α} {B C : Nat} {S : Stores Γ} {o}
    (h : Works p B S o) (hle : B ≤ C) : Works p C S o :=
  h.weaken hle (fun _ _ h => h)

-- Return successfully with a fixed result and unchanged stacks.
def pure (a : α) : Partial Γ α := Code.pure (some a)

theorem pure_run (a : α) (S : Stores Γ) : Works (pure a) 1 S (some (a, S)) :=
  (Code.pure_run (a := some a) S).weaken le_rfl (fun _ _ h => by rw [h.1, h.2]; rfl)

-- Take the failure exit.
def fail : Partial Γ α := Code.pure none

theorem fail_run (S : Stores Γ) : Works (fail (α := α)) 1 S none :=
  (Code.pure_run (a := (none : Option α)) S).weaken le_rfl (fun _ _ h => by rw [h.1]; rfl)

/-- **Sequential composition of bounded stack programs.**
Run one subprogram and continue according to its finite set of possible results.

Adapted from
`MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.Machine.Code.Partial.bind`.

Source: introduced here. -/
noncomputable def bind [Fintype α] (p : Partial Γ α) (q : α → Partial Γ β) : Partial Γ β where
  Lab := p.Lab ⊕ Σ a, (q a).Lab
  fin := by
    letI : Fintype p.Lab := p.fin
    letI : Fintype (Σ a : α, (q a).Lab) :=
      @Sigma.instFintype α (fun a => (q a).Lab) (fun a => (q a).fin) inferInstance
    exact inferInstanceAs (Fintype (p.Lab ⊕ (Σ a : α, (q a).Lab)))
  start := .inl p.start
  prog pc ret
    | .inl l => p.prog (fun i => pc (.inl i))
        (fun o => o.elim (ret none) (fun a => pc (.inr ⟨a, (q a).start⟩))) l
    | .inr ⟨a, l⟩ => (q a).prog (fun i => pc (.inr ⟨a, i⟩)) ret l

theorem bind_some [Fintype α] {p : Partial Γ α} {q : α → Partial Γ β}
    {B C : Nat} {S T : Stores Γ} {a : α} {out}
    (h₁ : Works p B S (some (a, T))) (h₂ : Works (q a) C T out) :
    Works (bind p q) (B + C) S out := by
  intro L m pc ret hm v
  obtain ⟨_ | a', T', w, h, he⟩ := h₁ L m (fun i => pc (.inl i))
    (fun o => o.elim (ret none) (fun a => pc (.inr ⟨a, (q a).start⟩))) (fun l => hm (.inl l)) v
  · cases he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  obtain ⟨b, U, w', h', hout⟩ := h₂ L m (fun i => pc (.inr ⟨_, i⟩)) ret
    (fun l => hm (.inr ⟨_, l⟩)) w
  exact ⟨b, U, w', h.trans h', hout⟩

theorem bind_none [Fintype α] {p : Partial Γ α} {q : α → Partial Γ β}
    {B : Nat} {S : Stores Γ} (h₁ : Works p B S none) : Works (bind p q) B S none := by
  intro L m pc ret hm v
  obtain ⟨_ | a', T', w, h, he⟩ := h₁ L m (fun i => pc (.inl i))
    (fun o => o.elim (ret none) (fun a => pc (.inr ⟨a, (q a).start⟩))) (fun l => hm (.inl l)) v
  · exact ⟨none, T', w, h, rfl⟩
  cases he

/-- **Iteration of a bounded stack program.**
Continue on `true`, quit normally on `false`, and propagate failure.

Adapted from
`MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat.Machine.Code.Partial.iterate`.

Source: introduced here. -/
def iterate (p : Partial Γ Bool) : Partial Γ Unit where
  Lab := p.Lab
  start := p.start
  prog pc ret := p.prog pc fun
    | none => ret none
    | some true => pc p.start
    | some false => ret (some ())

theorem repeat_more {p : Partial Γ Bool} {B C : Nat} {S T : Stores Γ} {out}
    (h₁ : Works p B S (some (true, T))) (h₂ : Works (iterate p) C T out) :
    Works (iterate p) (B + C) S out := by
  intro L m pc ret hm v
  let go : Option Bool → L
    | none => ret none
    | some true => pc p.start
    | some false => ret (some ())
  obtain ⟨_ | a, U, w, h, he⟩ := h₁ L m pc go hm v
  · cases he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  obtain ⟨b, T, w', h', ht⟩ := h₂ L m pc ret hm w
  exact ⟨b, T, w', h.trans h', ht⟩

theorem repeat_stop {p : Partial Γ Bool} {B : Nat} {S T : Stores Γ}
    (h₁ : Works p B S (some (false, T))) : Works (iterate p) B S (some ((), T)) := by
  intro L m pc ret hm v
  let go : Option Bool → L
    | none => ret none
    | some true => pc p.start
    | some false => ret (some ())
  obtain ⟨_ | a, U, w, h, he⟩ := h₁ L m pc go hm v
  · cases he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  exact ⟨some (), _, w, h, rfl⟩

theorem repeat_fail {p : Partial Γ Bool} {B : Nat} {S : Stores Γ}
    (h₁ : Works p B S none) : Works (iterate p) B S none := by
  intro L m pc ret hm v
  let go : Option Bool → L
    | none => ret none
    | some true => pc p.start
    | some false => ret (some ())
  obtain ⟨_ | a, U, w, h, he⟩ := h₁ L m pc go hm v
  · exact ⟨none, _, w, h, rfl⟩
  cases he

/-- **Bounded traces of stack program iterations.**
A finite trace of loop iterations, with a uniform bound on the cost of a single iteration.
The counter includes the final iteration, even when it takes the failure exit.

Source: introduced here. -/
inductive LoopTrace (p : Partial Γ Bool) (stepBound : Nat) :
    Nat → Stores Γ → Option (Unit × Stores Γ) → Prop
  | stop {S T} (h : Works p stepBound S (some (false, T))) :
      LoopTrace p stepBound 1 S (some ((), T))
  | fail {S} (h : Works p stepBound S none) : LoopTrace p stepBound 1 S none
  | more {n S T o} (h : Works p stepBound S (some (true, T)))
      (rest : LoopTrace p stepBound n T o) : LoopTrace p stepBound (1 + n) S o

/-- **Bounded traces yield actual TM2 runs.**
A bounded loop trace yields an actual machine run with the product step bound.

Source: derived here. -/
theorem LoopTrace.run {p : Partial Γ Bool} {stepBound n : Nat} {S : Stores Γ} {out}
    (h : LoopTrace p stepBound n S out) : Works (iterate p) (n * stepBound) S out := by
  induction h with
  | stop h => simpa only [one_mul] using repeat_stop h
  | fail h => simpa only [one_mul] using repeat_fail h
  | more h _ ih => simpa only [Nat.add_mul, one_mul] using repeat_more h ih

end Partial

end Code

end Cslib.Complexity.PolynomialEncoding.StackProgram
