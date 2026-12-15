/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackProgram

/-!
# Repeat a stack-program step until it returns a value

A step either fails, continues with its new stacks, or returns its finite
result to the host. The verified runtime sums actual TM2 step bounds.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K α : Type} [DecidableEq K] {Γ : K → Type}

/-- **Run a loop with a result.** An inner `none` continues the loop; outer `none` fails.

Source: derived here. -/
def untilResult (p : Partial Γ (Option α)) : Partial Γ α where
  Lab := p.Lab
  fin := p.fin
  start := p.start
  prog pc ret := p.prog pc fun
    | none => ret none
    | some none => pc p.start
    | some (some a) => ret (some a)

/-- **A loop continues from a successful step with no result.**

Source: derived here. -/
theorem untilResult_more {p : Partial Γ (Option α)} {B C : ℕ} {S T : Stores Γ} {out}
    (h₁ : Works p B S (some (none, T))) (h₂ : Works (untilResult p) C T out) :
    Works (untilResult p) (B + C) S out := by
  intro L m pc ret hm v
  let go : Option (Option α) → L
    | none => ret none
    | some none => pc p.start
    | some (some a) => ret (some a)
  obtain ⟨a, U, w, h, ho⟩ := h₁ L m pc go hm v
  cases a with
  | none => cases ho
  | some a =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
    obtain ⟨b, V, w', h', hout⟩ := h₂ L m pc ret hm w
    exact ⟨b, V, w', h.trans h', hout⟩

/-- **A loop stops when its step returns a result.**

Source: derived here. -/
theorem untilResult_done {p : Partial Γ (Option α)} {B : ℕ} {S T : Stores Γ} {a : α}
    (h : Works p B S (some (some a, T))) : Works (untilResult p) B S (some (a, T)) := by
  intro L m pc ret hm v
  let go : Option (Option α) → L
    | none => ret none
    | some none => pc p.start
    | some (some a) => ret (some a)
  obtain ⟨b, U, w, hr, ho⟩ := h L m pc go hm v
  cases b with
  | none => cases ho
  | some b =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
    exact ⟨some a, _, w, hr, rfl⟩

/-- **A failing step exits the loop at its failure continuation.**

Source: derived here. -/
theorem untilResult_fail {p : Partial Γ (Option α)} {B : ℕ} {S : Stores Γ}
    (h : Works p B S none) : Works (untilResult p) B S none := by
  intro L m pc ret hm v
  let go : Option (Option α) → L
    | none => ret none
    | some none => pc p.start
    | some (some a) => ret (some a)
  obtain ⟨b, U, w, hr, ho⟩ := h L m pc go hm v
  cases b with
  | none => exact ⟨none, U, w, hr, rfl⟩
  | some b => cases ho

end Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial
