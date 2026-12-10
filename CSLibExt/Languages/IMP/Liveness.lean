/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.IMP.Coincidence
public import Mathlib.Data.Set.Basic

/-!
# Live variables of an IMP command

This backward analysis uses syntactic occurrences in expressions and accepts any set of
natural-number variable identifiers as the live-out set. It does not evaluate guards.

## References

* Tobias Nipkow and Gerwin Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014;
  [revised January 21, 2026](https://concrete-semantics.org/concrete-semantics.pdf),
  §10.3, p. 165: the five recursive equations for `L` and Example 10.14.
-/

@[expose] public section

namespace Cslib.IMP

/-- **Live variables of an IMP command.** For a command `c` and any set `X` of natural-number
variable identifiers regarded as read after `c`, `c.liveBefore X` is defined by recursion on `c`:

* Skip leaves `X` unchanged.
* Assignment `x := a` includes the variables syntactically occurring in `a`, whether or not `x`
  belongs to `X`, and retains every element of `X` except `x`.
* A sequence `c₁; c₂` analyzes `c₂` relative to `X`, then `c₁` relative to the resulting set.
* A conditional takes the union of the variables occurring in its guard and the live-before sets
  of both branches relative to `X`, without evaluating the guard.
* A while loop takes the union of the variables occurring in its guard, `X` itself, and the
  live-before set of its body relative to `X`, without evaluating the guard.

A variable is dead before `c` relative to `X` if it is not a member of `c.liveBefore X`. This is the
recursive `L` in Tobias Nipkow and Gerwin Klein, *Concrete Semantics with Isabelle/HOL*,
§10.3, p. 165 (January 21, 2026 revision), for the existing `Cslib.IMP` syntax. -/
def Cmd.liveBefore : Cmd → Set Nat → Set Nat
  | .skip, X => X
  | .assign x a, X => {v | AExp.Occurs v a} ∪ (X \ {x})
  | .seq c₁ c₂, X => c₁.liveBefore (c₂.liveBefore X)
  | .ite b c₁ c₂, X => {v | BExp.Occurs v b} ∪ c₁.liveBefore X ∪ c₂.liveBefore X
  | .while b c, X => {v | BExp.Occurs v b} ∪ X ∪ c.liveBefore X

namespace Cmd

/-- **Liveness before skip.** An identifier is live before skip exactly when it is live out. -/
@[simp] theorem mem_liveBefore_skip {v : Nat} {X : Set Nat} :
    v ∈ Cmd.skip.liveBefore X ↔ v ∈ X := Iff.rfl

/-- **Liveness before assignment.** An identifier is live before `x := a` exactly when it occurs in
`a` or is live out and differs from `x`. -/
@[simp] theorem mem_liveBefore_assign {v x : Nat} {a : AExp} {X : Set Nat} :
    v ∈ (Cmd.assign x a).liveBefore X ↔ AExp.Occurs v a ∨ (v ∈ X ∧ v ≠ x) := Iff.rfl

/-- **Liveness before a sequence.** An identifier is live before `c₁; c₂` relative to `X` exactly
when it is live before `c₁` with the live-before set of `c₂` relative to `X` as its live-out set. -/
@[simp] theorem mem_liveBefore_seq {v : Nat} {c₁ c₂ : Cmd} {X : Set Nat} :
    v ∈ (Cmd.seq c₁ c₂).liveBefore X ↔ v ∈ c₁.liveBefore (c₂.liveBefore X) := Iff.rfl

/-- **Liveness before a conditional.** An identifier is live before a conditional exactly when it
occurs in the guard or is live before at least one branch with the same live-out set. -/
@[simp] theorem mem_liveBefore_ite {v : Nat} {b : BExp} {c₁ c₂ : Cmd} {X : Set Nat} :
    v ∈ (Cmd.ite b c₁ c₂).liveBefore X ↔
      BExp.Occurs v b ∨ v ∈ c₁.liveBefore X ∨ v ∈ c₂.liveBefore X := by
  simp [liveBefore, or_assoc]

/-- **Liveness before a loop.** An identifier is live before a loop exactly when it occurs in the
guard, is live out, or is live before the body with the same live-out set. -/
@[simp] theorem mem_liveBefore_while {v : Nat} {b : BExp} {c : Cmd} {X : Set Nat} :
    v ∈ (Cmd.while b c).liveBefore X ↔ BExp.Occurs v b ∨ v ∈ X ∨ v ∈ c.liveBefore X := by
  simp [liveBefore, or_assoc]

end Cmd
end Cslib.IMP
