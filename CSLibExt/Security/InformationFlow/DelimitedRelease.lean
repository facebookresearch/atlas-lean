/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.BigStep
public import CSLibExt.Security.InformationFlow.LowEquivalence

/-!
# Delimited release

`DelimitedRelease` bounds what the final state of an IMP command can reveal to an observer.
The escape-hatch list is supplied separately from the command: it represents the expressions
marked for declassification in the source program, while `BigStep` runs the command with those
annotations erased. The condition neither checks where information is released nor requires
that a declassification site be reached. For example, an assignment of `h * h` to a public
variable can satisfy the condition even if the only annotation for `h * h` is in a dead branch.
The public/secret case of the reference uses `Bool` levels and observer `false`; the definition
allows any relation on security levels.

With no escape hatches, `delimitedRelease_nil_iff` gives termination-insensitive noninterference
for final states. Neither condition compares termination behavior or intermediate observations.

## References

* Andrei Sabelfeld and David Sands, “Declassification: Dimensions and Principles”,
  *Journal of Computer Security* 17(5):517–548, 2009, §2.1 (“What”), paragraph
  “Delimited release” (definition and dead-branch example).
  <https://www.cse.chalmers.se/~andrei/sabelfeld-sands-jcs07.pdf>
-/

public section

namespace Cslib.Security.InformationFlow

open Cslib.IMP

variable {L : Type*} [LE L]

/-- **Delimited release.** For an IMP command `c`, a policy `Γ` assigning levels to its
variables, an observer level `ℓ`, and a list of escape-hatch arithmetic expressions, any two
initial states that are low equivalent at `ℓ` and agree on the value of every hatch in their
initial states have low-equivalent final states whenever `c` terminates from both. Only the
relation `≤` on levels is needed. The hatch agreement premise is vacuous for the empty list;
no final-state comparison is required when either execution does not terminate. The hatches
are supplied as policy data, with no requirement that `c` execute any particular annotation.

Source: Andrei Sabelfeld and David Sands, “Declassification: Dimensions and Principles”,
§2.1 (“What”), paragraph “Delimited release”. -/
def DelimitedRelease (Γ : Nat → L) (ℓ : L) (hatches : List AExp) (c : Cmd) : Prop :=
  ∀ ⦃s t s' t'⦄, LowEquiv Γ ℓ s t →
    (∀ e ∈ hatches, e.eval s = e.eval t) → BigStep c s s' → BigStep c t t' → LowEquiv Γ ℓ s' t'

variable {Γ : Nat → L} {ℓ : L} {hatches : List AExp} {c : Cmd}

/-- **Observable outputs under delimited release.** For an IMP command and levels carrying a
relation `≤`, delimited release at `ℓ` for policy `Γ` and list `hatches` is equivalent to
pointwise equality of the final values at each `x` with `Γ x ≤ ℓ`, for all pairs of terminating
executions from low-equivalent initial states that agree on the initial value of each hatch. -/
theorem delimitedRelease_iff : DelimitedRelease Γ ℓ hatches c ↔
    ∀ ⦃s t s' t'⦄, LowEquiv Γ ℓ s t → (∀ e ∈ hatches, e.eval s = e.eval t) →
      BigStep c s s' → BigStep c t t' → ∀ x, Γ x ≤ ℓ → s' x = t' x := by
  constructor
  · intro h _ _ _ _ hst he hs ht
    exact lowEquiv_iff.mp (h hst he hs ht)
  · intro h _ _ _ _ hst he hs ht
    exact lowEquiv_iff.mpr (h hst he hs ht)

/-- **Delimited release without escape hatches.** For an IMP command, a policy into levels
with a relation `≤`, and an observer level, delimited release with an empty hatch list holds
exactly when every pair of terminating executions from low-equivalent states ends in
low-equivalent states at that level. -/
theorem delimitedRelease_nil_iff : DelimitedRelease Γ ℓ [] c ↔
    ∀ ⦃s t s' t'⦄, LowEquiv Γ ℓ s t → BigStep c s s' → BigStep c t t' → LowEquiv Γ ℓ s' t' := by
  constructor
  · intro h _ _ _ _ hst hs ht
    exact h hst (by simp) hs ht
  · intro h _ _ _ _ hst _ hs ht
    exact h hst hs ht

end Cslib.Security.InformationFlow
