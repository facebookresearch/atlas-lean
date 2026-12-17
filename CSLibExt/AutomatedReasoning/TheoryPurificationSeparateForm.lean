/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.TheoryPurification

/-!
# Purification into separate form

`purify_separate_form` states the separation guarantee of `purify` from
`CSLibExt.AutomatedReasoning.TheoryPurification` as one theorem: every block is pure, the input
conjunction is equivalent to the conjunction of the blocks with the fresh variables existentially
quantified, and so a conjunction of literals is satisfiable in a structure exactly when its
separate form is.

The implementation conventions are not part of that statement. A literal with no nonlogical
symbol, such as an equation between two variables, goes to the `fallback` block, so that block can
be nonempty even when no symbol of its component occurs. Every equation or disequation whose two
sides are nonvariable terms is split, whether or not their top symbols have the same owner: a
positive equation through one fresh variable equated with both sides, as in the source, and a
disequation by naming both sides and keeping the disequation between the names. The source splits
only positive equations this way, and its 1998 journal version replaces one side only.

## References

* [C. Tinelli and M. Harandi, *A new correctness proof of the Nelson–Oppen combination
  procedure* (§2, pp. 3–5)][tinelli1996nelsonoppen].
-/

public section

namespace Cslib.AutomatedReasoning.TheoryPurification

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Cslib.Logic.FOL (formulaSymbols)

variable {L : Language} {α ι M : Type*}

/-- **Purification into separate form.** Let `owner` split the nonlogical symbols of `L` into
pairwise disjoint signatures indexed by `ι`; equality is a logical symbol and has no owner. For a
conjunction `φ` of literals, the blocks `purify owner fallback φ i` form its separate form, and:

* every literal of block `i` uses only symbols owned by `i`;
* in every nonempty `L`-structure `M`, `φ` holds at an assignment `ρ` of its variables exactly
  when some assignment `w` of the fresh variables makes every block hold at `Sum.elim ρ w`, so `φ`
  is equivalent to its separate form with the fresh variables existentially quantified;
* consequently `φ` is satisfiable in `M` if and only if its separate form is.

Source: [C. Tinelli and M. Harandi, *A new correctness proof of the Nelson–Oppen combination
procedure* (§2, separation procedure p. 4, Proposition 2.1 p. 5)][tinelli1996nelsonoppen]. -/
theorem purify_separate_form [DecidableEq ι] [L.Structure M] [Nonempty M]
    (owner : L.Symbols → ι) (fallback : ι) (φ : List (Literal L α)) :
    (∀ i, ∀ l ∈ purify owner fallback φ i, ∀ s ∈ formulaSymbols l.toFormula, owner s = i) ∧
    (∀ ρ : α → M, (∀ l ∈ φ, l.toFormula.Realize ρ) ↔ ∃ w : List ℕ → M,
      ∀ i, ∀ l ∈ purify owner fallback φ i, l.toFormula.Realize (Sum.elim ρ w)) ∧
    ((∃ ρ : α → M, ∀ l ∈ φ, l.toFormula.Realize ρ) ↔ ∃ ρ' : α ⊕ List ℕ → M,
      ∀ i, ∀ l ∈ purify owner fallback φ i, l.toFormula.Realize ρ') := by
  refine ⟨fun i _ hl _ hs ↦ purify_pure owner fallback i φ hl hs,
    realize_purify_iff owner fallback φ, ⟨?_, ?_⟩⟩
  · rintro ⟨ρ, h⟩
    obtain ⟨w, hw⟩ := (realize_purify_iff owner fallback φ ρ).mp h
    exact ⟨Sum.elim ρ w, hw⟩
  · rintro ⟨ρ', h⟩
    refine ⟨ρ' ∘ Sum.inl, (realize_purify_iff owner fallback φ _).mpr ⟨ρ' ∘ Sum.inr, ?_⟩⟩
    simpa only [Sum.elim_comp_inl_inr] using h

end Cslib.AutomatedReasoning.TheoryPurification
