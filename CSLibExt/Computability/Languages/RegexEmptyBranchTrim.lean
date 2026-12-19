/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RegularExpressions
import Mathlib.Tactic

/-! # Regular expressions without the empty-language atom -/

@[expose] public section
namespace RegexTrim
open scoped Computability

/-- **Expressions made only from nonempty base languages.**
The constants are a single letter and the empty word, not the empty language. The three
operations preserve nonemptiness, so a successful trim cannot accidentally denote nothing.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
§2.7, Lemma 2.5, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This grammar
enforces the symbol restriction in the lemma by its type. -/
inductive Live (A : Type*) where
  | eps | lit (a : A) | alt (r s : Live A) | cat (r s : Live A) | many (r : Live A)
  deriving Repr, DecidableEq

/-- **Interpret a live expression in the ordinary regular-expression syntax.**
No elimination or simplification occurs during this embedding; every constructor except
the missing empty-language atom has a direct counterpart.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
§2.7, Lemma 2.5, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This gives the
ordinary language meaning to the restricted output syntax. -/
def embed {A : Type*} : Live A → RegularExpression A
  | .eps => .epsilon | .lit a => .char a | .alt r s => .plus (embed r) (embed s)
  | .cat r s => .comp (embed r) (embed s) | .many r => .star (embed r)

/-- **Exhibit one word matched by the live syntax.**
Select the left alternative, join witnesses at concatenation, and take zero repetitions
at a star. This direct traversal needs neither equality on letters nor enumeration of the alphabet.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
§2.7, Lemma 2.5, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The witness records
the nonemptiness invariant of the construction. -/
def witness {A : Type*} : Live A → List A
  | .eps | .many _ => [] | .lit a => [a] | .alt r _ => witness r
  | .cat r s => witness r ++ witness s

/-- **Return no expression for an empty language, otherwise remove all empty atoms.**
Union retains each live branch; concatenation needs both. The star of a discarded branch
becomes the empty-word expression rather than a discarded expression.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
§2.7, Lemma 2.5, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This implements the
structural cases of the lemma using an optional result. -/
def trim {A : Type*} : RegularExpression A → Option (Live A)
  | .zero => none | .epsilon => some .eps | .char a => some (.lit a)
  | .plus r s => match trim r,trim s with
    | some x,some y => some (.alt x y) | x,none => x | none,y => y
  | .comp r s => do return .cat (←trim r) (←trim s)
  | .star r => some ((trim r).elim Live.eps Live.many)

/-- **The algorithm detects emptiness exactly and otherwise preserves every match.**
For every input syntax tree over an arbitrary alphabet, failure is equivalent to the empty
language. For every successful result its entire language agrees with the input's and the
returned syntax supplies a concrete word in that language.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
§2.7, Lemma 2.5, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source proves
existence of an equivalent expression. The typed output and explicit nonemptiness witness are
supplied here. -/
theorem correct {A : Type*} (r : RegularExpression A) :
    (trim r=none ↔ r.matches'=0) ∧ ∀ t, trim r=some t →
      (embed t).matches'=r.matches' ∧ witness t ∈ r.matches' := by
  have good (t : Live A) : witness t ∈ (embed t).matches' := by
    induction t with
    | eps => exact Language.nil_mem_one
    | lit => rfl
    | alt r s ih _ => exact Or.inl ih
    | cat r s ih jh => exact Language.append_mem_mul ih jh
    | many => exact Language.nil_mem_kstar _
  let sem := fun (o : Option (Live A)) => o.elim 0 (fun t => (embed t).matches')
  have meaning (e : RegularExpression A) : sem (trim e)=e.matches' := by
    induction e with
    | zero | epsilon | char => rfl
    | plus r s ih jh | comp r s ih jh =>
      cases h : trim r <;> cases g : trim s <;>
        simp [sem,trim,embed,h,g,←ih,←jh]
    | star r ih => cases h : trim r <;> simp [sem,trim,embed,h,←ih]
  have m := meaning r
  cases h : trim r with
  | none => simp [h,sem] at m; simp [m]
  | some t =>
    have eq : (embed t).matches'=r.matches' := by simpa [sem,h] using m
    have mem : witness t ∈ r.matches' := eq ▸ good t
    have ne : r.matches' ≠ 0 := by intro z; rw [z] at mem; exact mem
    simp [ne,eq,mem]

end RegexTrim
