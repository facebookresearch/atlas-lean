/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.ClauseMarginalDerandomization

/-!
# A tight marginal loss and an actual winning seed

The generator table is $00,00,01,10$. The positive clause loses exactly $1/4$ from its uniform
satisfaction probability. A second signed clause distinguishes the top-weight seed from the
other seed satisfying that positive clause.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace ClauseMarginalDerandomizationTest

open MathlibExt.Combinatorics.Coding.ClauseMarginalDerandomization

private def G (z : Fin 4) (i : Bool) : Bool := if i then decide (z = 2) else decide (z = 3)
private def C (j : Bool) : List (Bool × Bool) := [(false,true),(true,!j)]
private def w (j : Bool) : ℚ := if j then 1 else 3

/-- **Sharp single-event loss.** On two variables, take the four-seed table $00,00,01,10$.
All projected events on the two variables have error at most $1/4$, and the disjunction of
both positive literals has satisfaction probability $1/2$ rather than $3/4$. Enumeration
with a second clause (first variable positive, second negative), of weights three and one
respectively, returns seed three with score four in four score evaluations.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
August 26, 2025, §24.2, Lemma 24.2.18, p. 466; the book states loss $2\delta$; this finite
example attains the sharper $\delta$ bound proved in the companion module. -/
theorem tight : ∃ (g : Fin 4 → Bool → Bool) (cl : Bool → List (Bool × Bool)) (weights : Bool → ℚ),
    Marginals g 2 (1/4) ∧ prob (sat (cl false) ∘ g) = 1/2 ∧ prob (sat (cl false)) = 3/4 ∧
      search 3 (score cl weights ∘ g) = (3,4,4) := by
  refine ⟨G,C,w,?_,?_,?_,?_⟩
  · let word (a b i : Bool) := if i then b else a
    let lookup (a b c d : Bool) (x : Bool → Bool) :=
      if x false then (if x true then d else c) else (if x true then b else a)
    have H : ∀ a b c d, |prob (lookup a b c d ∘ G) - prob (lookup a b c d)| ≤ 1/4 := by
      dsimp [lookup]; decide +kernel
    intro S _ E; let e := fun x : Bool → Bool ↦ E (fun i : S ↦ x i)
    have hw x : word (x false) (x true) = x := by ext i; cases i <;> rfl
    have eq : lookup (e (word false false)) (e (word false true))
        (e (word true false)) (e (word true true)) = e := by
      funext x; rw [← hw x]; cases x false <;> cases x true <;> rfl
    change |prob (e ∘ G) - prob e| ≤ _; rw [← eq]; exact H ..
  all_goals decide +kernel

-- Repeating a literal does not turn one fair variable into two independent ones.
example : prob (sat ([(false,true),(false,true)] : List (Bool × Bool))) = 1/2 := by decide +kernel

-- The complementary literal changes this to a tautology, on every seed of the same table.
example : prob (sat ([(false,true),(false,false)] : List (Bool × Bool)) ∘ G) = 1 := by
  decide +kernel

end ClauseMarginalDerandomizationTest
