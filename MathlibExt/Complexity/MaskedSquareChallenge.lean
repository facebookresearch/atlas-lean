/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Square masking in a two-message challenge -/

@[expose] public section
namespace SquareChallenge

/-- **Hide a challenge bit by multiplying by a fresh random square.**
The false challenge sends the mask squared, the true challenge its product with the instance.
Both the instance and the mask are group elements, so this models units rather than arbitrary
residues when the group is the unit group modulo a composite.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 8 exercises, Exercise 2, p. 166,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the verifier message in the
unit-group protocol supplied here. -/
def message {G : Type*} [CommGroup G] (y r : G) (b : Bool) : G :=
  if b then y*r^2 else r^2

/-- **Count all correctly answered challenges for a fixed response function.**
Both bit choices and every mask are included with equal multiplicity. A pair of masks giving
the same message still contributes once per seed. The denominator is twice the group order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 8 exercises, Exercise 2, p. 166,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the finite counting model for
the two-message exercise. -/
def hits {G : Type*} [CommGroup G] [Fintype G] (y : G) (reply : G → Bool) : Nat :=
  ∑ r, ((!(reply (message y r false))).toNat + (reply (message y r true)).toNat)

/-- **Nonsquares admit perfect answers, whereas square instances reveal no bit.**
In a finite commutative group, on a nonsquare instance the two message sets are disjoint, so
one deterministic answer function identifies every challenge. On a square instance, translating
the mask by a square root bijects the two message distributions. Every deterministic answer
then gets exactly one half correct.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 8 exercises, Exercise 2, p. 166,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks about quadratic
nonresidues. This proves the challenge analysis on units, not a protocol for nonunits or a
complexity bound for generating uniform masks. -/
theorem challenge {G : Type*} [CommGroup G] [Fintype G] (y : G) :
    (¬(∃ u : G, u^2 = y) → ∃ reply : G → Bool, ∀ r b, reply (message y r b) = b) ∧
    ((∃ u : G, u^2 = y) → ∀ reply : G → Bool, hits y reply = Fintype.card G) := by
  classical
  constructor
  · intro non; refine ⟨fun x => decide (¬∃ u : G, u^2=x),?_⟩; intro r b
    cases b with
    | false => simp [message,show ∃ u : G, u^2 = r^2 from ⟨r,rfl⟩]
    | true =>
      have no : ¬∃ u : G, u^2=y*r^2 := by
        rintro ⟨u,eq⟩; apply non; refine ⟨u/r,?_⟩; simp [div_pow,eq]
      simp [message,no]
  · rintro ⟨u,rfl⟩ reply
    have eq := Equiv.sum_comp (Equiv.mulLeft u) (fun r => (reply (r^2)).toNat)
    change (∑ r, (reply ((u*r)^2)).toNat) = _ at eq
    simp only [mul_pow] at eq
    simp only [hits,message,Bool.false_eq_true,↓reduceIte,Finset.sum_add_distrib]; rw [eq]
    rw [←Finset.sum_add_distrib]; calc
      _ = ∑ _ : G, 1 := Finset.sum_congr rfl fun r _ => by cases reply (r^2) <;> rfl
      _ = _ := by simp

end SquareChallenge
