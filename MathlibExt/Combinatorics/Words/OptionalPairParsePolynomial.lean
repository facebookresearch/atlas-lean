/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Productive parses of a star with two optional letters -/

@[expose] public section
namespace OptionalPairs

/-- **Render a list of nonempty iterations of the optional-zero optional-one block.**
A present Boolean encodes a singleton; none encodes a joined zero-one pair. The all-empty
iteration has been discarded, so ambiguity from inserting arbitrarily many empty factors
is not part of the count.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
Exercise 3(c), p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These three cases
are the productive choices inside the starred expression. -/
def render : List (Option Bool) → List Bool
  | [] => [] | none::p => false::true::render p | some b::p => b::render p

/-- **Count adjacent zero-one sites, which cannot overlap one another.**
After a zero followed by one, resume after both bits; in all other cases resume after
the first bit. This is exactly the number of potential joins in a productive parsing.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
Exercise 3(c), p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This counts the
positions where a join is possible; `profile` groups factorizations by how many joins they
actually use. -/
def sites : List Bool → Nat
  | [] => 0 | false::true::w => sites w+1 | _::w => sites w

/-- **Enumerate parses without introducing any empty factors.**
At each zero-one site retain the two singleton factors or consume both letters as a
single factor. All other first letters are forced. These branches have different first
pieces, even when the original word contains many repeated bits.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
Exercise 3(c), p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This enumerator
accounts for the nonempty iterations in the source expression. -/
def parses : List Bool → List (List (Option Bool))
  | [] => [[]]
  | false::true::w => (parses w).map (none::·) ++ (parses w).map (some false::some true::·)
  | b::w => (parses w).map (some b::·)

/-- **Join counts are binomial and the shortest productive parse is unique.**
For any binary word with $r$ zero-one sites, precisely $\binom{r}{j}$ parses use $j$
joined pairs. Every productive parse is listed, and has length equal to the input length
minus its join count. Thus joining all $r$ sites gives the unique minimum-length parse;
empty star iterations are excluded throughout.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
Exercise 3(c), p. 10,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks
for equivalence with all binary words. The join census and shortest-factorization result are
proved here. -/
theorem profile (w : List Bool) :
    (∀ p, p ∈ parses w ↔ render p=w) ∧
    (∀ p ∈ parses w, p.length+p.count none=w.length) ∧
    ∀ j, ((parses w).filter (fun p => p.count none=j)).length=(sites w).choose j := by
  have size (p : List (Option Bool)) : p.length+p.count none=(render p).length := by
    induction p with | nil => rfl | cons a p ih => cases a <;> simp [render] <;> omega
  have members (u : List Bool) (p : List (Option Bool)) : p ∈ parses u ↔ render p=u := by
    induction u using parses.induct generalizing p with
    | case1 => cases p with
      | nil => simp [render,parses]
      | cons a p => cases a <;> simp [render,parses]
    | case2 w ih =>
      cases p with
      | nil => simp [render,parses]
      | cons a p => cases a with
        | none => simp [render,parses,ih]
        | some b => cases p with
          | nil => simp [render,parses]
          | cons c p => cases c <;> simp [render,parses,ih,eq_comm,and_comm,and_assoc]
    | case3 b w h ih => cases p with
      | nil => simp [parses,render]
      | cons a p => cases a with
        | some a => simp [parses,render,ih,eq_comm,and_comm]
        | none => simp [parses,render]; grind
  have cnt (u : List Bool) (j : Nat) : ((parses u).filter (fun p => p.count none=j)).length=
      (sites u).choose j := by
    induction u using parses.induct generalizing j with
    | case1 => cases j <;> simp [parses,sites]
    | case2 u ih => cases j with
      | zero => simp [parses,sites,List.filter_map,Function.comp_def,ih]
      | succ j => simp [parses,sites,List.filter_map,Function.comp_def,ih,Nat.choose_succ_succ]
    | case3 b u h ih => simpa [parses,sites,h,List.filter_map,Function.comp_def] using ih j
  exact ⟨members _,fun p m => (members _ _).1 m ▸ size p,cnt _⟩

end OptionalPairs
