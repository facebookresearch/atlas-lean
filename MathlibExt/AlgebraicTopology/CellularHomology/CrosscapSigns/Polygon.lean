/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Signed cellular transport around the crosscap polygon
-/

@[expose] public section
namespace CellularHomology.CrosscapSigns
variable {g : ℕ} (e : Fin g → Bool)

abbrev unitSign (i : Fin g) : ℤˣ := if e i then -1 else 1
abbrev sgn (i : Fin g) : ℤ := (unitSign e i : ℤˣ)
abbrev squares (l : List (Fin g)) := l.flatMap fun i => [i, i]
abbrev polygon (g : ℕ) := squares (List.finRange g)
abbrev relator (g : ℕ) := ((polygon g).map FreeGroup.of).prod
abbrev group (g : ℕ) := PresentedGroup ({relator g} : Set (FreeGroup (Fin g)))

private lemma lift_squares (l : List (Fin g)) :
    FreeGroup.lift (unitSign e) (((squares l).map FreeGroup.of).prod) = 1 := by
  induction l with
  | nil => simp [squares]
  | cons i l ih =>
    change FreeGroup.lift _
      (FreeGroup.of i * (FreeGroup.of i * ((squares l).map FreeGroup.of).prod)) = _
    rw [map_mul, map_mul, FreeGroup.lift_apply_of, ih, mul_one]
    cases h : e i <;> simp [unitSign, h]

def character : group g →* ℤˣ := PresentedGroup.toGroup (f := unitSign e) (by
  rintro r (rfl : r = relator g); exact lift_squares e _)

lemma character_generator (i : Fin g) : character e (PresentedGroup.of i) = unitSign e i :=
  PresentedGroup.toGroup.of ..

-- Each occurrence contributes its transported sheet to its own edge coordinate.
def walk : List (Fin g) → Fin g → ℤ
  | [], _ => 0
  | i :: l, a => (if i = a then 1 else 0) + sgn e i * walk l a

private lemma walk_pair (i a : Fin g) (l : List (Fin g)) : walk e (i :: i :: l) a =
    (if i = a then 1 + sgn e a else 0) + walk e l a := by
  by_cases h : i = a
  · subst i; cases q : e a <;> simp [walk, sgn, unitSign, q]; omega
  · cases q : e i <;> simp [walk, sgn, unitSign, q, h]

lemma walk_squares (l : List (Fin g)) (a : Fin g) : walk e (squares l) a =
    (l.count a : ℤ) * (1 + sgn e a) := by
  induction l with
  | nil => simp [squares, walk]
  | cons i l ih =>
    change walk e (i :: i :: squares l) a = _
    rw [walk_pair, ih]; by_cases hi : i = a
    · subst i; rw [List.count_cons_self, ite_eq_left rfl, Nat.cast_add_one]; ring
    · simp [hi]

/-- **The signed incidence of the crosscap polygon on edge $i$ is $1+\epsilon_i$.**
For the forward attaching word $a_1^2\cdots a_g^2$, let $\epsilon_i=+1$ or $-1$ denote transport
across edge $i$. Starting on the positive sheet, the signed total over that edge in the
lifted attaching walk is $1+\epsilon_i$. In particular the orientation character gives zero
on every edge of the polygon boundary.

Source: Derived here for the polygon model of the problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 2, printed p. 336, for the orientation-system groups. Example 2.37, printed
p. 141, gives the polygon, its ordinary boundary and its ordinary homology. -/
theorem polygon_read (a : Fin g) : walk e (polygon g) a = 1 + sgn e a := by
  rw [walk_squares, List.count_finRange,
    Nat.cast_one, one_mul]

end CellularHomology.CrosscapSigns
