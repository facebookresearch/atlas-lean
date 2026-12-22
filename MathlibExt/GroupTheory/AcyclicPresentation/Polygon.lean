/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AcyclicPresentation.Icosahedral
import Mathlib.Tactic.FinCases

/-!
# Oriented boundary paths of the two polygons

Cancel the adjacent $b,b^{-1}$ in the second attaching loop. In the determinant-one cover
the resulting loops are simple octagons and pentagons, including their marked closing edges.
-/

@[expose] public section

namespace AcyclicPresentation

abbrev Letter := Bool × Bool
abbrev word : Bool → List Letter
  | false => [(false,true), (false,true), (false,true), (false,true), (false,true),
      (true,false), (true,false), (true,false)]
  | true => [(true,true), (true,true), (false,false), (true,false), (false,false)]

abbrev Slot (r : Bool) := Fin (word r).length

def evalLetter {G : Type*} [Group G] (v : Bool → G) (l : Letter) : G :=
  if l.2 then v l.1 else (v l.1)⁻¹

abbrev spell {G : Type*} [Group G] (v : Bool → G) (l : List Letter) :=
  FreeGroup.lift v (FreeGroup.mk l)

lemma spell_rel (r : Bool) : spell FreeGroup.of (word r) = rel r := by
  cases r <;> simp [word, spell, FreeGroup.lift_mk, rel, a, b, pow_succ, mul_assoc]

abbrev side (r : Bool) (j : Slot r) : Letter := (word r)[j.val]
def corner (r : Bool) (j : Slot r) : Sheet := spell step ((word r).take j.val)

def after (r : Bool) (j : Slot r) := corner r j * evalLetter step (side r j)
def source (r : Bool) (j : Slot r) := if (side r j).2 then corner r j else after r j

lemma endpoints (r : Bool) (j : Slot r) : source r j * step (side r j).1 =
    if (side r j).2 then after r j else corner r j := by
  simp only [source, after, evalLetter]; split <;> simp_all

def following (r : Bool) (j : Slot r) : Slot r :=
  ⟨(j.val + 1) % (word r).length, Nat.mod_lt _ (by cases r <;> decide)⟩

/-- **The relators lift to simple octagons and pentagons.** Read the first relator as
five forward $a$ edges followed by three backward $b$ edges. After canceling the backtrack
in the second relator, read two forward $b$ edges and backward $a,b,a$. Multiplying the
finite-field sheet matrices along each word gives distinct successive corners, and the end
of each directed side is the start of the next side cyclically.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.38, printed p. 142, for the attaching words. The
simple lifted polygons in the determinant-one group are derived here. -/
theorem simple_rims (r : Bool) : Function.Injective (corner r) ∧
    ∀ j, after r j = corner r (following r j) := by
  change (∀ i j, corner r i = corner r j → i = j) ∧ _
  cases r <;> decide +kernel

end AcyclicPresentation
