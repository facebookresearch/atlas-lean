/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Algebraic.Strictification.Constraints

/-!
# The independent choices of association constraints

A choice selects a concrete structural word for each pair of distinct
associations of one string. Identical associations use the ordinary identity.
This fixes the comparison choices while keeping the source's standard
evaluation fixed. No equation between independently chosen words, cap
comparison, or admissible-coherence theorem is assumed here.
-/

@[expose] public section

namespace CategoryTheory.Gurski.StringStrictification

universe u v

variable (B : Type u) [Quiver.{v} B]

/-- A set of Gurski's independent association comparison choices. -/
structure AssociationChoice where
  /-- The selected constraint word for a pair of distinct associations. -/
  cell : ∀ {a b : B} {s : Word a b} (p q : Association s),
    p ≠ q → Constraint p.val q.val

namespace AssociationChoice

variable {B} {a b c : B}

/-- The identity case is fixed, independently of the choices on distinct pairs. -/
noncomputable def comparison (A : AssociationChoice B) {s : Word a b}
    (p q : Association s) : Constraint p.val q.val := by
  classical
  exact if h : p = q then Constraint.cast rfl (congrArg Subtype.val h) (.id p.val)
    else A.cell p q h

/-- The comparison at an identical association is the ordinary identity word. -/
@[simp] theorem comparison_self (A : AssociationChoice B) {s : Word a b}
    (p : Association s) : A.comparison p p = .id p.val := by
  classical
  simp [comparison]

/-- A distinct-pair comparison retains exactly the user's chosen word. -/
theorem comparison_of_ne (A : AssociationChoice B) {s : Word a b}
    (p q : Association s) (h : p ≠ q) : A.comparison p q = A.cell p q h := by
  classical
  simp [comparison, h]

/-- The canonical normalization route provides one actual set of choices. -/
def canonical : AssociationChoice B where
  cell p q _ := Constraint.between p q

/-- Reversal gives another permitted set of choices using the same generators. -/
def reverse (A : AssociationChoice B) : AssociationChoice B where
  cell p q h := (A.cell q p (Ne.symm h)).reverse

/-- Reversing twice changes neither the chosen word nor its endpoints. -/
theorem reverse_reverse (A : AssociationChoice B) : A.reverse.reverse = A := by
  cases A with
  | mk cell =>
    simp only [reverse]
    congr 1
    funext a b s p q h
    exact Constraint.reverse_reverse _

/-- The ordinary identical-pair choice remains fixed after reversal. -/
theorem reverse_comparison (A : AssociationChoice B) {s : Word a b}
    (p q : Association s) : A.reverse.comparison p q = (A.comparison q p).reverse := by
  classical
  by_cases h : p = q
  · subst q
    simp [Constraint.reverse]
  · rw [comparison_of_ne _ _ _ h, comparison_of_ne _ _ _ (Ne.symm h)]
    rfl

/-- The chosen word in the opposite direction is an independent input.
The construction never identifies it with the reversed forward word. -/
noncomputable def independentlyChosenReverse (A : AssociationChoice B) {s : Word a b}
    (p q : Association s) : Constraint q.val p.val := A.comparison q p

/-- The source-prescribed reverse uses the chosen forward word's exact reverse. -/
noncomputable def reversedForward (A : AssociationChoice B) {s : Word a b}
    (p q : Association s) : Constraint q.val p.val := (A.comparison p q).reverse

/-- Compare standard evaluation to a selected association of the same string. -/
noncomputable def fromStandard (A : AssociationChoice B) {s : Word a b}
    (p : Association s) : Constraint (Term.standard s) p.val :=
  A.comparison (Association.standard s) p

/-- Reverse that exact word, as in the source definition of basic-cell evaluation. -/
noncomputable def toStandard (A : AssociationChoice B) {s : Word a b}
    (p : Association s) : Constraint p.val (Term.standard s) :=
  (A.fromStandard p).reverse

@[simp] theorem fromStandard_standard (A : AssociationChoice B) (s : Word a b) :
    A.fromStandard (Association.standard s) = .id (Term.standard s) :=
  A.comparison_self _

@[simp] theorem toStandard_standard (A : AssociationChoice B) (s : Word a b) :
    A.toStandard (Association.standard s) = .id (Term.standard s) := by
  simp [toStandard, Constraint.reverse]

/-- The comparison inverse is obtained by reversing twice, not by choosing again. -/
@[simp] theorem toStandard_reverse (A : AssociationChoice B) {s : Word a b}
    (p : Association s) : (A.toStandard p).reverse = A.fromStandard p :=
  Constraint.reverse_reverse _

end AssociationChoice

end CategoryTheory.Gurski.StringStrictification

#print axioms CategoryTheory.Gurski.StringStrictification.AssociationChoice.canonical
#print axioms CategoryTheory.Gurski.StringStrictification.AssociationChoice.comparison
#print axioms CategoryTheory.Gurski.StringStrictification.AssociationChoice.toStandard
