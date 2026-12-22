/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Quiver.PathCancellationTransport
import MathlibExt.Combinatorics.Quiver.PathMapLength
import MathlibExt.CategoryTheory.Tricategory.Algebraic.Strictification.Strings
import MathlibExt.CategoryTheory.Tricategory.Algebraic.Strictification.Associations
import MathlibExt.CategoryTheory.Tricategory.Algebraic.Strictification.Constraints
import MathlibExt.CategoryTheory.Tricategory.Algebraic.Strictification.AssociationChoice
import MathlibExt.CategoryTheory.Tricategory.Algebraic.Strictification.LinearGraph

/-!
# Complete importing client for the string-strictification presentation

These clients use the exported presentation layer from an independent module:
composable strings and their substring spans and replacements, unit-aware
binary associations, the constraint words between associations, the
independent association choices, and the finite linear graphs. Positions stay
integers, constraint words stay words, boundaries stay dependent indices, and
object and generating-Hom universes remain independent. No parallel constraint
words are identified and no quotient is taken.
-/

namespace MathlibExtTest.Tricategory.Algebraic.Strictification.CompleteImportIntegrity

open Quiver CategoryTheory.Gurski.StringStrictification

universe u v u' v'

variable {B : Type u} [Quiver.{v} B]

section Spans

variable {a b c d : B}

/-- An arbitrary prefix, middle and suffix give the prefix length as lower position. -/
example (p : Word a c) (m : Word c d) (q : Word d b) :
    (Word.Span.ofParts p m q).lower = p.length := rfl

/-- The upper position adds exactly the selected substring, empty cases included. -/
example (p : Word a c) (m : Word c d) (q : Word d b) :
    (Word.Span.ofParts p m q).upper = p.length + m.length := rfl

/-- Position accounting retains every arrow of the original string. -/
example (s : Word a b) (S : Word.Span s) : s.length = S.upper + S.after := S.length_eq

/-- No span extends past the end of its string. -/
example (s : Word a b) (S : Word.Span s) : S.upper ≤ s.length := S.upper_le_length

/-- Both substring endpoints occur in their required order. -/
example (s : Word a b) (S : Word.Span s) : S.lower ≤ S.upper := S.lower_le_upper

/-- Appending a context after the whole-string span keeps its upper position. -/
example (s : Word a b) (q : Word b c) :
    ((Word.Span.whole s).append q).upper = s.length := by simp

/-- Prepending a context shifts the lower position by exactly that prefix. -/
example (s : Word a b) (p : Word c a) (S : Word.Span s) :
    (S.prepend p).lower = p.length + S.lower := by simp

/-- The empty span at the initial boundary has upper position zero. -/
example (s : Word a b) : (Word.Span.initialEmpty s).upper = 0 := rfl

/-- The empty span at the final boundary sits at the end of the string. -/
example (s : Word a b) : (Word.Span.finalEmpty s).lower = s.length := rfl

end Spans

section Replacements

variable {a b c : B}

/-- Source and target lengths differ only inside the selected substrings. -/
example (s t : Word a b) (R : Word.Replacement s t) :
    s.length + R.target.length = t.length + R.source.length := R.length_balance

/-- Reversing a replacement twice recovers it, contexts unchanged. -/
example (s t : Word a b) (R : Word.Replacement s t) : R.reverse.reverse = R := by simp

/-- The source span of a replacement reads back the source upper position. -/
example (s t : Word a b) (R : Word.Replacement s t) :
    R.sourceSpan.upper = R.sourceUpper := rfl

/-- The target span of a replacement reads back the target upper position. -/
example (s t : Word a b) (R : Word.Replacement s t) :
    R.targetSpan.upper = R.targetUpper := rfl

/-- A common suffix leaves all three positions of a replacement fixed. -/
example (s t : Word a b) (R : Word.Replacement s t) (q : Word b c) :
    (R.append q).sourceUpper = R.sourceUpper := rfl

end Replacements

section Associations

variable {a b c d : B}

/-- Flattening loses exactly the inserted units and the parentheses. -/
example (p : Term a b) : p.flatten.length = p.atoms := by simp

/-- Every term is a nonempty binary tree, unit-only terms included. -/
example (p : Term a b) : p.atoms + p.units = p.nodes + 1 := p.leaves_eq_nodes_add_one

/-- Two chronological arrows have one binary standard composite. -/
example (f : a ⟶ b) (g : b ⟶ c) :
    Term.standard (f.toPath.cons g) = .comp (.atom f) (.atom g) := by simp

/-- Three chronological arrows keep the source's leftward tensor bias. -/
example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Term.standard ((f.toPath.cons g).cons h) =
      .comp (.atom f) (.comp (.atom g) (.atom h)) := by simp

/-- The empty string evaluates to a single unit leaf, not to an arrow. -/
example (x : B) : Term.standard (Path.nil : Word x x) = .unit x := rfl

/-- Arbitrarily many units may be inserted without changing the string. -/
example (s : Word a b) (n : Nat) :
    ((Term.standard s).insertInitialUnits n).flatten = s := by simp

/-- Unit insertion at the final boundary is equally invisible to flattening. -/
example (s : Word a b) (n : Nat) :
    ((Term.standard s).insertFinalUnits n).flatten = s := by simp

/-- A unit-only term of any size still flattens to the empty string. -/
example (x : B) (n : Nat) : (Term.unitCopies x n).flatten = Path.nil := by simp

/-- Every association uses exactly the original number of arrows. -/
example (s : Word a b) : (Association.standard s).val.atoms = s.length :=
  Association.atoms_eq (Association.standard s)

/-- Associations compose without choosing a new association for the concatenation. -/
example (s : Word a b) (t : Word b c) :
    ((Association.standard s).comp (Association.standard t)).val =
      .comp (Term.standard s) (Term.standard t) := rfl

end Associations

section ConstraintWords

variable {a b : B}

/-- A constraint word reorders, deletes or duplicates no generating arrow. -/
example (p : Term a b) : p.flatten = (Term.standard p.flatten).flatten :=
  Constraint.flatten_eq (Constraint.normalize p)

/-- Reversal retains every chosen structural generator exactly once. -/
example {p q : Term a b} (η : Constraint p q) : η.reverse.steps = η.steps := by simp

/-- Reversing twice selects no new reverse generator. -/
example {p q : Term a b} (η : Constraint p q) : η.reverse.reverse = η := by simp

/-- The chosen reverse of the normalization is retained as a word. -/
example (p : Term a b) : (Constraint.denormalize p).reverse = Constraint.normalize p := by simp

/-- A unit-only association normalizes by the ordinary identity, with no generator. -/
example (x : B) : (Constraint.normalize (Term.unit x)).steps = 0 := rfl

/-- The canonical comparison between reversed endpoints uses the same words. -/
example {s : Word a b} (p q : Association s) :
    (Constraint.between p q).reverse = Constraint.between q p :=
  Constraint.between_reverse p q

end ConstraintWords

section Choices

variable {a b : B}

/-- The identical-association comparison is the ordinary identity word. -/
example (A : AssociationChoice B) {s : Word a b} (p : Association s) :
    A.comparison p p = .id p.val := by simp

/-- A distinct pair retains exactly the chosen word. -/
example (A : AssociationChoice B) {s : Word a b} (p q : Association s) (h : p ≠ q) :
    A.comparison p q = A.cell p q h := A.comparison_of_ne p q h

/-- Reversal of a choice reverses the comparison in the opposite direction. -/
example (A : AssociationChoice B) {s : Word a b} (p q : Association s) :
    A.reverse.comparison p q = (A.comparison q p).reverse := A.reverse_comparison p q

/-- The comparison inverse is obtained by reversing twice, not by choosing again. -/
example (A : AssociationChoice B) {s : Word a b} (p : Association s) :
    (A.toStandard p).reverse = A.fromStandard p := A.toStandard_reverse p

/-- The canonical choice fixes the standard association's own comparison. -/
example (s : Word a b) :
    (AssociationChoice.canonical : AssociationChoice B).toStandard (Association.standard s) =
      .id (Term.standard s) := by simp

end Choices

section LinearPresentations

/-- The original linear string has exactly its own number of arrows. -/
example (n : Nat) : (LinearGraph.line n).length = n := by simp

/-- No generating arrow of a labeled diagram is omitted. -/
example (n : Nat) (D : LinearGraph.Diagram B n) : D.word.length = n := by simp

/-- The empty diagram's word is the unique empty string at its object. -/
example (x : B) : (LinearGraph.Diagram.empty (B := B) x).word = Path.nil := rfl

/-- The singleton diagram retains its one original arrow. -/
example {a b : B} (f : a ⟶ b) : (LinearGraph.Diagram.singleton f).word = f.toPath := rfl

/-- Every original string has a finite linear presentation reading back to it. -/
example {a b : B} (p : Path a b) : HEq (LinearGraph.Diagram.ofWord p).diagram.word p :=
  LinearGraph.Diagram.ofWord_readback p

/-- A finite presentation changes neither original boundary object. -/
example {a b : B} (p : Path a b) :
    (LinearGraph.Diagram.ofWord p).diagram.point (LinearGraph.Vertex.initial p.length) = a :=
  LinearGraph.Diagram.ofWord_source p

/-- Every path of the line advances by exactly its length. -/
example {n : Nat} {x y : LinearGraph.Vertex n} (p : Path x y) :
    x.position.val + p.length = y.position.val := LinearGraph.path_progress p

end LinearPresentations

section IndependentLabelUniverses

variable {C : Type u'} [Quiver.{v'} C]

/-- Relabeling does not change the number of generating leaves. -/
example (F : Prefunctor B C) {a b : B} (p : Term a b) :
    (Term.map F p).atoms = p.atoms := by simp

/-- Relabeling does not silently normalize away the unit choices. -/
example (F : Prefunctor B C) {a b : B} (p : Term a b) :
    (Term.map F p).units = p.units := by simp

/-- Relabeling preserves the actual chosen binary tree. -/
example (F : Prefunctor B C) {a b : B} (p : Term a b) :
    (Term.map F p).nodes = p.nodes := by simp

/-- Every prefunctor retains the length of the whole native path. -/
example (F : Prefunctor B C) {x y : B} (p : Path x y) :
    (F.mapPath p).length = p.length := Path.mapPath_length F p

end IndependentLabelUniverses

section PathTransport

variable {x y z : B}

/-- Whole-path cancellation retains both original endpoints. -/
example (p : Path x y) (q r : Path y z) (h : p.comp q = p.comp r) : q = r :=
  eq_of_heq (Path.comp_heq_cancel_left (a := p) (a' := p) (b := q) (b' := r)
    rfl rfl rfl HEq.rfl (heq_of_eq h))

/-- Equal endpoints and readbacks retain the native path constructor. -/
example (p : Path x y) (e : y ⟶ z) : HEq (p.cons e) (p.cons e) :=
  Path.cons_heq rfl rfl rfl HEq.rfl HEq.rfl

end PathTransport

end MathlibExtTest.Tricategory.Algebraic.Strictification.CompleteImportIntegrity
