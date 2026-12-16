/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.SyntacticVCGSyntax
import CSLibExt.Languages.IMP.SyntacticVCG

/-!
# Unique syntactic verification-condition generator

Existence and uniqueness of the function on preconditions, properly annotated commands and
postconditions satisfying the five recursive clauses for assignments, conditionals,
annotated sequences, trailing assignments and while loops. Existence is witnessed by
`Cslib.IMP.SyntacticVCG.conditions` under classical decidability; uniqueness follows by
induction on `Cslib.IMP.SyntacticVCG.AnnotatedCmd` generalizing both assertions.

## References

* Mike Gordon, *Background reading on Hoare Logic*, University of Cambridge Computer Laboratory,
  2016, §§3.3–3.4. <https://www.cl.cam.ac.uk/archive/mjcg/HL/Notes/Notes.pdf>
* Tobias Nipkow and Gerwin Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014, §12.4,
  pp. 208–209, for the semantic counterpart (`Cslib.IMP.ACmd.vc` in ATLAS), not the syntactic rules
  for intermediate assertions. <https://concrete-semantics.org/concrete-semantics-brick.pdf>
-/

@[expose] public section

universe u v w

namespace Cslib.IMP.SyntacticVCG

open FirstOrder FirstOrder.Language

open Classical in
/-- **Unique syntactic verification-condition generator.** For every first-order language
`L` and variable type `Var`, there exists exactly one function on preconditions, properly
annotated commands and postconditions satisfying all five recursive clauses below. Each
clause quantifies both assertions, since recursive calls may change either assertion.

`AnnotatedCmd L Var b` has exactly five constructors and no others: `assign`, `ite`,
`whileLoop`, `seqAssign` and `seq`. The index `b` is `true` exactly for a single assignment;
conditionals, loops and all sequences have index `false`, including sequences consisting
entirely of assignments. `assign` is an assignment without an annotation; `ite` has a guard
and two annotated branches; `whileLoop` has a guard, an invariant after `do` and an annotated
body. `seqAssign` appends an assignment without an intervening assertion. `seq` appends a
command preceded by an assertion, and its final command has type `AnnotatedCmd L Var false`,
so it cannot be an assignment. Thus every nonassignment after the first command of a sequence
has a preceding assertion, and every loop has an invariant. There is no skip or empty sequence.

The five clauses give an assignment's single implication, the conditional's branch conditions,
the split at a nonassignment's annotation, backward substitution for a trailing assignment,
and the loop's entry, exit and body conditions. The output is a list of formulas of `L`, with
no commands; order and duplicate obligations are preserved. `BoundedFormula.subst` replaces
free variables while preserving bound variables, so substitution is capture-avoiding.
Classical decidability supplies equality for `Function.update`, without restricting `Var`.

Sources: M. Gordon, *Background reading on Hoare Logic*, University of Cambridge Computer
Laboratory, 2016, §§3.3–3.4,
<https://www.cl.cam.ac.uk/archive/mjcg/HL/Notes/Notes.pdf>;
T. Nipkow and G. Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014, §12.4,
<https://concrete-semantics.org/concrete-semantics-brick.pdf>, for the semantic counterpart. -/
public theorem exists_unique_conditions (L : Language.{u, v}) (Var : Type w) :
    ∃! f : L.Formula Var → {b : Bool} → AnnotatedCmd L Var b → L.Formula Var →
        List (L.Formula Var),
      (∀ (P Q : L.Formula Var) (V : Var) (E : L.Term Var),
        f P (.assign V E) Q =
          [P.imp (Q.subst (Function.update Term.var V E))]) ∧
      (∀ (P Q : L.Formula Var) (b₁ b₂ : Bool) (S : L.Formula Var)
          (C₁ : AnnotatedCmd L Var b₁) (C₂ : AnnotatedCmd L Var b₂),
        f P (.ite S C₁ C₂) Q =
          f (P ⊓ S) C₁ Q ++ f (P ⊓ S.not) C₂ Q) ∧
      (∀ (P Q : L.Formula Var) (b : Bool) (A : AnnotatedCmd L Var b)
          (R : L.Formula Var) (B : AnnotatedCmd L Var false),
        f P (.seq A R B) Q = f P A R ++ f R B Q) ∧
      (∀ (P Q : L.Formula Var) (b : Bool) (A : AnnotatedCmd L Var b)
          (V : Var) (E : L.Term Var),
        f P (.seqAssign A V E) Q =
          f P A (Q.subst (Function.update Term.var V E))) ∧
      (∀ (P Q : L.Formula Var) (b : Bool) (S R : L.Formula Var)
          (C : AnnotatedCmd L Var b),
        f P (.whileLoop S R C) Q =
          P.imp R :: (R ⊓ S.not).imp Q :: f (R ⊓ S) C R) := by
  classical
  refine ⟨conditions (L := L) (Var := Var), ⟨?h1, ?h2, ?h3, ?h4, ?h5⟩, ?uniq⟩
  · intro P Q V E
    exact conditions_assign P Q V E
  · intro P Q b₁ b₂ S C₁ C₂
    exact conditions_ite P Q S C₁ C₂
  · intro P Q b A R B
    exact conditions_seq P Q A R B
  · intro P Q b A V E
    exact conditions_seq_assign P Q A V E
  · intro P Q b S R C
    exact conditions_while_loop P Q S R C
  · intro f hf
    obtain ⟨hA, hI, hS, hSA, hW⟩ := hf
    have hEq : ∀ (P : L.Formula Var) {b : Bool} (C : AnnotatedCmd L Var b)
        (Q : L.Formula Var), f P C Q = conditions P C Q := by
      intro P b C Q
      induction C generalizing P Q with
      | assign name value =>
        rw [hA, conditions_assign]
      | ite guard thenBranch elseBranch ih1 ih2 =>
        rw [hI, conditions_ite, ih1, ih2]
      | whileLoop guard invariant body ih =>
        rw [hW, conditions_while_loop, ih]
      | seqAssign first name value ih =>
        rw [hSA, conditions_seq_assign, ih]
      | seq first cut last ih1 ih2 =>
        rw [hS, conditions_seq, ih1, ih2]
    funext P b C Q
    exact hEq P C Q

end Cslib.IMP.SyntacticVCG
