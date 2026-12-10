/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Syntax

/-!
# Properly annotated while commands

Terms, guards and assertions come from the same first-order language. A nonempty sequence is
built by appending assignments directly and other commands with a preceding assertion. Each while
loop has an invariant.

## References

* Mike Gordon, *Background reading on Hoare Logic*, University of Cambridge Computer Laboratory,
  2016, §3.3 and the sequence cases of §3.4.
  <https://www.cl.cam.ac.uk/archive/mjcg/HL/Notes/Notes.pdf>
-/

public section

universe u v w

namespace Cslib.IMP.SyntacticVCG

open FirstOrder

/-- **Properly annotated while commands.** For a first-order language `L` and a type `Var` of
program variables, an assignment stores a variable and an `L`-term over `Var`. A conditional has
an `L`-formula over `Var` as its guard and two properly annotated branches. A while loop has a
formula as its guard, a formula as its invariant and a properly annotated body. A sequence starts
with a command and appends either an assignment without an assertion, or a nonassignment
preceded by an assertion (also an `L`-formula over `Var`). There is no empty sequence or skip.
The index is `true` only for a single assignment, and `false` for a conditional, loop or sequence.
See Mike Gordon, *Background reading on Hoare Logic*, §3.3 and the sequence cases of §3.4. -/
inductive AnnotatedCmd (L : Language.{u, v}) (Var : Type w) : Bool → Type _ where
  | assign (name : Var) (value : L.Term Var) : AnnotatedCmd L Var true
  | ite {b₁ b₂ : Bool} (guard : L.Formula Var)
      (thenBranch : AnnotatedCmd L Var b₁) (elseBranch : AnnotatedCmd L Var b₂) :
      AnnotatedCmd L Var false
  | whileLoop {b : Bool} (guard invariant : L.Formula Var) (body : AnnotatedCmd L Var b) :
      AnnotatedCmd L Var false
  | seqAssign {b : Bool} (first : AnnotatedCmd L Var b) (name : Var) (value : L.Term Var) :
      AnnotatedCmd L Var false
  | seq {b : Bool} (first : AnnotatedCmd L Var b) (cut : L.Formula Var)
      (last : AnnotatedCmd L Var false) : AnnotatedCmd L Var false

end Cslib.IMP.SyntacticVCG
