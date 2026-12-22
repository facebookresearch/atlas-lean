/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.Polymorphisms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for polymorphisms of a finite relational template

Binary operations built from projections by superposition are polymorphisms, the identity is a
unary polymorphism, hence an endomorphism, and polymorphisms preserve the relations they
preserve by definition, which are primitive-positive definable.
-/

open MetaMathlibExt.Complexity.CSP

namespace MathlibExtTest.TheoryOfComputation.Polymorphisms

/-- Swapping the arguments of a binary polymorphism gives a polymorphism. -/
example (A : FinRelStruct) (f : Operation A 2) (hf : f ∈ Pol A 2) :
    (fun x => f ![x 1, x 0]) ∈ Pol A 2 := by
  have h := comp_mem_Pol A (n := 2) (m := 2) (by norm_num) f ![fun x => x 1, fun x => x 0] hf (by
    intro i
    fin_cases i
    · exact proj_mem_Pol A 2 (by norm_num) 1
    · exact proj_mem_Pol A 2 (by norm_num) 0)
  convert h using 2 with x
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The identity is an endomorphism of a well-formed template. -/
example (A : FinRelStruct) (hA : TemplateWellFormed A) :
    IsHom A A (unaryMap A fun x => x 0) :=
  (mem_Pol_one_iff A hA _).1 (proj_mem_Pol A 1 Nat.one_pos 0)

/-- A polymorphism is a homomorphism from the categorical square. -/
example (A : FinRelStruct) (f : Operation A 2) (hf : f ∈ Pol A 2) :
    IsHom (categoricalPower A 2) A (powerMap A 2 f) :=
  (mem_Pol_iff_isHom A 2 (by norm_num) f).1 hf

end MathlibExtTest.TheoryOfComputation.Polymorphisms
