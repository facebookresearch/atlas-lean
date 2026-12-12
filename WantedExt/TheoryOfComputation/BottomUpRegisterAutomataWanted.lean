/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Data.W.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Defs
public import MathlibExt.TheoryOfComputation.BottomUpRegisterAutomata

@[expose] public section

namespace Cslib.BottomUpRegisterAutomataWanted

/-- Equivalence of functional automata means equality of partial functions,
including agreement on the domain. Both automata use the same ranked alphabet. -/
def BottomUpRegisterAutomaton.EquivalenceProblem {A State₁ State₂ Symbol : Type*}
    {alg : RegisterAlgebra A} (M : BottomUpRegisterAutomaton alg State₁ Symbol)
    (N : BottomUpRegisterAutomaton alg State₂ Symbol) (h : M.rank = N.rank) : Prop :=
  M.Functional ∧ N.Functional ∧
    ∀ t y, M.Semantics t y ↔
      N.Semantics (cast (congrArg (fun rank => WType (fun a => Fin (rank a))) h) t) y

/-- Monadic input has at most one child at each node. -/
def BottomUpRegisterAutomaton.Monadic {A State Symbol : Type*} {alg : RegisterAlgebra A}
    (M : BottomUpRegisterAutomaton alg State Symbol) : Prop :=
  ∀ a, M.rank a ≤ 1

/-- Three binary operation symbols, naming addition, multiplication and composition. -/
def compositionLanguage : FirstOrder.Language.{0, 0} where
  Functions k := {_i : Fin 3 // k = 2}
  Relations _ := Empty

/-- The composition algebra of univariate rational polynomials. Operation symbols
`0`, `1`, and `2` interpret addition, multiplication, and `P.comp Q`, respectively. -/
noncomputable def compositionAlgebra : RegisterAlgebra (Polynomial ℚ) where
  language := compositionLanguage
  algebraic := by
    intro k
    change IsEmpty Empty
    infer_instance
  finite_operations := by
    apply Finite.of_injective (fun d : Σ k, compositionLanguage.Functions k => d.2.val)
    rintro ⟨k, i, hk⟩ ⟨l, j, hl⟩ hij
    cases hk
    cases hl
    cases hij
    rfl
  interpretation :=
    { funMap := fun ⟨i, hk⟩ xs => by
        subst hk
        exact if i = 0 then xs 0 + xs 1
          else if i = 1 then xs 0 * xs 1 else (xs 0).comp (xs 1)
      RelMap := fun r => Empty.elim r }

end Cslib.BottomUpRegisterAutomataWanted
