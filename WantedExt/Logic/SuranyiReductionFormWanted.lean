/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.ModelTheory.PrenexReduction

@[expose] public section

namespace MathlibExt.Logic.SuranyiReductionFormWanted

open FirstOrder FirstOrder.Language

def calculusLanguage : Language where
  Functions := fun _ => Empty
  Relations := fun _ => ℕ

def IsReductionMatrix : ∀ {n : ℕ}, PrenexFormula calculusLanguage Empty n → Prop
  | _, .rel (k := k) _ _ => k = 1 ∨ k = 2
  | _, .neg φ => IsReductionMatrix φ
  | _, .disj φ ψ => IsReductionMatrix φ ∧ IsReductionMatrix ψ
  | _, _ => False

/-- Surányi reduction form is the syntactic class of formulas
`(∃ x)(∃ y)(∃ z) M₁ ∨ (∃ x)(∃ y)(∀ z) M₂`, where both matrices
are quantifier-free, use only unary and binary predicate letters, and contain
no variables other than `x`, `y`, and `z`.

The calculus has natural-numbered predicate letters at every arity and no equality,
function symbols, or individual constants. Its primitive connectives are negation,
disjunction, and existential quantification; other connectives are abbreviations.
In particular, the universal quantifier in the second disjunct is written as
`¬∃ z¬`. The matrices have no free-variable indices; their three bound-variable
levels `0`, `1`, and `2` represent `x`, `y`, and `z`, respectively.

Source: A. Nakamura, *On a propositional calculus whose decision problem is recursively
unsolvable*, Nagoya Mathematical Journal 38 (1970), 145–152, §2, p. 147 and §3, p. 151,
doi:10.1017/S0027763000013593. -/
def_wanted suranyiReductionForm :
    { S : Set (PrenexFormula calculusLanguage Empty 0) //
      ∀ φ, φ ∈ S ↔
        ∃ M₁ M₂ : PrenexFormula calculusLanguage Empty 3,
          IsReductionMatrix M₁ ∧ IsReductionMatrix M₂ ∧
          φ = .disj
            (.quant .ex (.quant .ex (.quant .ex M₁)))
            (.quant .ex (.quant .ex (.neg (.quant .ex (.neg M₂))))) }

end MathlibExt.Logic.SuranyiReductionFormWanted
