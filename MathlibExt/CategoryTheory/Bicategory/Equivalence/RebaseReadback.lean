/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Transport
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence

/-!
# Whole original equivalences under endpoint transport

Endpoint transport retains the entire equivalence record, including its
specified inverse, unit, counit and both triangle proofs. This statement
is proved with abstract endpoints before any concrete functor is used.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
universe u v w

open CategoryTheory

namespace CategoryTheory.Bicategory.Equivalence

variable {B : Type u} [Bicategory.{w, v} B]

/-- The entire original equivalence is retained under the two actual endpoint equalities. -/
theorem rebase_heq {a₀ a₁ b₀ b₁ : B} (ha : a₀ = a₁) (hb : b₀ = b₁)
    (e : Equivalence a₁ b₁) : HEq (rebase ha hb e) e := by
  cases ha
  cases hb
  rfl

/-- The original chronological composite and its entire chosen inverse are retained under the same three endpoint
transports. -/
theorem rebase_trans_symm_heq {a₀ a₁ b₀ b₁ c₀ c₁ : B}
    (ha : a₀ = a₁) (hb : b₀ = b₁) (hc : c₀ = c₁)
    (e : Equivalence a₁ b₁) (s : Equivalence c₁ b₁) :
    HEq ((rebase ha hb e).trans (rebase hc hb s).symm) (e.trans s.symm) := by
  cases ha
  cases hb
  cases hc
  rfl

end CategoryTheory.Bicategory.Equivalence
