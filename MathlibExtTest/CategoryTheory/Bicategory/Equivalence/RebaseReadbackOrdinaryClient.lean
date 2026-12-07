/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Bicategory.Equivalence.RebaseReadback

open CategoryTheory CategoryTheory.Bicategory

namespace MathlibExtTest.Bicategory.RebaseReadback

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-! Whole-record readback of an equivalence under two endpoint equalities. -/

example {a₀ a₁ b₀ b₁ : B} (ha : a₀ = a₁) (hb : b₀ = b₁) (e : a₁ ≌ b₁) :
    HEq (Bicategory.Equivalence.rebase ha hb e) e :=
  Bicategory.Equivalence.rebase_heq ha hb e

example {a b : B} (e : a ≌ b) : Bicategory.Equivalence.rebase rfl rfl e = e :=
  eq_of_heq (Bicategory.Equivalence.rebase_heq rfl rfl e)

/-! The chronological composite with its chosen inverse, under three transports. -/

example {a₀ a₁ b₀ b₁ c₀ c₁ : B} (ha : a₀ = a₁) (hb : b₀ = b₁) (hc : c₀ = c₁)
    (e : a₁ ≌ b₁) (s : c₁ ≌ b₁) :
    HEq ((Bicategory.Equivalence.rebase ha hb e).trans
        (Bicategory.Equivalence.rebase hc hb s).symm) (e.trans s.symm) :=
  Bicategory.Equivalence.rebase_trans_symm_heq ha hb hc e s

example {a b c : B} (e : a ≌ b) (s : c ≌ b) :
    (Bicategory.Equivalence.rebase rfl rfl e).trans
        (Bicategory.Equivalence.rebase rfl rfl s).symm = e.trans s.symm :=
  eq_of_heq (Bicategory.Equivalence.rebase_trans_symm_heq rfl rfl rfl e s)

#print axioms CategoryTheory.Bicategory.Equivalence.rebase_heq
#print axioms CategoryTheory.Bicategory.Equivalence.rebase_trans_symm_heq

end MathlibExtTest.Bicategory.RebaseReadback
