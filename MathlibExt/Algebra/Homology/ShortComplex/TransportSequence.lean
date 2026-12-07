/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Transport of exact sequences along object isomorphisms

Given a short complex and isomorphisms on its three objects, conjugate each
arrow by the corresponding isomorphisms. The resulting short complex is
isomorphic to the original one, and hence has the same exactness property.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (S : ShortComplex C) {A B D : C}
variable (e₁ : S.X₁ ≅ A) (e₂ : S.X₂ ≅ B) (e₃ : S.X₃ ≅ D)

/-- Conjugate the two arrows of a short complex along three object isomorphisms. -/
def transportSequence : ShortComplex C :=
  ShortComplex.mk (e₁.inv ≫ S.f ≫ e₂.hom) (e₂.inv ≫ S.g ≫ e₃.hom) (by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc S.f S.g e₃.hom, S.zero, zero_comp, comp_zero])

/-- The object isomorphisms induce an isomorphism of the transported short complex. -/
def transportSequenceIso : S ≅ transportSequence S e₁ e₂ e₃ :=
  ShortComplex.isoMk e₁ e₂ e₃
    (by simp only [transportSequence, Category.assoc, Iso.hom_inv_id_assoc])
    (by simp only [transportSequence, Category.assoc, Iso.hom_inv_id_assoc])

/-- Exactness is preserved by transport along object isomorphisms. -/
lemma transportSequence_exact (hS : S.Exact) : (transportSequence S e₁ e₂ e₃).Exact :=
  ShortComplex.exact_of_iso (transportSequenceIso S e₁ e₂ e₃) hS

end CategoryTheory.ShortComplex
