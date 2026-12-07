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
# Transporting an actual exact sequence through constructed charts

The maps are the original arrows conjugated by the three object charts.
The native short-complex isomorphism transfers exactness and retains the
original zero-composition proof.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (S : ShortComplex C) {A B D : C}
variable (e₁ : S.X₁ ≅ A) (e₂ : S.X₂ ≅ B) (e₃ : S.X₃ ≅ D)

def transportSequence : ShortComplex C :=
  ShortComplex.mk (e₁.inv ≫ S.f ≫ e₂.hom) (e₂.inv ≫ S.g ≫ e₃.hom) (by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc S.f S.g e₃.hom, S.zero, zero_comp, comp_zero])

def transportSequenceIso : S ≅ transportSequence S e₁ e₂ e₃ :=
  ShortComplex.isoMk e₁ e₂ e₃
    (by simp only [transportSequence, Category.assoc, Iso.hom_inv_id_assoc])
    (by simp only [transportSequence, Category.assoc, Iso.hom_inv_id_assoc])

lemma transportSequence_exact (hS : S.Exact) : (transportSequence S e₁ e₂ e₃).Exact :=
  ShortComplex.exact_of_iso (transportSequenceIso S e₁ e₂ e₃) hS

end CategoryTheory.ShortComplex
