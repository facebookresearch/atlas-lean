/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Monoidal
public import MathlibExt.CategoryTheory.DGSource.CochainBifunctor
public import MathlibExt.CategoryTheory.DGSource.CochainTensorSummands

/-!
# Functoriality and additivity of tensor maps of complexes

Let C be preadditive and monoidal with tensor product additive in both variables, and let c be a
complex shape on an additive monoid with tensor signs. When the relevant tensor complexes exist,
tensoring complex maps distributes over finite sums in either factor.
The identity and composition laws are `mapBifunctorMap_id` and `mapBifunctorMap_comp` in
`CochainBifunctor`. The zero-factor laws `tensorHom_zero` and `zero_tensorHom` are in
`CochainTensorSummands`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [(curriedTensor C).Additive]
  [∀ Z : C, ((curriedTensor C).obj Z).Additive]

variable {I : Type*} [DecidableEq I] [AddMonoid I]
  {c : ComplexShape I} [c.TensorSigns]

/-- Let C be a preadditive monoidal category with tensor product additive in each variable, I an
additive monoid with decidable equality, and c a complex shape on I equipped with tensor signs.
Let K₁, L₁, K₂, L₂ be complexes of shape c in C such that the tensor complexes K₁ ⊗ K₂ and
L₁ ⊗ L₂ exist (`HasTensor K₁ K₂` and `HasTensor L₁ L₂`). For a fixed complex map
f : K₁ → L₁, the map g ↦ tensorHom(f,g) from complex maps K₂ → L₂ to maps K₁ ⊗ K₂ → L₁ ⊗ L₂,
bundled as an additive group homomorphism. -/
private def tensorHomRightAddHom
    {K₁ L₁ K₂ L₂ : HomologicalComplex C c}
    [HasTensor K₁ K₂] [HasTensor L₁ L₂] (f : K₁ ⟶ L₁) :
    (K₂ ⟶ L₂) →+ (tensorObj K₁ K₂ ⟶ tensorObj L₁ L₂) :=
  AddMonoidHom.mk' (fun g => tensorHom f g) fun g g' => by
    ext n : 1
    apply mapBifunctor.hom_ext
    intro p q h
    simp only [Preadditive.comp_add, Preadditive.add_comp, ι_mapBifunctorMap, add_f_apply,
      Functor.map_add]

/-- Let C be a preadditive monoidal category with tensor product additive in each variable, I an
additive monoid with decidable equality, and c a complex shape on I equipped with tensor signs.
Let f : K₁ → L₁ and g_j : K₂ → L₂ be complex maps, with source and target tensor complexes
defined, and let s be a finite subset of an arbitrary index type J. Then tensorHom(f,∑_{j∈s}g_j)
= ∑_{j∈s}tensorHom(f,g_j). -/
theorem tensorHom_sum
    {K₁ L₁ K₂ L₂ : HomologicalComplex C c}
    [HasTensor K₁ K₂] [HasTensor L₁ L₂]
    (f : K₁ ⟶ L₁) {J : Type*} (s : Finset J)
    (g : J → (K₂ ⟶ L₂)) :
    tensorHom f (∑ j ∈ s, g j) =
      ∑ j ∈ s, tensorHom f (g j) :=
  map_sum (tensorHomRightAddHom f) g s

/-- Let C be a preadditive monoidal category with tensor product additive in each variable, I an
additive monoid with decidable equality, and c a complex shape on I equipped with tensor signs.
Let K₁, L₁, K₂, L₂ be complexes of shape c in C such that the tensor complexes K₁ ⊗ K₂ and
L₁ ⊗ L₂ exist (`HasTensor K₁ K₂` and `HasTensor L₁ L₂`). For a fixed complex map
g : K₂ → L₂, the map f ↦ tensorHom(f,g) from complex maps K₁ → L₁ to maps K₁ ⊗ K₂ → L₁ ⊗ L₂,
bundled as an additive group homomorphism. -/
private def tensorHomLeftAddHom
    {K₁ L₁ K₂ L₂ : HomologicalComplex C c}
    [HasTensor K₁ K₂] [HasTensor L₁ L₂] (g : K₂ ⟶ L₂) :
    (K₁ ⟶ L₁) →+ (tensorObj K₁ K₂ ⟶ tensorObj L₁ L₂) :=
  AddMonoidHom.mk' (fun f => tensorHom f g) fun f f' => by
    ext n : 1
    apply mapBifunctor.hom_ext
    intro p q h
    simp only [Preadditive.comp_add, Preadditive.add_comp, ι_mapBifunctorMap, add_f_apply,
      Functor.map_add, NatTrans.app_add]

/-- Let C be a preadditive monoidal category with tensor product additive in each variable, I an
additive monoid with decidable equality, and c a complex shape on I equipped with tensor signs.
Let f_j : K₁ → L₁ and g : K₂ → L₂ be complex maps, with source and target tensor complexes
defined, and s a finite subset of an arbitrary index type J. Then tensorHom(∑_{j∈s}f_j,g) =
∑_{j∈s}tensorHom(f_j,g). -/
theorem sum_tensorHom
    {K₁ L₁ K₂ L₂ : HomologicalComplex C c}
    [HasTensor K₁ K₂] [HasTensor L₁ L₂]
    {J : Type*} (s : Finset J)
    (f : J → (K₁ ⟶ L₁)) (g : K₂ ⟶ L₂) :
    tensorHom (∑ j ∈ s, f j) g =
      ∑ j ∈ s, tensorHom (f j) g :=
  map_sum (tensorHomLeftAddHom g) f s

end HomologicalComplex
