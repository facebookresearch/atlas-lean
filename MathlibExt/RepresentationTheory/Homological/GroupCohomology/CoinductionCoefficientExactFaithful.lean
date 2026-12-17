/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Abelian.Exact
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CoinducedIdentityCosetSection

/-!
# **Existing subgroup coinduction is a faithful exact coefficient functor**

For every \(S\le G\), the original \(\operatorname{Coind}_S^G\) is additive and faithful.
The actual identity-coset section makes its restriction/coinduction counit epic,
so equal coinduced coefficient maps are equal before coinduction. The existing right
adjoint supplies kernels, and the existing subgroup-coinduction epimorphism theorem
supplies epis. Their native combination preserves the original homology of coefficient
complexes. No finite group or finite-index assumption is used.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits

namespace Rep

universe u
variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G)

/-- **Original subgroup coinduction preserves addition of coefficient morphisms.**
The existing pointwise map satisfies \(\operatorname{Coind}(f+g)=\operatorname{Coind}(f)+
\operatorname{Coind}(g)\).

Source: derived here. -/
instance coindFunctor_subtype_additive : (coindFunctor.{u} k S.subtype).Additive where
  map_add {A B} f g := by
    apply hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext a
    rfl

/-- **The actual subgroup coinduction coefficient functor is faithful.**
Its epic original counit and counit naturality recover every coefficient morphism.

Source: derived here. -/
instance coindFunctor_subtype_faithful : (coindFunctor.{u} k S.subtype).Faithful where
  map_injective {A B} f g h := by
    apply (cancel_epi ((resCoindAdjunction.{u} k S.subtype).counit.app A)).1
    rw [← (resCoindAdjunction.{u} k S.subtype).counit_naturality f,
      ← (resCoindAdjunction.{u} k S.subtype).counit_naturality g]
    change (resFunctor S.subtype).map ((coindFunctor.{u} k S.subtype).map f) ≫
        (resCoindAdjunction.{u} k S.subtype).counit.app B =
      (resFunctor S.subtype).map ((coindFunctor.{u} k S.subtype).map g) ≫
        (resCoindAdjunction.{u} k S.subtype).counit.app B
    rw [h]

/-- **The actual subgroup coinduction coefficient functor preserves homology.**
The original right adjoint supplies kernels and existing subgroup coinduction supplies
epimorphisms, so kernels and cokernels of coefficient maps are preserved.

Source: derived here. -/
instance coindFunctor_subtype_preservesHomology : (coindFunctor.{u} k S.subtype).PreservesHomology := by
  letI : (coindFunctor.{u} k S.subtype).IsRightAdjoint :=
    (resCoindAdjunction.{u} k S.subtype).isRightAdjoint
  letI : ∀ {A B : Rep.{u} k S} (f : A ⟶ B),
      PreservesLimit (parallelPair f 0) (coindFunctor.{u} k S.subtype) :=
    fun {_ _} f => inferInstance
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

end Rep
