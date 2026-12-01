/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectFreeMonadComparison

/-!
# Monadicity of fixed-label simplicial categories

For `O : Type u`, the category of simplicial categories labelled by `O` is equivalent to the algebra
category of the free-path monad on `O × O`-indexed simplicial sets. The Hom-family functor is
monadic: comparison evaluates paths, and realization reconstructs identities and composition from
the algebra action.

## References

Clemens Berger and Ieke Moerdijk, *On the homotopy theory of enriched categories*, Section 3.3(e) of
arXiv:1201.2134v3, https://arxiv.org/abs/1201.2134v3, for the fixed-object free/forgetful
construction and graph-monoid interpretation.
-/

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.FixedObjectFree

variable {O : Type u}

/--
For a path-monad algebra `A` and labels `x y : O`, the Hom map of `actionMap A` is the algebra
action `action A x y`.
-/
theorem homMap_actionMap (A : (pathMonad O).Algebra) (x y : O) :
    homMap (actionMap A) x y = action A x y := homMap_ofHomMaps _ _ _ x y

/--
For a path-monad algebra `A`, comparison of its realized enrichment is isomorphic to `A`, with
identity underlying Hom-family maps.
-/
def algebraIso (A : (pathMonad O).Algebra) : comparison.obj (ofAlgebra A) ≅ A :=
  Monad.Algebra.isoMk (Iso.refl A.A) (by
    erw [Functor.map_id, Category.id_comp, Category.comp_id]
    funext p
    change action A p.1 p.2 = homMap (evaluate (ofAlgebra A)) p.1 p.2
    exact (homMap_actionMap A p.1 p.2).symm.trans
      (congrArg (fun f => homMap f p.1 p.2) (evaluate_ofAlgebra A).symm))

/--
For a path-monad algebra `A`, the forward map of `algebraIso A` is the identity of its underlying
Hom family.
-/
theorem algebraIso_hom_f (A : (pathMonad O).Algebra) :
    (algebraIso A).hom.f = 𝟙 A.A := rfl

/--
For a path-monad algebra `A`, the inverse map of `algebraIso A` is the identity of its underlying
Hom family.
-/
theorem algebraIso_inv_f (A : (pathMonad O).Algebra) :
    (algebraIso A).inv.f = 𝟙 A.A := rfl

/--
The natural isomorphism from the identity algebra functor to realization followed by comparison,
with identity Hom-family components.
-/
def algebraNatIso : 𝟭 ((pathMonad O).Algebra) ≅ realization ⋙ comparison :=
  NatIso.ofComponents (fun A => (algebraIso A).symm) (by
    intro A B f
    apply Monad.Algebra.Hom.ext
    funext p
    change f.f p = homMap (algebraMap f) p.1 p.2
    exact (homMap_algebraMap f p.1 p.2).symm)

/--
The natural isomorphism from comparison followed by realization to the identity functor on
`FixedObjects O`, with identity enriched Hom maps.
-/
def originalNatIso : comparison ⋙ realization ≅ 𝟭 (FixedObjects O) :=
  NatIso.ofComponents originalIso (by
    intro C D f
    apply homMaps_ext
    intro x y
    erw [homMap_comp])

/--
For `O : Type u`, the equivalence from path-monad algebras on Hom families to simplicial categories
labelled by `O`.
-/
def equivalence : (pathMonad O).Algebra ≌ FixedObjects O where
  functor := realization
  inverse := comparison
  unitIso := algebraNatIso
  counitIso := originalNatIso
  functor_unitIso_comp A := by
    apply homMaps_ext
    intro x y
    change homMap (algebraMap (algebraIso A).inv ≫ originalMap (ofAlgebra A)) x y =
      homMap (𝟙 (ofAlgebra A)) x y
    erw [homMap_comp, homMap_algebraMap, algebraIso_inv_f]

/--
For `O : Type u`, the comparison functor from fixed-label simplicial categories to path-monad
algebras is an equivalence.
-/
theorem comparison_isEquivalence : (comparison (O := O)).IsEquivalence :=
  (equivalence (O := O)).isEquivalence_inverse

/--
For `O : Type u`, the Hom-family functor from `FixedObjects O` to `O × O`-indexed simplicial sets is
a monadic right adjoint.
-/
@[instance_reducible]
def underlyingMonadic : MonadicRightAdjoint (underlyingFunctor (O := O)) where
  L := freeFunctor
  adj := adjunction
  eqv := comparison_isEquivalence

end CategoryTheory.SimplicialEnrichment.FixedObjects.FixedObjectFree
