/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentMaximumNerveOperators

/-!
# Endpoint transport under right-join path maps

Endpoint equalities induce transport functors between path posets, whose nerve maps are equality
transports. For a simplex operator θ extended by a final vertex, transporting the direct-image
endpoints gives the last-interval image functor used by the front-maximum construction.
-/

noncomputable section
universe u
open CategoryTheory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.PathEndpointTransport
open PathLastMaximum PathMaximumOperators MaximumNerveOperators
variable {n m : ℕ}

/-- Transport an interval path poset along equalities of its source and target endpoints. -/
def retarget {J : Type u} [LinearOrder J] {a a' b b' : J} (ha : a = a') (hb : b = b') :
    SimplicialThickening.Path a b ⥤ SimplicialThickening.Path a' b' where
  obj p := ⟨p.I, ha ▸ p.left, hb ▸ p.right, fun k hk => ha ▸ p.left_le k hk,
    fun k hk => hb ▸ p.le_right k hk⟩
  map f := ⟨homOfLE f.hom.down.down⟩

/-- The nerve map of endpoint transport is the equality-induced Hom map of the two path nerves. -/
theorem nerve_retarget {J : Type u} [LinearOrder J] {a a' b b' : J} (ha : a = a') (hb : b = b') :
    nerveMap (retarget ha hb) =
      eqToHom (congrArg₂ (fun a b : J => nerve (SimplicialThickening.Path a b)) ha hb) := by
  subst a'
  subst b'
  apply SSet.hom_ext
  intro q
  apply ConcreteCategory.hom_ext
  intro p
  refine Functor.ext (fun _ => rfl) ?_
  intro i j f
  apply InducedCategory.Hom.ext
  exact Subsingleton.elim _ _

/-- The right-join path direct-image functor followed by endpoint transport equals the last-interval
image functor.
-/
theorem imageFunctor_eq (θ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)) :
    SimplicialThickening.functorMap (extension θ).toOrderHom.uliftMap
        (.mk (ULift.up.{u} i.castSucc)) (.mk (ULift.up.{u} (Fin.last (n + 1)))) ⋙
      retarget (lifted_front θ i) (lifted_last θ) = imageFunctor θ i := by
  refine Functor.ext (fun p => rfl) ?_
  intro p q f
  apply InducedCategory.Hom.ext
  exact Subsingleton.elim _ _

/-- The right-join enriched Hom map after endpoint transport is the nerve map of the last-interval
image functor.
-/
theorem image_nerve (θ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)) :
    (SimplicialEnrichment.coherentSimplexMap (extension θ)).map
        (.mk (ULift.up.{u} i.castSucc)) (.mk (ULift.up.{u} (Fin.last (n + 1)))) ≫
      eqToHom (congrArg₂ (fun a b : ULift.{u} (Fin (m + 2)) =>
        nerve (SimplicialThickening.Path a b))
        (lifted_front θ i) (lifted_last θ)) = nerveMap (imageFunctor θ i) := by
  let F := SimplicialThickening.functorMap (extension θ).toOrderHom.uliftMap
    (SimplicialThickening.mk (ULift.up.{u} i.castSucc))
    (SimplicialThickening.mk (ULift.up.{u} (Fin.last (n + 1))))
  have hR := nerve_retarget (lifted_front θ i) (lifted_last θ)
  have h := imageFunctor_eq.{u} θ i
  have hN : nerveMap F ≫ nerveMap (retarget (lifted_front θ i) (lifted_last θ)) =
    nerveMap (imageFunctor θ i) :=
    congrArg (fun F => nerveMap F) h
  change nerveMap F ≫ _ = _
  exact (congrArg (fun g => nerveMap F ≫ g) hR.symm).trans hN

end CategoryTheory.CoherentRealization.PathEndpointTransport
