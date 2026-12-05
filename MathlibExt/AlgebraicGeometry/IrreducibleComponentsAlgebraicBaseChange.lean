/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.RingHom.Flat

/-!
# Irreducible components under algebraic base field extensions

* `AlgebraicGeometry.image_fst_mem_irreducibleComponents_of_isAlgebraic`: for an algebraic field
  extension `K/k` and a scheme `X` over `k`, the projection `X_K ⟶ X` maps irreducible components
  of `X_K` onto irreducible components of `X`.

The projection is flat and integral, as a base change of `Spec K ⟶ Spec k`. Flatness lifts a
generalization of the image of the generic point of a component, and integrality makes the image
of the component closed.

Reference: the Stacks project, Varieties, Lemma 33.8.11 (Tag 04KX), which treats every field
extension, by the argument given here in the algebraic case.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace AlgebraicGeometry

-- A generalization of the generic point of an irreducible component lies in that component.
private theorem mem_of_specializes_genericPoint {X : Type*} [TopologicalSpace X]
    {T : Set X} (hT : T ∈ irreducibleComponents X) {ξ y : X} (hξ : IsGenericPoint ξ T)
    (hyx : y ⤳ ξ) : y ∈ T := by
  have hsub : T ⊆ closure {y} := by
    rw [← hξ.def]
    exact hyx.closure_subset
  have := hT.2 isIrreducible_singleton.closure hsub
  exact this (subset_closure rfl)

/-- **Irreducible components under algebraic base field extensions.** Let `K/k` be an algebraic
field extension and `X` a scheme over `k`, with structure morphism `f`. Then the projection
`X_K ⟶ X` from the base change `X_K = X ×_k Spec K` maps every irreducible component of `X_K` onto
an irreducible component of `X`. -/
theorem image_fst_mem_irreducibleComponents_of_isAlgebraic {k K : Type u} [Field k] [Field K]
    [Algebra k K] [Algebra.IsAlgebraic k K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    {T : Set ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))}
    (hT : T ∈ irreducibleComponents ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :
    pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) '' T ∈
      irreducibleComponents X := by
  have : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    rw [IsIntegralHom.SpecMap_iff, CommRingCat.hom_ofHom]
    exact (Algebra.IsAlgebraic.isIntegral (K := k) (A := K)).isIntegral
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom,
      RingHom.flat_algebraMap_iff]
    infer_instance
  generalize hp : pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) = p
  have hpf : Flat p := hp ▸ inferInstance
  have hpc : UniversallyClosed p := hp ▸ inferInstance
  have hTc : IsClosed T := isClosed_of_mem_irreducibleComponents T hT
  have himc : IsClosed (p '' T) := p.isClosedMap T hTc
  refine ⟨hT.1.image p p.continuous.continuousOn, fun W hW hle => ?_⟩
  -- the generic point of the closure of `W`
  have hη := hW.isGenericPoint_genericPoint_closure
  have hξ := hT.1.isGenericPoint_genericPoint_closure
  rw [hTc.closure_eq] at hξ
  set ξ := hT.1.genericPoint
  have hξT : ξ ∈ T := hξ.mem
  have hpξ : p ξ ∈ closure W := subset_closure (hle ⟨ξ, hξT, rfl⟩)
  obtain ⟨ξ', hξ'ξ, hξ'⟩ := (Flat.generalizingMap p) (hη.specializes hpξ)
  have hξ'T : ξ' ∈ T := mem_of_specializes_genericPoint hT hξ hξ'ξ
  have : closure W ⊆ p '' T := by
    rw [← hη.def]
    exact himc.closure_subset_iff.2 (Set.singleton_subset_iff.2 ⟨ξ', hξ'T, hξ'⟩)
  exact subset_closure.trans this

end AlgebraicGeometry
