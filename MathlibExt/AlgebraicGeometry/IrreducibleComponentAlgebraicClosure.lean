/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.RingTheory.RingHom.Flat
import MathlibExt.AlgebraicGeometry.GeometricallyIrreducible
import MathlibExt.AlgebraicGeometry.GeometricallyIrreducibleDescent
import MathlibExt.AlgebraicGeometry.IrreducibleComponentsAlgebraicBaseChange

/-!
# The irreducible component through a point from the algebraic closure

* `AlgebraicGeometry.existsUnique_mem_irreducibleComponents_of_isAlgClosed_pullback`: for a scheme
  `X` over a field `k`, a point `e` and an algebraically closed algebraic extension `K/k`, if
  exactly one irreducible component `Z̄` of `X_K` meets the fibre over `e`, then exactly one
  irreducible component `Z` of `X` passes through `e`, its inverse image in `X_K` is `Z̄`, and `Z`
  is geometrically irreducible over `k`.

The projection `p : X_K ⟶ X` is flat, so generalizations lift along it, and it maps irreducible
components onto irreducible components (`image_fst_mem_irreducibleComponents_of_isAlgebraic`).
So every component of `X` through `e` is `p(Z̄)`. Applying the same to the reduced closed
subscheme on `Z`, every component of `Z_K` meets the fibre over `e`, so `p⁻¹(Z) = Z_K` lies in
`Z̄`. Then `Z_K` is irreducible, hence geometrically irreducible over `K`
(`GeometricallyIrreducible.of_irreducibleSpace_of_isAlgClosed`), and `Z` is geometrically
irreducible over `k` (`geometricallyIrreducible_iff_pullback_snd`).

Reference: the Stacks project, Groupoid Schemes, Lemma 39.7.4 (Tag 047M), the reduction to an
algebraically closed field in its proof; Varieties, Lemmas 33.8.2 (Tag 054P) and 33.8.11 (Tag 04KX).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace AlgebraicGeometry

-- A generalization of the generic point of an irreducible component lies in that component.
private theorem mem_of_specializes_genericPoint' {X : Type*} [TopologicalSpace X]
    {T : Set X} (hT : T ∈ irreducibleComponents X) {ξ y : X} (hξ : IsGenericPoint ξ T)
    (hyx : y ⤳ ξ) : y ∈ T := by
  have hsub : T ⊆ closure {y} := by
    rw [← hξ.def]
    exact hyx.closure_subset
  exact hT.2 isIrreducible_singleton.closure hsub (subset_closure rfl)

/-- **Irreducible component through a point from the algebraic closure.** Let `X` be a scheme over
a field `k`, with structure morphism `f`, let `e` be a point of `X`, let `K` be an algebraically
closed algebraic extension of `k` and `p : X_K ⟶ X` the projection from the base change. Assume
that exactly one irreducible component `Z̄` of `X_K` meets the fibre `p⁻¹(e)`. Then exactly one
irreducible component `Z` of `X` passes through `e`, `p⁻¹(Z) = Z̄`, and `Z`, with its reduced
induced closed subscheme structure, is geometrically irreducible over `k`. -/
theorem existsUnique_mem_irreducibleComponents_of_isAlgClosed_pullback {k K : Type u} [Field k]
    [Field K] [Algebra k K] [IsAlgClosed K] [Algebra.IsAlgebraic k K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (e : X)
    (h : ∃! W : Set ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))),
      W ∈ irreducibleComponents _ ∧
        ∃ x ∈ W, pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) x = e) :
    (∃! Z : Set X, Z ∈ irreducibleComponents X ∧ e ∈ Z) ∧
      ∀ (Z : Set X) (hZ : Z ∈ irreducibleComponents X) (_ : e ∈ Z)
        (W : Set ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))),
        W ∈ irreducibleComponents _ →
        (∃ x ∈ W, pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) x = e) →
        pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⁻¹' Z = W ∧
          GeometricallyIrreducible
            ((Scheme.IdealSheafData.vanishingIdeal
              ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subschemeι ≫ f) := by
  set gK := Spec.map (CommRingCat.ofHom (algebraMap k K)) with hgK
  obtain ⟨W₀, ⟨hW₀, x₀, hx₀W, hx₀⟩, huniq⟩ := h
  have : Flat gK := by
    rw [hgK, HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom,
      RingHom.flat_algebraMap_iff]
    infer_instance
  -- every component of `X` through `e` is the image of `W₀`
  have himage : ∀ Z, Z ∈ irreducibleComponents X → e ∈ Z → pullback.fst f gK '' W₀ = Z := by
    intro Z hZ heZ
    have hη := hZ.1.isGenericPoint_genericPoint_closure
    rw [(isClosed_of_mem_irreducibleComponents Z hZ).closure_eq] at hη
    obtain ⟨x', hx'x, hx'⟩ := (Flat.generalizingMap (pullback.fst f gK))
      (hx₀ ▸ hη.specializes heZ)
    obtain ⟨W, hW, hWsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      (isIrreducible_singleton (x := x')).closure
    have hWx₀ : x₀ ∈ W := hWsub (specializes_iff_mem_closure.1 hx'x)
    have hW₀W : W = W₀ := huniq W ⟨hW, x₀, hWx₀, hx₀⟩
    have hpW := image_fst_mem_irreducibleComponents_of_isAlgebraic f hW
    have hZsub : Z ⊆ pullback.fst f gK '' W := by
      rw [← hη.def]
      exact (isClosed_of_mem_irreducibleComponents _ hpW).closure_subset_iff.2
        (Set.singleton_subset_iff.2 ⟨x', hWsub (subset_closure rfl), hx'⟩)
    rw [← hW₀W]
    exact (hZ.2 hpW.1 hZsub).antisymm hZsub
  obtain ⟨Z₀, hZ₀, heZ₀⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {e}
    isIrreducible_singleton
  refine ⟨⟨Z₀, ⟨hZ₀, heZ₀ rfl⟩, fun Z ⟨hZ, heZ⟩ => (himage Z hZ heZ).symm.trans
    (himage Z₀ hZ₀ (heZ₀ rfl))⟩, fun Z hZ heZ W hW hWe => ?_⟩
  have hWW : W = W₀ := huniq W ⟨hW, hWe⟩
  rw [hWW]
  set I := Scheme.IdealSheafData.vanishingIdeal ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
  set ι := I.subschemeι
  have hι : Set.range ι = Z := I.range_subschemeι
  have : IrreducibleSpace I.subscheme := by
    have := Subtype.irreducibleSpace (hι ▸ hZ.1 : IsIrreducible (Set.range ι))
    exact ι.isClosedEmbedding.isEmbedding.toHomeomorph.symm.irreducibleSpace_iff.1 this
  -- `Z_K`, as a closed subscheme of `X_K` with underlying set `p⁻¹(Z)`
  let E := pullbackRightPullbackFstIso f gK ι
  let φ : pullback (ι ≫ f) gK ⟶ pullback f gK := E.inv ≫ pullback.snd ι (pullback.fst f gK)
  have hφp : φ ≫ pullback.fst f gK = pullback.fst (ι ≫ f) gK ≫ ι := by
    simp only [φ, Category.assoc, ← pullback.condition]
    rw [← Category.assoc, ← pullbackRightPullbackFstIso_hom_fst f gK ι, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  have hφrange : Set.range φ = pullback.fst f gK ⁻¹' Z := by
    have : Set.range φ = Set.range (pullback.snd ι (pullback.fst f gK)) := by
      simp only [φ, Scheme.Hom.comp_base, TopCat.coe_comp]
      have hs : Set.range E.inv = Set.univ := Set.range_eq_univ.2 fun x =>
        ⟨E.hom x, by rw [← Scheme.Hom.comp_apply, E.hom_inv_id]; rfl⟩
      rw [Set.range_comp, hs, Set.image_univ]
    rw [this, Scheme.Pullback.range_snd, hι]
  have hφemb : Topology.IsEmbedding φ :=
    (pullback.snd ι (pullback.fst f gK)).isClosedEmbedding.isEmbedding.comp
      E.inv.homeomorph.isEmbedding
  -- `p⁻¹(Z) ⊆ W₀`
  have hsub : pullback.fst f gK ⁻¹' Z ⊆ W₀ := by
    intro y hy
    rw [← hφrange] at hy
    obtain ⟨y', rfl⟩ := hy
    obtain ⟨C, hC, hyC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {y'}
      isIrreducible_singleton
    have hpC := image_fst_mem_irreducibleComponents_of_isAlgebraic (ι ≫ f) hC
    have huniv : pullback.fst (ι ≫ f) gK '' C = Set.univ :=
      Set.eq_univ_of_univ_subset (hpC.2 (IrreducibleSpace.isIrreducible_univ _)
        (Set.subset_univ _))
    obtain ⟨e', he'⟩ : e ∈ Set.range ι := hι ▸ heZ
    obtain ⟨c, hcC, hc⟩ := huniv.symm ▸ Set.mem_univ e' |> (Set.mem_image _ _ _).1
    obtain ⟨W, hW, hφC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      (hC.1.image φ φ.continuous.continuousOn)
    have hWe : ∃ x ∈ W, pullback.fst f gK x = e := ⟨φ c, hφC ⟨c, hcC, rfl⟩, by
      rw [← Scheme.Hom.comp_apply, hφp, Scheme.Hom.comp_apply, hc, he']⟩
    rw [← huniq W ⟨hW, hWe⟩]
    exact hφC ⟨y', hyC rfl, rfl⟩
  have hpre : pullback.fst f gK ⁻¹' Z = W₀ := by
    refine hsub.antisymm ?_
    rw [← himage Z hZ heZ]
    exact Set.subset_preimage_image _ _
  refine ⟨hpre, ?_⟩
  -- `Z_K` is irreducible, hence geometrically irreducible over `K`, and so `Z` is over `k`
  have : IrreducibleSpace ↥(pullback (ι ≫ f) gK) := by
    have h1 : IsIrreducible (Set.range φ) := by
      rw [hφrange, hpre]
      exact hW₀.1
    have := Subtype.irreducibleSpace h1
    exact hφemb.toHomeomorph.symm.irreducibleSpace_iff.1 this
  have : GeometricallyIrreducible (pullback.snd (ι ≫ f) gK) :=
    GeometricallyIrreducible.of_irreducibleSpace_of_isAlgClosed _
  exact (geometricallyIrreducible_iff_pullback_snd (k' := K) (ι ≫ f)).2 this

end AlgebraicGeometry
