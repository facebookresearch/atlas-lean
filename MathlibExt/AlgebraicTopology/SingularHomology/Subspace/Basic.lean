/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.Topology.Category.TopCat.Subspace
public import MathlibExt.AlgebraicTopology.SingularHomology.SmallChains

/-!
# Subspace chains - basic

`subspaceIncl`, mono instance, range equality `range (toSSet.map subspaceIncl) = subordinateSet`,
coefficient-generic chain iso via `Subcomplex.toRange`,
homology iso `smallChainHomologyIsoSubspace` and its naturality
`smallChainHomologyIsoSubspace_naturality_inclusion`.
-/

@[expose] public section

open CategoryTheory Limits Opposite Simplicial

namespace AlgebraicTopology

universe w v u

section SubspaceGeneral

variable {X : TopCat.{w}} (S : Set X)

lemma toSSetObjEquiv_map_naturality {Y : TopCat.{w}} (f : Y ⟶ X) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj Y).obj n) :
    (X.toSSetObjEquiv n) ((TopCat.toSSet.map f).app n σ)
      = (ConcreteCategory.hom f).comp ((Y.toSSetObjEquiv n) σ) := rfl

/-- The `TopCat.toSSet.map (subspaceIncl)` is mono. -/
instance mono_toSSet_map_subspaceIncl :
    Mono (TopCat.toSSet.map (subspaceIncl S)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro g1 g2 h_eq
  have h1 := toSSetObjEquiv_map_naturality (Y := TopCat.of S) (subspaceIncl S) n g1
  have h2 := toSSetObjEquiv_map_naturality (Y := TopCat.of S) (subspaceIncl S) n g2
  have h_comp :
      (ConcreteCategory.hom (subspaceIncl S)).comp ((TopCat.of S).toSSetObjEquiv n g1)
        = (ConcreteCategory.hom (subspaceIncl S)).comp ((TopCat.of S).toSSetObjEquiv n g2) := by
    calc (ConcreteCategory.hom (subspaceIncl S)).comp ((TopCat.of S).toSSetObjEquiv n g1)
        = (X.toSSetObjEquiv n) ((TopCat.toSSet.map (subspaceIncl S)).app n g1) := h1.symm
      _ = (X.toSSetObjEquiv n) ((TopCat.toSSet.map (subspaceIncl S)).app n g2) := by rw [h_eq]
      _ = (ConcreteCategory.hom (subspaceIncl S)).comp ((TopCat.of S).toSSetObjEquiv n g2) := h2
  have h_inj : Function.Injective (ConcreteCategory.hom (subspaceIncl S)) := by
    rw [← TopCat.mono_iff_injective]
    infer_instance
  have h_cont :
      (TopCat.of S).toSSetObjEquiv n g1 = (TopCat.of S).toSSetObjEquiv n g2 := by
    ext z : 1
    have h_at : (ConcreteCategory.hom (subspaceIncl S)) (((TopCat.of S).toSSetObjEquiv n g1) z)
        = (ConcreteCategory.hom (subspaceIncl S)) (((TopCat.of S).toSSetObjEquiv n g2) z) := by
      have := DFunLike.congr_fun h_comp z
      simpa only [ContinuousMap.comp_apply] using this
    exact h_inj h_at
  exact (TopCat.toSSetObjEquiv (X := TopCat.of S) n).injective h_cont

/-- The SSet range of the subspace inclusion is exactly the subordinate set. -/
lemma range_subspaceIncl_eq_subordinateSet :
    SSet.Subcomplex.range (TopCat.toSSet.map (subspaceIncl S)) = subordinateSet (X := X) S := by
  ext n σ
  simp only [SSet.Subcomplex.range, Subfunctor.range_obj]
  constructor
  · rintro ⟨g, rfl⟩
    simp only [subordinateSet, Set.mem_ofPred_eq]
    intro y hy
    obtain ⟨z, rfl⟩ := hy
    have h_nat := toSSetObjEquiv_map_naturality (Y := TopCat.of S) (subspaceIncl S) n g
    have h_eq : (X.toSSetObjEquiv n) ((TopCat.toSSet.map (subspaceIncl S)).app n g) z
        = (ConcreteCategory.hom (subspaceIncl S)) (((TopCat.of S).toSSetObjEquiv n) g z) := by
      have := DFunLike.congr_fun h_nat z
      simpa only [ContinuousMap.comp_apply] using this
    rw [h_eq]
    exact (((TopCat.of S).toSSetObjEquiv n) g z).2
  · intro h_sub
    have hmem : ∀ z, (X.toSSetObjEquiv n σ) z ∈ S := by
      intro z
      have : σ ∈ (subordinateSet (X := X) S).obj n := h_sub
      simp only [subordinateSet, Set.mem_ofPred_eq] at this
      exact this ⟨z, rfl⟩
    let τ : C(Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), X) := X.toSSetObjEquiv n σ
    have h_cont : Continuous (Set.codRestrict τ S hmem) :=
      Continuous.subtype_mk τ.continuous hmem
    let τS : C(Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), TopCat.of S) :=
      ⟨Set.codRestrict τ S hmem, h_cont⟩
    refine ⟨(TopCat.of S).toSSetObjEquiv n |>.symm τS, ?_⟩
    apply (X.toSSetObjEquiv n).injective
    rw [toSSetObjEquiv_map_naturality]
    ext z
    rfl

end SubspaceGeneral

section SubspaceChainIso

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
variable (S : Set X) (R : C)

/-- The canonical chain isomorphism between singular chains of the subspace `S`
and its one-member small-chain complex, via the `Subcomplex.toRange` equivalence.
This is the generic, coefficient-polymorphic comparison. -/
noncomputable def subspaceChainIsoSubcomplex :
    ((singularChainComplexFunctor C).obj R).obj (TopCat.of S) ≅
      smallChainComplex (C := C) R (fun _ : Unit => S) := by
  let f : (TopCat.toSSet.obj (TopCat.of S)) ⟶ (TopCat.toSSet.obj X) :=
    TopCat.toSSet.map (subspaceIncl S)
  have h_range : SSet.Subcomplex.range f = subordinateSet (X := X) S :=
    range_subspaceIncl_eq_subordinateSet S
  have h_cover : subordinateCover (fun _ : Unit => S) = subordinateSet (X := X) S :=
    subordinateCover_singleton S
  haveI : Mono f := mono_toSSet_map_subspaceIncl S
  haveI : IsIso (SSet.Subcomplex.toRange f) := inferInstance
  let iso1 : (TopCat.toSSet.obj (TopCat.of S)) ≅ (SSet.Subcomplex.range f : SSet) :=
    asIso (SSet.Subcomplex.toRange f)
  let iso2 : (SSet.Subcomplex.range f : SSet) ≅ (subordinateSet (X := X) S : SSet) :=
    SSet.Subcomplex.eqToIso h_range
  let iso3 : (subordinateSet (X := X) S : SSet) ≅ (subordinateCover (fun _ : Unit => S) : SSet) :=
    SSet.Subcomplex.eqToIso h_cover.symm
  let iso_SSet : (TopCat.toSSet.obj (TopCat.of S)) ≅
      (subordinateCover (fun _ : Unit => S) : SSet) :=
    iso1 ≪≫ iso2 ≪≫ iso3
  exact (SSet.chainComplexFunctor C).obj R |>.mapIso iso_SSet

@[reassoc]
lemma subspaceChainIsoSubcomplex_hom_comp_smallChainInclusion :
    (subspaceChainIsoSubcomplex (C := C) S R).hom ≫
        smallChainInclusion (C := C) R (fun _ : Unit ↦ S) =
      ((singularChainComplexFunctor C).obj R).map (subspaceIncl S) := by
  change ((SSet.chainComplexFunctor C).obj R).map _ ≫
      ((SSet.chainComplexFunctor C).obj R).map _ =
    ((SSet.chainComplexFunctor C).obj R).map _
  rw [← Functor.map_comp]
  congr 1

/-- Let `f : X ⟶ Y`, let `k : S ⟶ T` be a map of subspaces with
`k ≫ subspaceIncl T = subspaceIncl S ≫ f`, and let `g` be a map of one-member small-chain
complexes that commutes with the inclusions and the singular chain map of `f`. Then `g` and the
singular chain map of `k` commute with the subspace isomorphisms `subspaceChainIsoSubcomplex`. -/
private lemma subspaceChainIsoSubcomplex_hom_comp_eq {Y : TopCat.{w}} {T : Set Y} (f : X ⟶ Y)
    (k : TopCat.of S ⟶ TopCat.of T)
    (g : smallChainComplex (C := C) R (fun _ : Unit => S) ⟶ smallChainComplex R (fun _ : Unit => T))
    (hg : g ≫ smallChainInclusion R (fun _ : Unit => T) =
      smallChainInclusion R (fun _ : Unit => S) ≫ singularChainMap R f)
    (hk : k ≫ subspaceIncl T = subspaceIncl S ≫ f) :
    (subspaceChainIsoSubcomplex S R).hom ≫ g =
      ((singularChainComplexFunctor C).obj R).map k ≫ (subspaceChainIsoSubcomplex T R).hom := by
  rw [← cancel_mono (smallChainInclusion R (fun _ : Unit => T)), Category.assoc, hg,
    subspaceChainIsoSubcomplex_hom_comp_smallChainInclusion_assoc, Category.assoc,
    subspaceChainIsoSubcomplex_hom_comp_smallChainInclusion]
  change singularChainMap R (subspaceIncl S) ≫ singularChainMap R f =
    singularChainMap R k ≫ singularChainMap R (subspaceIncl T)
  simp only [singularChainMap, ← Functor.map_comp, hk]

end SubspaceChainIso

section SubspaceChainIsoNaturality

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
variable {S T : Set X} (hST : S ⊆ T) (R : C)

/-- Naturality of the primary subspace-chain isomorphism with respect to
subset inclusion.

For `S ⊆ T`, the square formed by the singular-chain map of
`subspaceInclOfSubset`, the two subspace isomorphisms `subspaceChainIsoSubcomplex`,
and the primary refinement `smallChainMapOfLE` commutes.

The proof is purely categorical: both composites agree after post-composing
with the mono `smallChainInclusion T`, using the inclusion triangle
`subspaceChainIsoSubcomplex_hom_comp_smallChainInclusion`,
the refinement identity `smallChainMapOfLE_comp_inclusion`,
functoriality of singular chains, and the TopCat equality
`subspaceInclOfSubset_comp`. -/
theorem subspaceChainIsoSubcomplex_naturality_inclusion :
    (subspaceChainIsoSubcomplex (C := C) S R).hom ≫
      smallChainMapOfLE (C := C) R (fun _ : Unit => S) (fun _ : Unit => T)
        (by
          rw [subordinateCover_singleton, subordinateCover_singleton]
          exact subordinateSet_mono hST) =
    ((singularChainComplexFunctor C).obj R).map (subspaceInclOfSubset hST) ≫
      (subspaceChainIsoSubcomplex (C := C) T R).hom := by
  refine subspaceChainIsoSubcomplex_hom_comp_eq S R (𝟙 X) (subspaceInclOfSubset hST) _ ?_ ?_
  · simp [smallChainMapOfLE_comp_inclusion, singularChainMap]
  · rw [subspaceInclOfSubset_comp, Category.comp_id]

end SubspaceChainIsoNaturality

section SubspaceChainIsoNaturalityCross

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
variable {X Y : TopCat.{w}} {S : Set X} {T : Set Y}

theorem subspaceChainIsoSubcomplex_naturality
    (f : X ⟶ Y) (h : Set.MapsTo f S T) (R : C) :
    (subspaceChainIsoSubcomplex S R).hom ≫
        smallChainMapOfMapsTo R f (fun _ : Unit => S) (fun _ : Unit => T)
          (fun _ => ⟨(), h⟩) =
      ((singularChainComplexFunctor C).obj R).map (subspaceMap f h) ≫
        (subspaceChainIsoSubcomplex T R).hom :=
  subspaceChainIsoSubcomplex_hom_comp_eq S R f (subspaceMap f h) _
    (smallChainMapOfMapsTo_comp_inclusion R f (fun _ : Unit => S) (fun _ : Unit => T)
      (fun _ => ⟨(), h⟩))
    (subspaceMap_comp_subspaceIncl f h)

/-- After entering singular chains through the inverse subspace comparison,
the ambient path agrees with mapping through the target subspace and then
including it. -/
theorem subspaceChainIsoSubcomplex_inv_comp_ambient_naturality
    (f : X ⟶ Y) (h : Set.MapsTo f S T) (R : C) :
    ((subspaceChainIsoSubcomplex (C := C) S R).inv ≫
        singularChainMap R (subspaceIncl S)) ≫
      singularChainMap R f =
    ((subspaceChainIsoSubcomplex (C := C) S R).inv ≫
        singularChainMap R (subspaceMap f h)) ≫
      singularChainMap R (subspaceIncl T) := by
  let F := (SSet.chainComplexFunctor C).obj R
  let eS := subspaceChainIsoSubcomplex (C := C) S R
  let eS_inv : smallChainComplex R (fun _ : Unit => S) ⟶
      F.obj (TopCat.toSSet.obj (TopCat.of S)) := by
    change smallChainComplex R (fun _ : Unit => S) ⟶
      F.obj (TopCat.toSSet.obj (TopCat.of S))
    exact eS.inv
  change (eS_inv ≫ F.map (TopCat.toSSet.map (subspaceIncl S))) ≫
      F.map (TopCat.toSSet.map f) =
    (eS_inv ≫ F.map (TopCat.toSSet.map (subspaceMap f h))) ≫
      F.map (TopCat.toSSet.map (subspaceIncl T))
  calc
    (eS_inv ≫ F.map (TopCat.toSSet.map (subspaceIncl S))) ≫
          F.map (TopCat.toSSet.map f) =
        eS_inv ≫ F.map
          (TopCat.toSSet.map (subspaceIncl S) ≫ TopCat.toSSet.map f) := by
      rw [Category.assoc, ← F.map_comp]
    _ = eS_inv ≫ F.map
        (TopCat.toSSet.map (subspaceMap f h) ≫
          TopCat.toSSet.map (subspaceIncl T)) := by
      rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp,
        subspaceMap_comp_subspaceIncl]
    _ = (eS_inv ≫ F.map (TopCat.toSSet.map (subspaceMap f h))) ≫
        F.map (TopCat.toSSet.map (subspaceIncl T)) := by
      rw [F.map_comp, ← Category.assoc]

end SubspaceChainIsoNaturalityCross

section SubspaceHomologyIso

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
variable (S : Set X) (R : C) (n : ℕ)

/-- Homology iso between the one-member small-chain complex of `S` and
the singular homology of `TopCat.of S`. -/
noncomputable def smallChainHomologyIsoSubspace :
    (smallChainComplex (C := C) R (fun _ : Unit => S)).homology n ≅
      ((singularHomologyFunctor C n).obj R).obj (TopCat.of S) :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.down Nat) n).mapIso
    (subspaceChainIsoSubcomplex (C := C) S R).symm

@[simp]
lemma smallChainHomologyIsoSubspace_hom :
    (smallChainHomologyIsoSubspace (C := C) S R n).hom =
      HomologicalComplex.homologyMap (subspaceChainIsoSubcomplex (C := C) S R).inv n := rfl

@[simp]
lemma smallChainHomologyIsoSubspace_inv :
    (smallChainHomologyIsoSubspace (C := C) S R n).inv =
      HomologicalComplex.homologyMap (subspaceChainIsoSubcomplex (C := C) S R).hom n := rfl

end SubspaceHomologyIso

section SubspaceHomologyIsoNaturality

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
variable {S T : Set X} (hST : S ⊆ T) (R : C) (n : ℕ)

/-- Naturality of `smallChainHomologyIsoSubspace` with respect to subset inclusion. -/
theorem smallChainHomologyIsoSubspace_naturality_inclusion :
    HomologicalComplex.homologyMap
        (smallChainMapOfLE (C := C) R (fun _ : Unit => S) (fun _ : Unit => T)
          (by
            rw [subordinateCover_singleton, subordinateCover_singleton]
            exact subordinateSet_mono hST)) n ≫
      (smallChainHomologyIsoSubspace (C := C) T R n).hom =
    (smallChainHomologyIsoSubspace (C := C) S R n).hom ≫
      ((singularHomologyFunctor C n).obj R).map (subspaceInclOfSubset hST) :=
  ((HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n).map_commSq
    (CommSq.vert_inv (g := subspaceChainIsoSubcomplex (C := C) S R)
      (h := subspaceChainIsoSubcomplex (C := C) T R)
      ⟨(subspaceChainIsoSubcomplex_naturality_inclusion (C := C) hST R).symm⟩)).w

end SubspaceHomologyIsoNaturality

section SubspaceHomologyIsoNaturalityCross

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
variable {X Y : TopCat.{w}} {S : Set X} {T : Set Y}

theorem smallChainHomologyIsoSubspace_naturality
    (f : X ⟶ Y) (h : Set.MapsTo f S T) (R : C) (n : ℕ) :
    HomologicalComplex.homologyMap
        (smallChainMapOfMapsTo R f (fun _ : Unit => S) (fun _ : Unit => T)
          (fun _ => ⟨(), h⟩)) n ≫
      (smallChainHomologyIsoSubspace T R n).hom =
    (smallChainHomologyIsoSubspace S R n).hom ≫
      ((singularHomologyFunctor C n).obj R).map (subspaceMap f h) :=
  ((HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n).map_commSq
    (CommSq.vert_inv (g := subspaceChainIsoSubcomplex (C := C) S R)
      (h := subspaceChainIsoSubcomplex (C := C) T R)
      ⟨(subspaceChainIsoSubcomplex_naturality (C := C) f h R).symm⟩)).w

end SubspaceHomologyIsoNaturalityCross

end AlgebraicTopology
