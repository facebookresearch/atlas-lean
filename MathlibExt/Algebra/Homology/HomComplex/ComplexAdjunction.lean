/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.Adjunction

/-!
# Complex adjunctions and transposed null-homotopies

An additive adjunction gives an adjunction on integer-indexed cochain
complexes. Its maps are the original adjunction maps in every component.
The degree-minus-one cochain transposition sends a supplied null-homotopy
to a null-homotopy of the adjoint map, in both directions. The complexes
are arbitrary and neither functor is assumed exact.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CochainComplex CochainComplex.HomComplex

universe u₁ u₂ v₁ v₂

namespace CochainComplex.HomComplex

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  (adj : F ⊣ G) {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}

/-- The homogeneous degree-zero transposition is the adjunction on complex morphisms. -/
def complexHomAdjointEquiv :
    (((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶ L) ≃+
      (K ⟶ (G.mapHomologicalComplex (.up ℤ)).obj L) :=
  (Cocycle.equivHom _ _).trans
    ((Cocycle.adjointEquiv adj 0).trans (Cocycle.equivHom _ _).symm)

private theorem complexHomAdjointEquiv_f
    (f : ((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶ L) (i : ℤ) :
    (complexHomAdjointEquiv adj f).f i = adj.homEquiv (K.X i) (L.X i) (f.f i) := by
  change (Cochain.adjointEquiv adj 0 (Cochain.ofHom f)).v i i (add_zero i) = _
  rw [Cochain.adjointEquiv_v, Cochain.ofHom_v]

private theorem complexHomAdjointEquiv_symm_f
    (f : K ⟶ (G.mapHomologicalComplex (.up ℤ)).obj L) (i : ℤ) :
    ((complexHomAdjointEquiv adj).symm f).f i =
      (adj.homEquiv (K.X i) (L.X i)).symm (f.f i) := by
  change (adj.homEquiv (K.X i) (L.X i)).symm
    ((Cochain.ofHom f).v i i (add_zero i)) = _
  rw [Cochain.ofHom_v]

/-- Applying additive adjoints degreewise gives the adjunction on arbitrary cochain complexes. -/
def complexAdjunction : F.mapHomologicalComplex (.up ℤ) ⊣ G.mapHomologicalComplex (.up ℤ) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun K L => (complexHomAdjointEquiv (K := K) (L := L) adj).toEquiv
    homEquiv_naturality_left_symm := by
      intro K' K L f g
      apply HomologicalComplex.Hom.ext
      intro i
      rw [complexHomAdjointEquiv_symm_f, HomologicalComplex.comp_f,
        HomologicalComplex.comp_f, complexHomAdjointEquiv_symm_f]
      change (adj.homEquiv (K'.X i) (L.X i)).symm (f.f i ≫ g.f i) =
        F.map (f.f i) ≫ (adj.homEquiv (K.X i) (L.X i)).symm (g.f i)
      exact adj.homEquiv_naturality_left_symm _ _
    homEquiv_naturality_right := by
      intro K L L' f g
      apply HomologicalComplex.Hom.ext
      intro i
      rw [complexHomAdjointEquiv_f, HomologicalComplex.comp_f,
        HomologicalComplex.comp_f, complexHomAdjointEquiv_f]
      change adj.homEquiv (K.X i) (L'.X i) (f.f i ≫ g.f i) =
        adj.homEquiv (K.X i) (L.X i) (f.f i) ≫ G.map (g.f i)
      exact adj.homEquiv_naturality_right _ _ }

private theorem ofHom_adjoint
    (f : ((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶ L) :
    Cochain.ofHom (complexHomAdjointEquiv adj f) = Cochain.adjointEquiv adj 0 (Cochain.ofHom f) :=
  Cocycle.cochain_ofHom_homOf_eq_coe _

private theorem ofHom_unadjoint
    (f : K ⟶ (G.mapHomologicalComplex (.up ℤ)).obj L) :
    Cochain.ofHom ((complexHomAdjointEquiv adj).symm f) =
      (Cochain.adjointEquiv adj 0).symm (Cochain.ofHom f) :=
  Cocycle.cochain_ofHom_homOf_eq_coe _

/-- Transpose a supplied null-homotopy through the homogeneous degree-minus-one adjunction. -/
def Homotopy.adjointZero {f : ((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶ L}
    (h : Homotopy f 0) : Homotopy (complexHomAdjointEquiv adj f) 0 := by
  let z := (Cochain.equivHomotopy f 0) h
  apply (Cochain.equivHomotopy (complexHomAdjointEquiv adj f) 0).symm
  refine ⟨Cochain.adjointEquiv adj (-1) z.1, ?_⟩
  rw [ofHom_adjoint, ← Cochain.adjointEquiv_δ, Cochain.ofHom_zero, add_zero]
  simpa only [Cochain.ofHom_zero, add_zero] using congrArg (Cochain.adjointEquiv adj 0) z.2

/-- Transpose a supplied adjoint null-homotopy back to the original complex map. -/
def Homotopy.unadjointZero {f : K ⟶ (G.mapHomologicalComplex (.up ℤ)).obj L}
    (h : Homotopy f 0) : Homotopy ((complexHomAdjointEquiv adj).symm f) 0 := by
  let z := (Cochain.equivHomotopy f 0) h
  apply (Cochain.equivHomotopy ((complexHomAdjointEquiv adj).symm f) 0).symm
  refine ⟨(Cochain.adjointEquiv adj (-1)).symm z.1, ?_⟩
  rw [ofHom_unadjoint, Cochain.ofHom_zero, add_zero]
  apply (Cochain.adjointEquiv adj 0).injective
  rw [AddEquiv.apply_symm_apply, Cochain.adjointEquiv_δ, AddEquiv.apply_symm_apply]
  simpa only [Cochain.ofHom_zero, add_zero] using z.2

end CochainComplex.HomComplex
