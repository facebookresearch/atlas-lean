/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Universal
public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.DescNaturality

/-!
# Naturality of the supported universal-map equivalence

Target maps and specified null homotopies may be followed by a map of
receiving complexes or pulled back along a strict arrow square. Their
native descendants follow the corresponding compositions of actual
cofiber maps. For sources with zero unpaired incoming terms, these
equations express naturality of the universal-map equivalence itself.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G F' G' K K' : HomologicalComplex C c} {φ : F ⟶ G} {ψ : F' ⟶ G'}
  [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]

/-- Follow the complete descendant data by a map of receiving complexes. -/
def postcomposeDescData (s : Σ (α : G ⟶ K), Homotopy (φ ≫ α) 0) (k : K ⟶ K') :
    Σ (α : G ⟶ K'), Homotopy (φ ≫ α) 0 :=
  ⟨s.1 ≫ k, (Homotopy.ofEq (Category.assoc φ s.1 k).symm).trans
    ((s.2.compRight k).trans (Homotopy.ofEq (by simp)))⟩

@[simp]
theorem postcomposeDescData_hom
    (s : Σ (α : G ⟶ K), Homotopy (φ ≫ α) 0) (k : K ⟶ K') (i j : ι) :
    (postcomposeDescData s k).2.hom i j = s.2.hom i j ≫ k.f j := by
  simp [postcomposeDescData, Homotopy.trans, Homotopy.ofEq]

/-- Postcomposing the complete data postcomposes the actual native descendant. -/
@[reassoc]
theorem desc_postcomposeDescData
    (s : Σ (α : G ⟶ K), Homotopy (φ ≫ α) 0) (k : K ⟶ K') :
    desc φ (postcomposeDescData s k).1 (postcomposeDescData s k).2 =
      desc φ s.1 s.2 ≫ k := by
  simpa only [mapArrowHomAnyShape_id, Category.id_comp] using
    mapArrowHomAnyShape_desc_naturality (𝟙 (Arrow.mk φ))
      s.1 (postcomposeDescData s k).1 s.2 (postcomposeDescData s k).2 k
      (by simp [postcomposeDescData]) (by
        intro i j hij
        simp only [postcomposeDescData_hom, HomologicalComplex.id_f, Category.id_comp])

/-- Naturality of the supported universal-map equivalence in its receiving complex. -/
theorem descEquivOfZeroUnpaired_postcompose (hF : ZeroUnpairedSource F)
    (s : Σ (α : G ⟶ K), Homotopy (φ ≫ α) 0) (k : K ⟶ K') :
    descEquivOfZeroUnpaired φ hF K' (postcomposeDescData s k) =
      descEquivOfZeroUnpaired φ hF K s ≫ k :=
  desc_postcomposeDescData s k

/-- The inverse universal-map coordinates are natural in the receiving complex. -/
theorem descEquivOfZeroUnpaired_symm_postcompose (hF : ZeroUnpairedSource F)
    (f : homotopyCofiber φ ⟶ K) (k : K ⟶ K') :
    (descEquivOfZeroUnpaired φ hF K').symm (f ≫ k) =
      postcomposeDescData ((descEquivOfZeroUnpaired φ hF K).symm f) k := by
  apply (descEquivOfZeroUnpaired φ hF K').injective
  rw [Equiv.apply_symm_apply, descEquivOfZeroUnpaired_postcompose, Equiv.apply_symm_apply]

/-- Pull complete descendant data back along a strict arrow square. -/
def precomposeDescData (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (s : Σ (α : G' ⟶ K), Homotopy (ψ ≫ α) 0) :
    Σ (α : G ⟶ K), Homotopy (φ ≫ α) 0 :=
  ⟨a.right ≫ s.1, (Homotopy.ofEq (by
    rw [← Category.assoc, ← a.w, Category.assoc])).trans
      ((s.2.compLeft a.left).trans (Homotopy.ofEq (by simp)))⟩

@[simp]
theorem precomposeDescData_hom (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (s : Σ (α : G' ⟶ K), Homotopy (ψ ≫ α) 0) (i j : ι) :
    (precomposeDescData a s).2.hom i j = a.left.f i ≫ s.2.hom i j := by
  simp [precomposeDescData, Homotopy.trans, Homotopy.ofEq]

/-- Pullback of the complete data precomposes its native descendant. -/
@[reassoc]
theorem desc_precomposeDescData (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (s : Σ (α : G' ⟶ K), Homotopy (ψ ≫ α) 0) :
    desc φ (precomposeDescData a s).1 (precomposeDescData a s).2 =
      mapArrowHomAnyShape a ≫ desc ψ s.1 s.2 := by
  symm
  simpa only [Category.comp_id] using
    mapArrowHomAnyShape_desc_naturality a (precomposeDescData a s).1 s.1
      (precomposeDescData a s).2 s.2 (𝟙 K)
      (by simp [precomposeDescData]) (by
        intro i j hij
        simp only [precomposeDescData_hom, HomologicalComplex.id_f, Category.comp_id])

/-- Naturality in a strict source-arrow map for the supported universal-map equivalences. -/
theorem descEquivOfZeroUnpaired_precompose
    (hF : ZeroUnpairedSource F) (hF' : ZeroUnpairedSource F')
    (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (s : Σ (α : G' ⟶ K), Homotopy (ψ ≫ α) 0) :
    descEquivOfZeroUnpaired φ hF K (precomposeDescData a s) =
      mapArrowHomAnyShape a ≫ descEquivOfZeroUnpaired ψ hF' K s :=
  desc_precomposeDescData a s

end HomologicalComplex.homotopyCofiber
