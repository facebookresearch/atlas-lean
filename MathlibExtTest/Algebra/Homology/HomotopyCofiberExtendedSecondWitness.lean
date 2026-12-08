/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.ExtendMapHomotopy
public import MathlibExtTest.Algebra.Homology.HomotopyCofiberSecondWitnessLoop

/-!
# Extension of a nonzero second-witness homotopy

The native Unit loop embeds as the zero-index loop in a two-loop shape.
Its image is incoming- and outgoing-closed. The constructed second-witness
map homotopy extends by the native Homotopy.extend operation and the SAME
cofiber object isomorphism. The represented source-to-target component
retains the nonzero unit1, and the other loop has zero cofiber term.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex HomologicalComplex.homotopyCofiber
open HomotopyCofiberSecondWitnessLoop

namespace HomotopyCofiberExtendedSecondWitness

abbrev targetShape := ComplexShape.refl (Fin 2)

def loopEmbedding : c.Embedding targetShape where
  f _ := 0
  injective_f _ _ _ := Subsingleton.elim _ _
  rel h := rfl

instance : loopEmbedding.IsRelIff where
  rel' i j _ := Subsingleton.elim i j

instance : loopEmbedding.IsTruncLE where
  mem_prev {i j} h := by
    refine ⟨j, ?_⟩
    exact h.symm

instance : loopEmbedding.IsTruncGE where
  mem_next {j k} h := by
    refine ⟨j, ?_⟩
    exact h

abbrev ambientK := homotopyCofiber (HomologicalComplex.extendMap φ loopEmbedding)

/-- This applies the public extension transport to the actual constructed
map homotopy, using native Homotopy.extend rather than a replacement witness. -/
def ambientHomotopy :
    Homotopy (extendCofiberMap loopEmbedding φ firstMap)
      (extendCofiberMap loopEmbedding φ secondMap) :=
  extendCofiberMapHomotopy loopEmbedding φ mapHomotopy

/-- Probe the represented second-source component through the native
extension chart of the old cofiber. -/
theorem represented_source_target_component :
    (F.extendXIso loopEmbedding rfl).inv ≫
      inlX (HomologicalComplex.extendMap φ loopEmbedding) 0 0 rfl ≫
      ambientHomotopy.hom 0 0 ≫ (K.extendXIso loopEmbedding rfl).hom ≫
      sndX φ () = 𝟙 A := by
  rw [ambientHomotopy,
    inlX_extendCofiberMapHomotopy_hom loopEmbedding φ mapHomotopy () () () rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [mapHomotopy_source_target]

theorem represented_source_target_value :
    (sndX φ ()) ((K.extendXIso loopEmbedding rfl).hom
      (ambientHomotopy.hom 0 0
        (inlX (HomologicalComplex.extendMap φ loopEmbedding) 0 0 rfl
          ((F.extendXIso loopEmbedding rfl).inv (1 : R))))) = (1 : R) := by
  have h := congrArg (fun f : A ⟶ A => f (1 : R)) represented_source_target_component
  simpa using h

theorem outside_source_zero : IsZero ((F.extend loopEmbedding).X (1 : Fin 2)) :=
  F.isZero_extend_X loopEmbedding 1 (by intro i; decide)

theorem outside_target_zero : IsZero ((G.extend loopEmbedding).X (1 : Fin 2)) :=
  G.isZero_extend_X loopEmbedding 1 (by intro i; decide)

theorem outside_cofiber_zero : IsZero (ambientK.X (1 : Fin 2)) := by
  have hz : IsZero ((K.extend loopEmbedding).X (1 : Fin 2)) :=
    K.isZero_extend_X loopEmbedding 1 (by intro i; decide)
  exact IsZero.of_iso hz ((HomologicalComplex.eval (ModuleCat R) targetShape 1).mapIso
    (extendIso φ loopEmbedding))

example : ambientHomotopy.hom 0 0 ≠ 0 := by
  intro hz
  have hv := represented_source_target_value
  rw [hz] at hv
  have h10 : (1 : R) = 0 := hv.symm.trans (by simp)
  exact (by decide : (1 : R) ≠ 0) h10

example : IsZero (ambientK.X (1 : Fin 2)) := outside_cofiber_zero

end HomotopyCofiberExtendedSecondWitness
