/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.ExtendCompositionHomotopy
public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.RestrictionComposition
public import MathlibExtTest.Algebra.Homology.HomotopyCofiberExtendedSecondWitness

/-!
# A genuine second witness through composite closed images

The native Unit loop embeds into two loops, which embed into three loops.
The two original maps have source-to-target readouts 2 and 0 in ZMod 4,
and their constructed second-witness homotopy has readout 1. The actual
successive and composite cofiber transports retain these values through
the native source and target comparisons. Closed-image restriction of
the successively transported homotopy also retains readout 1 through
both restriction routes. The other two loop terms are zero.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex HomologicalComplex.homotopyCofiber
open HomotopyCofiberSecondWitnessLoop

namespace HomotopyCofiberComposedLoopWitness

abbrev firstEmbedding := HomotopyCofiberExtendedSecondWitness.loopEmbedding
abbrev finalShape := ComplexShape.refl (Fin 3)

def secondEmbedding : HomotopyCofiberExtendedSecondWitness.targetShape.Embedding finalShape where
  f := Fin.castSucc
  injective_f i j h := Fin.ext (congrArg Fin.val h)
  rel h := congrArg Fin.castSucc h

instance : secondEmbedding.IsRelIff where
  rel' i j h := Fin.ext (congrArg Fin.val h)

instance : secondEmbedding.IsTruncGE where
  mem_next {j k} h := ⟨j, h⟩

instance : secondEmbedding.IsTruncLE where
  mem_prev {i j} h := ⟨j, h.symm⟩

abbrev compositeEmbedding := firstEmbedding.comp secondEmbedding
abbrev firstArrow := HomologicalComplex.extendMap φ firstEmbedding
abbrev doubleArrow := HomologicalComplex.extendMap firstArrow secondEmbedding
abbrev compositeArrow := HomologicalComplex.extendMap φ compositeEmbedding
abbrev doubleK := homotopyCofiber doubleArrow
abbrev compositeK := homotopyCofiber compositeArrow
abbrev doubleTarget := (K.extend firstEmbedding).extend secondEmbedding
abbrev compositeTarget := K.extend compositeEmbedding
abbrev cofiberMap : doubleK ⟶ compositeK :=
  mapArrowHomAnyShape (extendCompArrowIso firstEmbedding secondEmbedding φ).hom
abbrev targetComparison : doubleTarget ≅ compositeTarget :=
  HomologicalComplex.extendCompIso K firstEmbedding secondEmbedding

def doubleFirst : doubleK ⟶ doubleTarget :=
  extendCofiberMap secondEmbedding firstArrow (extendCofiberMap firstEmbedding φ firstMap)

def doubleSecond : doubleK ⟶ doubleTarget :=
  extendCofiberMap secondEmbedding firstArrow (extendCofiberMap firstEmbedding φ secondMap)

def directHomotopy :
    Homotopy (extendCofiberMap compositeEmbedding φ firstMap)
      (extendCofiberMap compositeEmbedding φ secondMap) :=
  extendCofiberMapHomotopy compositeEmbedding φ mapHomotopy

/-- Reuse the actual first-stage homotopy from the public extended-witness
client, then apply the native second-stage cofiber transport. -/
def doubleHomotopy : Homotopy doubleFirst doubleSecond :=
  extendCofiberMapHomotopy secondEmbedding firstArrow
    HomotopyCofiberExtendedSecondWitness.ambientHomotopy

def doubleProbe (u : doubleK.X (0 : Fin 3) ⟶ doubleTarget.X (0 : Fin 3)) : A ⟶ A :=
  (HomologicalComplex.extendCompSourceXIso F firstEmbedding secondEmbedding () 0 rfl).inv ≫
    inlX doubleArrow 0 0 rfl ≫ u ≫
    (HomologicalComplex.extendCompSourceXIso K firstEmbedding secondEmbedding () 0 rfl).hom ≫
    sndX φ ()

def compositeProbe (u : compositeK.X (0 : Fin 3) ⟶ compositeTarget.X (0 : Fin 3)) : A ⟶ A :=
  (F.extendXIso compositeEmbedding rfl).inv ≫ inlX compositeArrow 0 0 rfl ≫ u ≫
    (K.extendXIso compositeEmbedding rfl).hom ≫ sndX φ ()

theorem input_comparison :
    (HomologicalComplex.extendCompSourceXIso F firstEmbedding secondEmbedding () 0 rfl).inv ≫
        inlX doubleArrow 0 0 rfl ≫ cofiberMap.f 0 =
      (F.extendXIso compositeEmbedding rfl).inv ≫ inlX compositeArrow 0 0 rfl := by
  rw [inlX_mapArrowHomAnyShape (extendCompArrowIso firstEmbedding secondEmbedding φ).hom 0 0 rfl]
  have hF : (extendCompArrowIso firstEmbedding secondEmbedding φ).hom.left.f (0 : Fin 3) =
      (HomologicalComplex.extendCompSourceXIso F firstEmbedding secondEmbedding () 0 rfl).hom ≫
        (F.extendXIso compositeEmbedding rfl).inv :=
    HomologicalComplex.extendCompIsoOfEq_hom_f F firstEmbedding secondEmbedding
      compositeEmbedding (fun _ => rfl) () 0 rfl
  rw [hF]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem output_comparison :
    targetComparison.hom.f (0 : Fin 3) ≫ (K.extendXIso compositeEmbedding rfl).hom =
      (HomologicalComplex.extendCompSourceXIso K firstEmbedding secondEmbedding () 0 rfl).hom := by
  have hK : targetComparison.hom.f (0 : Fin 3) =
      (HomologicalComplex.extendCompSourceXIso K firstEmbedding secondEmbedding () 0 rfl).hom ≫
        (K.extendXIso compositeEmbedding rfl).inv :=
    HomologicalComplex.extendCompIsoOfEq_hom_f K firstEmbedding secondEmbedding
      compositeEmbedding (fun _ => rfl) () 0 rfl
  rw [hK]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem probe_conjugation
    {u : doubleK.X (0 : Fin 3) ⟶ doubleTarget.X (0 : Fin 3)}
    {v : compositeK.X (0 : Fin 3) ⟶ compositeTarget.X (0 : Fin 3)}
    (hc : cofiberMap.f 0 ≫ v = u ≫ targetComparison.hom.f 0) :
    doubleProbe u = compositeProbe v := by
  dsimp only [doubleProbe, compositeProbe]
  rw [← output_comparison, ← reassoc_of% hc, reassoc_of% input_comparison]

theorem probe_map_comp (f : K ⟶ K) :
    doubleProbe ((extendCofiberMap secondEmbedding firstArrow
      (extendCofiberMap firstEmbedding φ f)).f 0) =
      compositeProbe ((extendCofiberMap compositeEmbedding φ f).f 0) := by
  apply probe_conjugation
  simpa only [HomologicalComplex.comp_f] using HomologicalComplex.congr_hom
    (extendCofiberMap_comp firstEmbedding secondEmbedding φ f) (0 : Fin 3)

theorem compositeProbe_map (f : K ⟶ K) :
    compositeProbe ((extendCofiberMap compositeEmbedding φ f).f 0) =
      inlX φ () () rfl ≫ f.f () ≫ sndX φ () := by
  change (F.extendXIso compositeEmbedding rfl).inv ≫ inlX compositeArrow 0 0 rfl ≫
      (extendIso φ compositeEmbedding).hom.f 0 ≫
      (HomologicalComplex.extendMap f compositeEmbedding).f 0 ≫
      (K.extendXIso compositeEmbedding rfl).hom ≫ sndX φ () = _
  rw [inlX_extendIso_hom_f_assoc φ compositeEmbedding () () rfl,
    HomologicalComplex.extendMap_f f compositeEmbedding rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem doubleFirst_readout : doubleProbe (doubleFirst.f 0) = twice := by
  unfold doubleFirst
  rw [probe_map_comp, compositeProbe_map, firstMap_source_target]

theorem doubleSecond_readout : doubleProbe (doubleSecond.f 0) = 0 := by
  unfold doubleSecond
  rw [probe_map_comp, compositeProbe_map, secondMap_source_target]

theorem doubleFirst_unit_value : doubleProbe (doubleFirst.f 0) (1 : R) = (2 : R) := by
  have h := congrArg (fun f : A ⟶ A => f (1 : R)) doubleFirst_readout
  simpa [twice] using h

theorem doubleSecond_unit_value : doubleProbe (doubleSecond.f 0) (1 : R) = (0 : R) := by
  have h := congrArg (fun f : A ⟶ A => f (1 : R)) doubleSecond_readout
  simpa using h

theorem directHomotopy_readout : compositeProbe (directHomotopy.hom 0 0) = 𝟙 A := by
  change (F.extendXIso compositeEmbedding rfl).inv ≫ inlX compositeArrow 0 0 rfl ≫
      (extendCofiberMapHomotopy compositeEmbedding φ mapHomotopy).hom 0 0 ≫
      (K.extendXIso compositeEmbedding rfl).hom ≫ sndX φ () = 𝟙 A
  rw [inlX_extendCofiberMapHomotopy_hom_assoc compositeEmbedding φ mapHomotopy () () () rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact mapHomotopy_source_target

theorem doubleHomotopy_readout : doubleProbe (doubleHomotopy.hom 0 0) = 𝟙 A := by
  have hc := extendCofiberMapHomotopy_comp_hom firstEmbedding secondEmbedding φ
    mapHomotopy (0 : Fin 3) (0 : Fin 3)
  have hp : doubleProbe (doubleHomotopy.hom 0 0) = compositeProbe (directHomotopy.hom 0 0) :=
    probe_conjugation hc
  exact hp.trans directHomotopy_readout

theorem doubleHomotopy_unit_value : doubleProbe (doubleHomotopy.hom 0 0) (1 : R) = (1 : R) := by
  have h := congrArg (fun f : A ⟶ A => f (1 : R)) doubleHomotopy_readout
  simpa using h

def restrictedHomotopy := restrictCofiberMapHomotopy compositeEmbedding doubleArrow doubleHomotopy

def successiveRestrictedHomotopy :=
  restrictCofiberMapHomotopy firstEmbedding (HomologicalComplex.restrictionMap doubleArrow secondEmbedding)
    (restrictCofiberMapHomotopy secondEmbedding doubleArrow doubleHomotopy)

def restrictedProbe
    (u : (homotopyCofiber (HomologicalComplex.restrictionMap doubleArrow compositeEmbedding)).X () ⟶
      (doubleTarget.restriction compositeEmbedding).X ()) : A ⟶ A :=
  (HomologicalComplex.extendCompSourceXIso F firstEmbedding secondEmbedding () 0 rfl).inv ≫
    inlX (HomologicalComplex.restrictionMap doubleArrow compositeEmbedding) () () rfl ≫ u ≫
    (HomologicalComplex.extendCompSourceXIso K firstEmbedding secondEmbedding () 0 rfl).hom ≫
    sndX φ ()

theorem restrictedHomotopy_readout : restrictedProbe (restrictedHomotopy.hom () ()) = 𝟙 A := by
  have hc := inlX_restrictCofiberMapHomotopy_hom compositeEmbedding doubleArrow doubleHomotopy () () () rfl
  have hc' :
      inlX (HomologicalComplex.restrictionMap doubleArrow compositeEmbedding) () () rfl ≫
          restrictedHomotopy.hom () () =
        inlX doubleArrow 0 0 rfl ≫ doubleHomotopy.hom 0 0 := by
    simpa only [HomologicalComplex.restrictionXIso_rfl, Iso.refl_inv, Category.id_comp] using hc
  change (HomologicalComplex.extendCompSourceXIso F firstEmbedding secondEmbedding () 0 rfl).inv ≫
      inlX (HomologicalComplex.restrictionMap doubleArrow compositeEmbedding) () () rfl ≫
      restrictedHomotopy.hom () () ≫
      (HomologicalComplex.extendCompSourceXIso K firstEmbedding secondEmbedding () 0 rfl).hom ≫
      sndX φ () = 𝟙 A
  rw [reassoc_of% hc']
  exact doubleHomotopy_readout

theorem successiveRestrictedHomotopy_readout :
    restrictedProbe (successiveRestrictedHomotopy.hom () ()) = 𝟙 A := by
  change restrictedProbe
      ((restrictCofiberMapHomotopy firstEmbedding
        (HomologicalComplex.restrictionMap doubleArrow secondEmbedding)
        (restrictCofiberMapHomotopy secondEmbedding doubleArrow doubleHomotopy)).hom () ()) = 𝟙 A
  have hc := restrictCofiberMapHomotopy_comp_hom firstEmbedding secondEmbedding
    doubleArrow doubleHomotopy () ()
  rw [← hc]
  exact restrictedHomotopy_readout

theorem intermediate_outside_zero : IsZero (doubleK.X (1 : Fin 3)) := by
  have hz : IsZero (((homotopyCofiber firstArrow).extend secondEmbedding).X (1 : Fin 3)) :=
    HomotopyCofiberExtendedSecondWitness.outside_cofiber_zero.of_iso
      ((homotopyCofiber firstArrow).extendXIso secondEmbedding rfl)
  exact hz.of_iso ((HomologicalComplex.eval (ModuleCat R) finalShape 1).mapIso
    (extendIso firstArrow secondEmbedding))

theorem final_outside_zero : IsZero (doubleK.X (2 : Fin 3)) := by
  have hz : IsZero (((homotopyCofiber firstArrow).extend secondEmbedding).X (2 : Fin 3)) :=
    (homotopyCofiber firstArrow).isZero_extend_X secondEmbedding 2 (by
      intro i h
      have hv := congrArg Fin.val h
      change i.val = 2 at hv
      have hi := i.isLt
      omega)
  exact hz.of_iso ((HomologicalComplex.eval (ModuleCat R) finalShape 2).mapIso
    (extendIso firstArrow secondEmbedding))

example : doubleFirst ≠ doubleSecond := by
  intro h
  have hv := congrArg (fun f : doubleK ⟶ doubleTarget => doubleProbe (f.f 0) (1 : R)) h
  rw [doubleFirst_unit_value, doubleSecond_unit_value] at hv
  exact (by decide : (2 : R) ≠ 0) hv

example : doubleHomotopy.hom 0 0 ≠ 0 := by
  intro h
  have hv := doubleHomotopy_unit_value
  rw [h] at hv
  have h10 : (1 : R) = 0 := hv.symm.trans (by simp [doubleProbe])
  exact (by decide : (1 : R) ≠ 0) h10

example : HomologicalComplex.homologyMap doubleFirst 0 =
    HomologicalComplex.homologyMap doubleSecond 0 := doubleHomotopy.homologyMap_eq 0

end HomotopyCofiberComposedLoopWitness
