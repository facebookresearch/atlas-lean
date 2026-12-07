/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.PartialTotalFiveTerm
import MathlibExt.Algebra.Homology.PartialTotalFirstPage
import MathlibExt.Algebra.Homology.PartialTotalSignedRowHomology
import MathlibExt.Algebra.Homology.FirstQuadrantTotalQuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Data.ZMod.Basic

/-!
# A nonzero differential in an actual finite partial-total sequence

The four nonzero cells are (2,0), (1,0), (1,1), and (0,1), each F₂.
The two horizontal maps and the vertical map are identities. Both
horizontal rows are exact, so total homology vanishes. The native
first-page and successor comparisons compute E₂(2,0) as F₂. The
five-term exact sequence of this same partial-total construction then
forces its actual second-page differential to be an isomorphism.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

namespace PartialTotalNativeD2

private abbrev k := ZMod 2
private abbrev C := ModuleCat.{0} k
private abbrev V : C := ModuleCat.of k k
private abbrev P : ChainComplex C ℕ := (ChainComplex.single₀ C).obj V
private abbrev Q : ChainComplex C ℕ := (HomologicalComplex.single C (.down ℕ) 1).obj V

private def D : ChainComplex C ℕ :=
  ChainComplex.of (fun n => match n with | 0 | 1 => V | _ + 2 => 0)
    (fun n => match n with | 0 => 𝟙 V | _ + 1 => 0) (by
      intro n
      cases n <;> simp)

private def intoD : P ⟶ D :=
  ChainComplex.ofHom (fun n => match n with | 0 => 𝟙 V | _ + 1 => 0) (by
    intro n
    cases n with
    | zero => simp [D, ChainComplex.of_d, HomologicalComplex.single_obj_d]
    | succ n =>
        exact (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0 V (n + 2)
          (by omega)).eq_of_src _ _)

private def outD : D ⟶ Q :=
  ChainComplex.ofHom (fun n => match n with | 0 => 0 | 1 => 𝟙 V | _ + 2 => 0) (by
    intro n
    cases n with
    | zero => simp [D, ChainComplex.of_d, HomologicalComplex.single_obj_d]
    | succ n => exact (isZero_zero C).eq_of_src _ _)

private lemma intoD_outD : intoD ≫ outD = 0 := by
  ext n
  cases n with
  | zero => simp [intoD, outD]
  | succ n =>
      cases n <;> simp [intoD, outD]

private def B : HomologicalComplex₂ C (.down ℕ) (.down ℕ) :=
  ChainComplex.of (fun p => match p with | 0 => Q | 1 => D | 2 => P | _ + 3 => 0)
    (fun p => match p with | 0 => outD | 1 => intoD | _ + 2 => 0) (by
      intro p
      cases p with
      | zero => exact intoD_outD
      | succ p => cases p <;> simp)

private lemma exact_of_iso_f (T : ShortComplex C) [IsIso T.f] : T.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x _
  exact (ModuleCat.epi_iff_surjective T.f).1 inferInstance x

private lemma exact_of_iso_g (T : ShortComplex C) [IsIso T.g] : T.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have h : x = 0 := (ModuleCat.mono_iff_injective T.g).1 inferInstance
    (hx.trans T.g.hom.map_zero.symm)
  exact ⟨0, by simp [h]⟩

private lemma rows_exact (q p : ℕ) : (B.flip.X q).ExactAt p := by
  rcases q with _ | _ | q
  · rcases p with _ | _ | _ | p
    · exact HomologicalComplex.ExactAt.of_isZero (isZero_zero C)
    · letI : IsIso ((B.flip.X 0).sc 1).f := by
        change IsIso (𝟙 V)
        infer_instance
      exact exact_of_iso_f _
    · letI : IsIso ((B.flip.X 0).sc 2).g := by
        change IsIso (𝟙 V)
        infer_instance
      exact exact_of_iso_g _
    · exact HomologicalComplex.ExactAt.of_isZero (isZero_zero C)
  · rcases p with _ | _ | _ | p
    · letI : IsIso ((B.flip.X 1).sc 0).f := by
        change IsIso (𝟙 V)
        infer_instance
      exact exact_of_iso_f _
    · letI : IsIso ((B.flip.X 1).sc 1).g := by
        change IsIso (𝟙 V)
        infer_instance
      exact exact_of_iso_g _
    · exact HomologicalComplex.ExactAt.of_isZero (isZero_zero C)
    · exact HomologicalComplex.ExactAt.of_isZero (isZero_zero C)
  · rcases p with _ | _ | _ | p <;>
      exact HomologicalComplex.ExactAt.of_isZero (isZero_zero C)

private lemma total_zero (n : ℕ) : IsZero ((B.total (.down ℕ)).homology n) := by
  have hrow : ∀ q, HomologicalComplex.QuasiIso ((0 : B.flip ⟶ B.flip).f q) := by
    intro q
    rw [HomologicalComplex.quasiIso_iff]
    intro j
    rw [HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap]
    exact IsZero.isIso ((rows_exact q j).isZero_homology)
      ((rows_exact q j).isZero_homology) _
  letI : HomologicalComplex.QuasiIso (total.map (0 : B.flip ⟶ B.flip) (.down ℕ)) :=
    quasiIso_totalMap_of_objwise_firstQuadrant _ hrow
  have hm : total.map (0 : B.flip ⟶ B.flip) (.down ℕ) = 0 := by
    apply HomologicalComplex.hom_ext
    intro j
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    simp only [ιTotal_map, HomologicalComplex.zero_f, zero_comp, comp_zero]
  let f := HomologicalComplex.homologyMap (total.map (0 : B.flip ⟶ B.flip) (.down ℕ)) n
  letI : IsIso f := inferInstance
  have h₀ : f = 0 := by rw [hm, HomologicalComplex.homologyMap_zero]
  have hid : 𝟙 ((B.flip.total (.down ℕ)).homology n) = 0 := by
    have h := IsIso.hom_inv_id f
    rw [h₀, zero_comp] at h
    exact h.symm
  exact ((IsZero.iff_id_eq_zero _).2 hid).of_iso
    (HomologicalComplex.homologyMapIso (B.totalFlipIso (.down ℕ)) n).symm

private abbrev core := CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat
private abbrev S := B.partialTotalSpectralObject.spectralSequence core
private abbrev d₂ := (S.page 2).d (2, 0) (0, 1)

private def firstPageIso (p q : ℕ) : (S.page 1).X (p, q) ≅ (B.X p).homology q :=
  B.partialTotalSpectralSequenceFirstPageRowIso p q ≪≫ B.totalRowHomologyIso p q

private lemma disk_homology_zero : IsZero (D.homology 0) := by
  letI : IsIso (D.sc 0).f := by change IsIso (𝟙 V); infer_instance
  exact (exact_of_iso_f (D.sc 0)).isZero_homology

/-- The source E₂ class is computed from native first-page and successor maps, with no assumed page isomorphism. -/
def sourceIso : (S.page 2).X (2, 0) ≅ V := by
  let c := ComplexShape.spectralSequenceNat (-1, 0)
  have hp : c.prev (2, 0) = (3, 0) := c.prev_eq' (by decide)
  have hn : c.next (2, 0) = (1, 0) := c.next_eq' (by decide)
  have hP : IsZero ((S.page 1).X (3, 0)) :=
    ((HomologicalComplex.homologyFunctor C (.down ℕ) 0).map_isZero
      (isZero_zero (ChainComplex C ℕ))).of_iso (firstPageIso 3 0)
  have hN : IsZero ((S.page 1).X (1, 0)) :=
    disk_homology_zero.of_iso (firstPageIso 1 0)
  have hdP : (S.page 1).d (3, 0) (2, 0) = 0 := hP.eq_of_src _ _
  have hdN : (S.page 1).d (2, 0) (1, 0) = 0 := hN.eq_of_tgt _ _
  exact (S.iso 1 2 (2, 0)).symm ≪≫
    ((S.page 1).isoHomologyπ (3, 0) (2, 0) hp hdP).symm ≪≫
      (S.page 1).iCyclesIso (2, 0) (1, 0) hn hdN ≪≫ firstPageIso 2 0 ≪≫
        HomologicalComplex.singleObjHomologySelfIso (.down ℕ) 0 V

/-- Exactness of this same native five-term sequence and its computed
zero endpoints forces its actual d₂ to be an isomorphism. -/
instance d₂_isIso : IsIso d₂ := by
  have h := B.partialTotalFiveTerm_exact
  have hz (n : ℕ) : IsZero (B.partialTotalSpectralObject.stableIntervalAbutment (-(n : ℤ))) :=
    (total_zero n).of_iso (B.partialTotalSpectralAbutmentHomologyIso n)
  have hfirst : B.partialTotalFiveTermFirst = 0 := (hz 2).eq_of_src _ _
  have hthird : B.partialTotalFiveTermThird = 0 := (hz 1).eq_of_tgt _ _
  letI : Mono d₂ := (h.exact 0 (by decide)).mono_g hfirst
  letI : Epi d₂ := (h.exact 1 (by decide)).epi_f hthird
  exact isIso_of_mono_of_epi d₂

def unitClass : (S.page 2).X (2, 0) := sourceIso.inv (1 : k)

/-- A literal source class has a nonzero image under the actual native second-page differential. -/
example : d₂ unitClass ≠ 0 := by
  intro h
  have hx : unitClass = 0 :=
    (ModuleCat.mono_iff_injective d₂).1 inferInstance (h.trans d₂.hom.map_zero.symm)
  have hu : sourceIso.hom unitClass = (1 : k) := by
    simpa only [unitClass, ConcreteCategory.id_apply] using
      ConcreteCategory.congr_hom sourceIso.inv_hom_id (1 : k)
  have h₀ : sourceIso.hom unitClass = 0 := by rw [hx]; exact sourceIso.hom.hom.map_zero
  exact one_ne_zero (hu.symm.trans h₀)

example : IsZero ((S.page 3).X (2, 0)) :=
  (isZero_kernel_of_mono d₂).of_iso (CategoryTheory.SpectralSequence.firstQuadrantD2KernelIso S)

example : IsZero ((S.page 3).X (0, 1)) :=
  (isZero_cokernel_of_epi d₂).of_iso (CategoryTheory.SpectralSequence.firstQuadrantD2CokernelIso S)

end PartialTotalNativeD2
