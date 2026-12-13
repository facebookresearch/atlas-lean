/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductBandNaturality
public import MathlibExtTest.Algebra.Homology.CountableTriangularZModSix
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public meta import Mathlib.Tactic

/-!
# A nonzero connecting class of the actual countable-product windows

The only nonzero differential is twice the original lower shift from
degree zero to degree one. Its diagonal entries are zero and its only
earlier entry is twice the immediately preceding coordinate. The graded
complex has two nonzero terms, so its differential squares to zero.

The native sequence tail₂ → tail₁ → band[1,2] sends the original unit
input to a connecting class in tail₂. The actual cokernel chart for
tail₃ → tail₂ reads this class in band[2,3] as the nonzero coefficient
two. The value distinguishes a missing factor and the wrong sign.
Equal cutoffs give the native empty-band cokernel, without asserting a
chain splitting or vanishing for the nonempty connecting sequence.
-/

private noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExtTest.CountableTriangularZModSix

namespace MathlibExtTest.CountableProductWindowConnectingZModSix

private abbrev C := ModuleCat.{0} ℤ

private def X : ℕ → ℕ → C
  | 0, n => family n
  | 1, n => family n
  | _ + 2, _ => 0

private abbrev objects (i : ℕ) : C := ∏ᶜ X i

private def differential : ∀ i : ℕ, objects i ⟶ objects (i + 1)
  | 0 => N.asHom
  | _ + 1 => 0

private theorem differential_square (i : ℕ) :
    differential i ≫ differential (i + 1) = 0 := by
  cases i with
  | zero => simp only [differential, comp_zero]
  | succ i => simp only [differential, zero_comp]

private def K : CochainComplex C ℕ := CochainComplex.of objects differential differential_square

private def chart (i : ℕ) : K.X i ≅ ∏ᶜ X i := Iso.refl _

private theorem K_d_first : K.d 0 1 = N.asHom := by
  change CochainComplex.of.d objects differential 0 1 = _
  rw [CochainComplex.of_d]

private theorem K_d_nonzero : K.d 0 1 ≠ 0 := by
  intro h
  have hv := congrArg (fun f : P ⟶ P =>
    (f ≫ Pi.π family 1) (allOnes (1 : ℤ))) h
  rw [K_d_first, N_π_succ, zero_comp] at hv
  change (2 : ℕ) • Pi.π family 0 (allOnes (1 : ℤ)) = (0 : ZMod 6) at hv
  have hx := congrArg (fun f : integers ⟶ coefficient => f (1 : ℤ)) (allOnes_π 0)
  change Pi.π family 0 (allOnes (1 : ℤ)) = unitCoefficient (1 : ℤ) at hx
  rw [hx, unitCoefficient_apply] at hv
  exact (by decide : (2 : ℕ) • (1 : ZMod 6) ≠ 0) hv

private theorem K_d_zero (i j : ℕ) (hij : ¬ (i = 0 ∧ j = 1)) : K.d i j = 0 := by
  by_cases h : i + 1 = j
  · subst j
    change CochainComplex.of.d objects differential i (i + 1) = 0
    rw [CochainComplex.of_d]
    cases i with
    | zero => exact (hij ⟨rfl, rfl⟩).elim
    | succ i => rfl
  · exact CochainComplex.of_d_ne objects differential h

private theorem zeroProduct_isZero : IsZero (∏ᶜ (fun _ : ℕ => (0 : C))) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Pi.hom_ext
  intro n
  exact (Limits.isZero_zero C).eq_of_tgt _ _

private theorem K_two_term_support (i : ℕ) (hi : 2 ≤ i) : IsZero (K.X i) := by
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => omega
    | succ i => exact zeroProduct_isZero

private def diagonal (i j n : ℕ) : X i n ⟶ X j n := 0

private def earlier (i j n : ℕ) (k : Fin n) : X i k.val ⟶ X j n :=
  if h : i = 0 ∧ j = 1 then by
    rcases h with ⟨rfl, rfl⟩
    exact lowerEntry n k
  else 0

private theorem active_rows (n : ℕ) :
    K.d 0 1 ≫ Pi.π family n = ∑ k : Fin n, Pi.π family k.val ≫ lowerEntry n k := by
  rw [K_d_first]
  cases n with
  | zero => simpa using N_π_zero
  | succ n => rw [N_π_succ, lowerEntry_sum]

private theorem rows (i j n : ℕ) :
    K.d i j ≫ (chart j).hom ≫ Pi.π (X j) n =
      (chart i).hom ≫ (Pi.π (X i) n ≫ diagonal i j n +
        ∑ k : Fin n, Pi.π (X i) k.val ≫ earlier i j n k) := by
  simp only [chart, Iso.refl_hom, Category.comp_id, Category.id_comp,
    diagonal, comp_zero, zero_add]
  by_cases h : i = 0 ∧ j = 1
  · rcases h with ⟨rfl, rfl⟩
    simpa only [earlier, dif_pos (show 0 = 0 ∧ 1 = 1 from ⟨rfl, rfl⟩)] using active_rows n
  · rw [K_d_zero i j h]
    simp only [zero_comp, earlier, dif_neg h, comp_zero, Finset.sum_const_zero]

private abbrev projection (L : ℕ) :=
  countableProductPrefixProjection K X chart diagonal earlier rows L
private abbrev tail (L : ℕ) := kernel (projection L)
private abbrev κ (L : ℕ) := kernel.ι (projection L)
private abbrev band (L U : ℕ) := countableProductBand K X chart diagonal earlier rows L U
private abbrev bandProjection (L U : ℕ) :=
  countableProductBandProjection K X chart diagonal earlier rows L U
private abbrev tailMap (L U : ℕ) (h : L ≤ U) :=
  countableProductTailMap K X chart diagonal earlier rows L U h
private abbrev bandSequence (L U : ℕ) (h : L ≤ U) :=
  countableProductBandSequence K X chart diagonal earlier rows L U h
private abbrev bandShortExact (L U : ℕ) (h : L ≤ U) :=
  countableProductBandSequence_shortExact K X chart diagonal earlier rows L U h

private theorem band_single_d_zero (L i j : ℕ) : (band L (L + 1)).d i j = 0 := by
  apply Pi.hom_ext
  intro n
  rw [countableProductBand_d_π]
  simp only [diagonal, comp_zero, zero_add, zero_comp]
  apply Finset.sum_eq_zero
  intro k _
  have hn := n.1.isLt
  have hk := k.isLt
  have hnot : ¬ L ≤ k.val := by omega
  rw [dif_neg hnot]

private def bandHomologyIso (L : ℕ) : (band L (L + 1)).homology 1 ≅
    (band L (L + 1)).X 1 :=
  ((band L (L + 1)).isoHomologyπ 0 1 (by simp)
    (band_single_d_zero L 0 1)).symm ≪≫
      (band L (L + 1)).iCyclesIso 1 2 (by simp) (band_single_d_zero L 1 2)

@[reassoc]
private theorem bandHomologyIso_π (L : ℕ) :
    (band L (L + 1)).homologyπ 1 ≫ (bandHomologyIso L).hom =
      (band L (L + 1)).iCycles 1 := by
  rw [bandHomologyIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    HomologicalComplex.isoHomologyπ_hom_inv_id, Category.id_comp,
    HomologicalComplex.iCyclesIso_hom]

private def input : integers ⟶ (band 1 2).X 0 := Pi.lift fun _ => unitCoefficient

private theorem input_cycle : input ≫ (band 1 2).d 0 1 = 0 := by
  rw [band_single_d_zero 1 0 1, comp_zero]

private abbrev section₁ : (band 1 2).X 0 ⟶ K.X 0 :=
  countableProductBandSectionComponent K X chart 1 2 0

private theorem input_zero_prefix : (input ≫ section₁) ≫ (projection 1).f 0 = 0 := by
  rw [Category.assoc, countableProductBandSection_prefix, comp_zero]

private theorem prefixShortExact (L : ℕ) :
    (ShortComplex.kernelSequence (projection L)).ShortExact where
  exact := ShortComplex.kernelSequence_exact _
  mono_f := inferInstance
  epi_g := inferInstance

private abbrev prefixComponentExact (L i : ℕ) :=
  (shortExact_iff_degreewise_shortExact _).mp (prefixShortExact L) i

private def inputTail : integers ⟶ (tail 1).X 0 := by
  let h := prefixComponentExact 1 0
  letI := h.mono_f
  exact h.exact.lift (input ≫ section₁) input_zero_prefix

@[reassoc]
private theorem inputTail_κ : inputTail ≫ (κ 1).f 0 = input ≫ section₁ := by
  let h := prefixComponentExact 1 0
  letI := h.mono_f
  exact h.exact.lift_f (input ≫ section₁) input_zero_prefix

private theorem inputTail_projection : inputTail ≫ (bandProjection 1 2).f 0 = input := by
  rw [countableProductBandProjection_f, ← Category.assoc, inputTail_κ, Category.assoc,
    countableProductBandSection_projection, Category.comp_id]

private theorem inputTail_boundary_zero :
    (inputTail ≫ (tail 1).d 0 1) ≫ (bandProjection 1 2).f 1 = 0 := by
  rw [Category.assoc, ← (bandProjection 1 2).comm 0 1, ← Category.assoc,
    inputTail_projection, input_cycle]

private abbrev windowComponentExact (i : ℕ) :=
  (shortExact_iff_degreewise_shortExact _).mp (bandShortExact 1 2 (by decide)) i

private def boundary : integers ⟶ (tail 2).X 1 := by
  let h := windowComponentExact 1
  letI := h.mono_f
  exact h.exact.lift (inputTail ≫ (tail 1).d 0 1) inputTail_boundary_zero

@[reassoc]
private theorem boundary_tailMap :
    boundary ≫ (tailMap 1 2 (by decide)).f 1 = inputTail ≫ (tail 1).d 0 1 := by
  let h := windowComponentExact 1
  letI := h.mono_f
  exact h.exact.lift_f (inputTail ≫ (tail 1).d 0 1) inputTail_boundary_zero

private theorem boundary_cycle : boundary ≫ (tail 2).d 1 2 = 0 := by
  letI : Mono ((tailMap 1 2 (by decide)).f 2) := (windowComponentExact 2).mono_f
  apply (cancel_mono ((tailMap 1 2 (by decide)).f 2)).1
  rw [zero_comp, Category.assoc, ← (tailMap 1 2 (by decide)).comm 1 2,
    ← Category.assoc, boundary_tailMap]
  simp only [Category.assoc, (tail 1).d_comp_d, comp_zero]

private def originalClass : integers ⟶ (band 1 2).homology 0 :=
  (band 1 2).liftCycles input 1 (by simp) input_cycle ≫ (band 1 2).homologyπ 0

private def connectingClass : integers ⟶ (tail 2).homology 1 :=
  originalClass ≫ (bandShortExact 1 2 (by decide)).δ 0 1 (by rfl)

private theorem connectingClass_boundary : connectingClass =
    (tail 2).liftCycles boundary 2 (by simp) boundary_cycle ≫ (tail 2).homologyπ 1 :=
  (bandShortExact 1 2 (by decide)).δ_eq 0 1 (by rfl) input input_cycle inputTail
    inputTail_projection boundary boundary_tailMap 2 (by simp)

private theorem boundary_whole : boundary ≫ (κ 2).f 1 =
    input ≫ section₁ ≫ K.d 0 1 := by
  have hκ : (tailMap 1 2 (by decide)).f 1 ≫ (κ 1).f 1 = (κ 2).f 1 :=
    congrArg (fun f : tail 2 ⟶ K => f.f 1)
      (countableProductTailMap_ι K X chart diagonal earlier rows 1 2 (by decide))
  rw [← hκ, ← Category.assoc, boundary_tailMap, Category.assoc, ← (κ 1).comm 0 1,
    ← Category.assoc, inputTail_κ, Category.assoc]

private abbrev firstBandIndex : Pi.finiteBandIndex 1 2 := ⟨⟨1, by decide⟩, by decide⟩
private abbrev secondBandIndex : Pi.finiteBandIndex 2 3 := ⟨⟨2, by decide⟩, by decide⟩

private theorem section_coordinate : section₁ ≫ Pi.π family 1 =
    Pi.π (fun n : Pi.finiteBandIndex 1 2 => X 0 n.1.val) firstBandIndex := by
  simp only [section₁, countableProductBandSectionComponent, chart, Iso.refl_inv,
    Category.comp_id]
  rw [Pi.finiteBandSection_π, dif_pos (show 1 ≤ 1 ∧ 1 < 2 from ⟨by decide, by decide⟩)]

private theorem boundary_coordinate : boundary ≫ (bandProjection 2 3).f 1 ≫
    Pi.π (fun n : Pi.finiteBandIndex 2 3 => X 1 n.1.val) secondBandIndex =
      (2 : ℕ) • unitCoefficient := by
  rw [countableProductBandProjection_f, Category.assoc,
    countableProductBandProjectionComponent_π]
  simp only [chart, Iso.refl_hom, Category.id_comp]
  rw [← Category.assoc, boundary_whole]
  simp only [Category.assoc]
  rw [K_d_first, N_π_succ, Preadditive.comp_nsmul, Preadditive.comp_nsmul,
    section_coordinate]
  simp only [input, Pi.lift_comp_π]

private abbrev quotientIso :=
  countableProductTailQuotientIso K X chart diagonal earlier rows 2 3 (by decide)

private def quotientReader : (tail 2).homology 1 ⟶ coefficient :=
  homologyMap (cokernel.π (tailMap 2 3 (by decide))) 1 ≫
    homologyMap quotientIso.hom 1 ≫ (bandHomologyIso 2).hom ≫
      Pi.π (fun n : Pi.finiteBandIndex 2 3 => X 1 n.1.val) secondBandIndex

private theorem quotientReader_projection : quotientReader =
    homologyMap (bandProjection 2 3) 1 ≫ (bandHomologyIso 2).hom ≫
      Pi.π (fun n : Pi.finiteBandIndex 2 3 => X 1 n.1.val) secondBandIndex := by
  unfold quotientReader
  rw [← Category.assoc, ← homologyMap_comp, countableProductTailQuotientIso_π_hom]

private theorem connectingClass_read : connectingClass ≫ quotientReader =
    (2 : ℕ) • unitCoefficient := by
  rw [connectingClass_boundary, quotientReader_projection]
  simp only [Category.assoc]
  rw [homologyπ_naturality_assoc, bandHomologyIso_π_assoc, cyclesMap_i_assoc,
    liftCycles_i_assoc]
  exact boundary_coordinate

private theorem connectingClass_nonzero : connectingClass ≠ 0 := by
  intro h
  have hr : (2 : ℕ) • unitCoefficient = 0 := by
    rw [← connectingClass_read, h, zero_comp]
  have hv := congrArg (fun f : integers ⟶ coefficient => f (1 : ℤ)) hr
  change (2 : ℕ) • unitCoefficient (1 : ℤ) = (0 : ZMod 6) at hv
  rw [unitCoefficient_apply] at hv
  exact (by decide : (2 : ℕ) • (1 : ZMod 6) ≠ 0) hv

private theorem originalClass_nonzero : originalClass ≠ 0 := by
  intro h
  apply connectingClass_nonzero
  rw [connectingClass, h, zero_comp]

private theorem connectingClass_value :
    (connectingClass ≫ quotientReader) (1 : ℤ) = (2 : ZMod 6) := by
  rw [connectingClass_read]
  change (2 : ℕ) • unitCoefficient (1 : ℤ) = _
  rw [unitCoefficient_apply]
  decide

private theorem missing_factor_fails :
    (connectingClass ≫ quotientReader) (1 : ℤ) ≠ (1 : ZMod 6) := by
  rw [connectingClass_value]
  decide

private theorem wrong_sign_fails :
    (connectingClass ≫ quotientReader) (1 : ℤ) ≠ -(2 : ZMod 6) := by
  rw [connectingClass_value]
  decide

private theorem equal_tail_map : tailMap 2 2 (le_refl 2) = 𝟙 (tail 2) := by
  apply (cancel_mono (κ 2)).1
  simpa only [Category.id_comp] using
    countableProductTailMap_ι K X chart diagonal earlier rows 2 2 (le_refl 2)

private theorem equal_band_isZero : IsZero (band 2 2) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex.hom_ext
  intro i
  apply Pi.hom_ext
  intro n
  exact ((not_lt_of_ge n.2) n.1.isLt).elim

private theorem equal_cutoff_cokernel_isZero :
    IsZero (cokernel (tailMap 2 2 (le_refl 2))) :=
  equal_band_isZero.of_iso
    (countableProductTailQuotientIso K X chart diagonal earlier rows 2 2 (le_refl 2))

private theorem equal_cutoff_connecting_zero :
    (bandShortExact 2 2 (le_refl 2)).δ 0 1 (by rfl) = 0 := by
  have hz : IsZero ((band 2 2).homology 0) :=
    (homologyFunctor C (.up ℕ) 0).map_isZero equal_band_isZero
  exact hz.eq_of_src _ _

example : originalClass ≠ 0 ∧ connectingClass ≠ 0 :=
  ⟨originalClass_nonzero, connectingClass_nonzero⟩

example : K.d 0 1 ≠ 0 := K_d_nonzero

example : (connectingClass ≫ quotientReader) (1 : ℤ) = (2 : ZMod 6) :=
  connectingClass_value

example : (connectingClass ≫ quotientReader) (1 : ℤ) ≠ (1 : ZMod 6) :=
  missing_factor_fails

example : (connectingClass ≫ quotientReader) (1 : ℤ) ≠ -(2 : ZMod 6) :=
  wrong_sign_fails

example : IsZero (cokernel (tailMap 2 2 (le_refl 2))) := equal_cutoff_cokernel_isZero

end MathlibExtTest.CountableProductWindowConnectingZModSix
