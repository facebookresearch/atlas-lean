/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductBandNaturality
public import MathlibExt.Algebra.Homology.CountableProductPrefixLimit
public import MathlibExtTest.Algebra.Homology.TriangularZModSixPrefix
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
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


/-!
# Original three-times tuples in the prefix limit and tail filtration

Both countable tuples are defined before the limit: three times the original
all-ones map, and three times its three-coordinate truncation. The native
limit lift of the original complex cone completes their compatible prefixes.
Every depth projection retains the original tuple; the original Nat product
reconstruction and all depth projections determine the completed point.

The two points agree at depth three and differ at depth four. Their original
difference lifts to the actual depth-three tail and is a nonzero cycle. Native
limit maps of the same scalar-two and scalar-three coefficient transformations
commute with completion and the earned limit Iso. Scalar two kills the nonzero
original point, and scalar three fixes it. No commutation of homology with
limits, filtered origin or weak-convergence statement is asserted.
-/

namespace MathlibExtTest.CountableProductWindowConnectingZModSix

open MathlibExtTest.TriangularZModSixPrefix

private def originalTuple : integers ⟶ K.X 0 := (3 : ℕ) • allOnes
private def changedTuple : integers ⟶ K.X 0 := (3 : ℕ) • firstThreeOnes
private def tupleDifference : integers ⟶ K.X 0 := originalTuple - changedTuple

private theorem six_input_zero (u : integers ⟶ P) : (6 : ℕ) • u = 0 := by
  apply Pi.hom_ext
  intro n
  rw [Preadditive.nsmul_comp, zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (6 : ℕ) • Pi.π family n (u z) = (0 : ZMod 6)
  simp [nsmul_eq_mul]

private theorem scaled_input_cycle (u : integers ⟶ P) :
    ((3 : ℕ) • u) ≫ K.d 0 1 = 0 := by
  rw [K_d_first]
  change ((3 : ℕ) • u) ≫ ((2 : ℕ) • lowerShift) = 0
  rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, smul_smul,
    ← Preadditive.nsmul_comp, six_input_zero, zero_comp]

private theorem originalTuple_coordinate (n : ℕ) :
    originalTuple ≫ Pi.π family n = (3 : ℕ) • unitCoefficient := by
  simp only [originalTuple, Preadditive.nsmul_comp, allOnes_π]

private theorem changedTuple_coordinate_three : changedTuple ≫ Pi.π family 3 = 0 := by
  simp only [changedTuple, Preadditive.nsmul_comp, firstThreeOnes, Pi.lift_comp_π,
    if_neg (by decide : ¬ (3 < 3)), smul_zero]

private theorem three_unit_nonzero : (3 : ℕ) • unitCoefficient ≠ 0 := by
  intro h
  have hv := congrArg (fun f : integers ⟶ coefficient => f (1 : ℤ)) h
  change (3 : ℕ) • unitCoefficient (1 : ℤ) = (0 : ZMod 6) at hv
  rw [unitCoefficient_apply] at hv
  exact (by decide : (3 : ℕ) • (1 : ZMod 6) ≠ 0) hv

private theorem originalTuple_nonzero : originalTuple ≠ 0 := by
  intro h
  apply three_unit_nonzero
  rw [← originalTuple_coordinate 0, h, zero_comp]

private theorem tupleDifference_coordinate_three :
    tupleDifference ≫ Pi.π family 3 = (3 : ℕ) • unitCoefficient := by
  rw [tupleDifference, Preadditive.sub_comp, originalTuple_coordinate,
    changedTuple_coordinate_three, sub_zero]

private theorem tupleDifference_nonzero : tupleDifference ≠ 0 := by
  intro h
  apply three_unit_nonzero
  rw [← tupleDifference_coordinate_three, h, zero_comp]

private theorem tuples_same_depth_three :
    originalTuple ≫ (projection 3).f 0 = changedTuple ≫ (projection 3).f 0 := by
  simp only [originalTuple, changedTuple, countableProductPrefixProjection_f,
    chart, Iso.refl_hom, Category.id_comp, Preadditive.nsmul_comp]
  simpa only [Pi.finitePrefixProjection] using
    congrArg (fun f => (3 : ℕ) • f) same_prefix

private theorem tupleDifference_prefix_zero : tupleDifference ≫ (projection 3).f 0 = 0 := by
  rw [tupleDifference, Preadditive.sub_comp, tuples_same_depth_three, sub_self]

private theorem tupleDifference_cycle : tupleDifference ≫ K.d 0 1 = 0 := by
  simp only [tupleDifference, originalTuple, changedTuple, Preadditive.sub_comp,
    scaled_input_cycle, sub_self]

private def originalTailInput : integers ⟶ (tail 3).X 0 := by
  let h := prefixComponentExact 3 0
  letI := h.mono_f
  exact h.exact.lift tupleDifference tupleDifference_prefix_zero

private theorem originalTailInput_κ : originalTailInput ≫ (κ 3).f 0 = tupleDifference := by
  let h := prefixComponentExact 3 0
  letI := h.mono_f
  exact h.exact.lift_f tupleDifference tupleDifference_prefix_zero

private theorem originalTailInput_nonzero : originalTailInput ≠ 0 := by
  intro h
  apply tupleDifference_nonzero
  rw [← originalTailInput_κ, h, zero_comp]

private theorem originalTailInput_coordinate :
    originalTailInput ≫ (κ 3).f 0 ≫ Pi.π family 3 = (3 : ℕ) • unitCoefficient := by
  rw [← Category.assoc, originalTailInput_κ, tupleDifference_coordinate_three]

private theorem originalTailInput_cycle : originalTailInput ≫ (tail 3).d 0 1 = 0 := by
  letI : Mono ((κ 3).f 1) := (prefixComponentExact 3 1).mono_f
  apply (cancel_mono ((κ 3).f 1)).1
  rw [zero_comp, Category.assoc, ← (κ 3).comm 0 1, ← Category.assoc,
    originalTailInput_κ, tupleDifference_cycle]

private abbrev prefixDiagram := countableProductPrefixFunctor K X chart diagonal earlier rows
private abbrev prefixLimitIso := countableProductPrefixLimitIso K X chart diagonal earlier rows

private def completeMap : K ⟶ limit prefixDiagram :=
  limit.lift prefixDiagram (countableProductPrefixCone K X chart diagonal earlier rows)

@[reassoc]
private theorem completeMap_projection (z : OrderDual ℤ) :
    completeMap ≫ limit.π prefixDiagram z = projection (z : ℤ).toNat :=
  limit.lift_π _ z

private theorem completeMap_eq_inverse : completeMap = prefixLimitIso.inv := by
  apply (limit.isLimit prefixDiagram).hom_ext
  intro z
  exact (completeMap_projection z).trans
    (countableProductPrefixLimitIso_inv_projection K X chart diagonal earlier rows z).symm

private theorem originalComplex_reconstructed : completeMap ≫ prefixLimitIso.hom = 𝟙 K := by
  apply countableProductPrefixProjection_jointly_monic K X chart diagonal earlier rows
  intro z
  rw [Category.assoc, countableProductPrefixLimitIso_hom_projection,
    completeMap_projection, Category.id_comp]

private theorem completePoint_readback (u : integers ⟶ K.X 0) :
    (u ≫ completeMap.f 0) ≫ prefixLimitIso.hom.f 0 = u := by
  have hc := congrArg (fun f : K ⟶ K => f.f 0) originalComplex_reconstructed
  change completeMap.f 0 ≫ prefixLimitIso.hom.f 0 = 𝟙 (K.X 0) at hc
  rw [Category.assoc, hc, Category.comp_id]

private def tupleCone : Cone (prefixDiagram ⋙ eval C (.up ℕ) 0) where
  pt := integers
  π :=
    { app z := originalTuple ≫ (projection (z : ℤ).toNat).f 0
      naturality z z' f := by
        have hp := (countableProductPrefixCone K X chart diagonal earlier rows).w f
        have hf : (projection (z : ℤ).toNat).f 0 ≫ (prefixDiagram.map f).f 0 =
            (projection (z' : ℤ).toNat).f 0 := by
          simpa only [countableProductPrefixCone, countableProductPrefixProjectionNatTrans,
            comp_f] using congrArg (fun g : K ⟶ prefixDiagram.obj z' => g.f 0) hp
        change (𝟙 integers) ≫ (originalTuple ≫ (projection (z' : ℤ).toNat).f 0) =
          (originalTuple ≫ (projection (z : ℤ).toNat).f 0) ≫ (prefixDiagram.map f).f 0
        rw [Category.id_comp, Category.assoc, hf] }

private theorem tuple_product_reconstruction :
    countableProductPrefixComponentLift K X chart diagonal earlier rows 0 tupleCone =
      originalTuple :=
  (countableProductPrefixComponentLift_uniq K X chart diagonal earlier rows 0 tupleCone
    originalTuple (fun _ => rfl)).symm

private def limitTuple : integers ⟶ (limit prefixDiagram).X 0 := originalTuple ≫ completeMap.f 0
private def changedLimitTuple : integers ⟶ (limit prefixDiagram).X 0 :=
  changedTuple ≫ completeMap.f 0

private theorem completePoint_prefix (u : integers ⟶ K.X 0) (z : OrderDual ℤ) :
    (u ≫ completeMap.f 0) ≫ (limit.π prefixDiagram z).f 0 =
      u ≫ (projection (z : ℤ).toNat).f 0 := by
  have hp := congrArg (fun f : K ⟶ prefixDiagram.obj z => f.f 0) (completeMap_projection z)
  change completeMap.f 0 ≫ (limit.π prefixDiagram z).f 0 =
    (projection (z : ℤ).toNat).f 0 at hp
  rw [Category.assoc, hp]

private theorem completePoint_coordinate (u : integers ⟶ K.X 0) (n : ℕ) :
    (u ≫ completeMap.f 0) ≫
        (limit.π prefixDiagram (Int.ofNat (n + 1) : OrderDual ℤ)).f 0 ≫
        Pi.π (fun k : Fin (n + 1) => family k.val) (Fin.last n) = u ≫ Pi.π family n := by
  rw [← Category.assoc, completePoint_prefix]
  simp only [countableProductPrefixProjection_f, chart, Iso.refl_hom,
    Category.id_comp, Pi.finitePrefixProjection, Category.assoc, Pi.map'_comp_π,
    Category.comp_id, Fin.val_last]

private theorem limitTuple_nonzero : limitTuple ≠ 0 := by
  intro h
  apply originalTuple_nonzero
  rw [← completePoint_readback originalTuple]
  change limitTuple ≫ prefixLimitIso.hom.f 0 = 0
  rw [h, zero_comp]

private theorem limitTuple_unique (m : integers ⟶ (limit prefixDiagram).X 0)
    (hm : ∀ z : OrderDual ℤ, m ≫ (limit.π prefixDiagram z).f 0 =
      originalTuple ≫ (projection (z : ℤ).toNat).f 0) : m = limitTuple := by
  have hK : m ≫ prefixLimitIso.hom.f 0 = originalTuple := by
    have hu := countableProductPrefixComponentLift_uniq K X chart diagonal earlier rows 0
      tupleCone (m ≫ prefixLimitIso.hom.f 0) (fun z => by
        have hp := congrArg (fun f : limit prefixDiagram ⟶ prefixDiagram.obj z => f.f 0)
          (countableProductPrefixLimitIso_hom_projection K X chart diagonal earlier rows z)
        change prefixLimitIso.hom.f 0 ≫ (projection (z : ℤ).toNat).f 0 =
          (limit.π prefixDiagram z).f 0 at hp
        rw [Category.assoc, hp]
        exact hm z)
    simpa only [tuple_product_reconstruction] using hu
  letI : IsIso (prefixLimitIso.hom.f 0) :=
    inferInstanceAs (IsIso ((eval C (.up ℕ) 0).map prefixLimitIso.hom))
  apply (cancel_mono (prefixLimitIso.hom.f 0)).1
  exact hK.trans (completePoint_readback originalTuple).symm

private theorem limitTuples_same_depth_three :
    limitTuple ≫ (limit.π prefixDiagram (3 : OrderDual ℤ)).f 0 =
      changedLimitTuple ≫ (limit.π prefixDiagram (3 : OrderDual ℤ)).f 0 := by
  rw [limitTuple, changedLimitTuple, completePoint_prefix, completePoint_prefix]
  exact tuples_same_depth_three

private theorem limitTuples_different_depth_four :
    limitTuple ≫ (limit.π prefixDiagram (4 : OrderDual ℤ)).f 0 ≠
      changedLimitTuple ≫ (limit.π prefixDiagram (4 : OrderDual ℤ)).f 0 := by
  intro h
  have hp := congrArg (fun f : integers ⟶ (prefixDiagram.obj (4 : OrderDual ℤ)).X 0 =>
    f ≫ Pi.π (fun k : Fin 4 => family k.val) (Fin.last 3)) h
  simp only [Category.assoc] at hp
  change (originalTuple ≫ completeMap.f 0) ≫
      (limit.π prefixDiagram (4 : OrderDual ℤ)).f 0 ≫
      Pi.π (fun k : Fin 4 => family k.val) (Fin.last 3) =
    (changedTuple ≫ completeMap.f 0) ≫
      (limit.π prefixDiagram (4 : OrderDual ℤ)).f 0 ≫
      Pi.π (fun k : Fin 4 => family k.val) (Fin.last 3) at hp
  rw [completePoint_coordinate, completePoint_coordinate, originalTuple_coordinate,
    changedTuple_coordinate_three] at hp
  exact three_unit_nonzero hp

private abbrev originalScalar (n : ℕ) : K ⟶ K := n • 𝟙 K
private abbrev prefixScalar (n : ℕ) : prefixDiagram ⟶ prefixDiagram := n • 𝟙 prefixDiagram
private abbrev limitScalar (n : ℕ) : limit prefixDiagram ⟶ limit prefixDiagram :=
  limMap (prefixScalar n)

private theorem scalar_projection (n : ℕ) (z : OrderDual ℤ) :
    originalScalar n ≫ projection (z : ℤ).toNat =
      projection (z : ℤ).toNat ≫ (prefixScalar n).app z := by
  change (n • 𝟙 K) ≫ projection (z : ℤ).toNat =
    projection (z : ℤ).toNat ≫ (n • 𝟙 _)
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id]

private theorem completion_scalar_naturality (n : ℕ) :
    originalScalar n ≫ completeMap = completeMap ≫ limitScalar n := by
  apply (limit.isLimit prefixDiagram).hom_ext
  intro z
  simp only [Category.assoc]
  rw [completeMap_projection, limMap_π, ← Category.assoc, completeMap_projection]
  exact scalar_projection n z

private theorem reader_scalar_naturality (n : ℕ) :
    limitScalar n ≫ prefixLimitIso.hom = prefixLimitIso.hom ≫ originalScalar n := by
  apply countableProductPrefixProjection_jointly_monic K X chart diagonal earlier rows
  intro z
  simp only [Category.assoc]
  rw [countableProductPrefixLimitIso_hom_projection, limMap_π, scalar_projection,
    ← Category.assoc, countableProductPrefixLimitIso_hom_projection]

private theorem scaled_input_two (u : integers ⟶ P) :
    ((3 : ℕ) • u) ≫ (originalScalar 2).f 0 = 0 := by
  change ((3 : ℕ) • u) ≫ ((2 : ℕ) • 𝟙 P) = 0
  simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, smul_smul]
  exact six_input_zero u

private theorem scaled_input_three (u : integers ⟶ P) :
    ((3 : ℕ) • u) ≫ (originalScalar 3).f 0 = (3 : ℕ) • u := by
  change ((3 : ℕ) • u) ≫ ((3 : ℕ) • 𝟙 P) = (3 : ℕ) • u
  simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, smul_smul]
  change (6 + 3 : ℕ) • u = (3 : ℕ) • u
  rw [add_nsmul, six_input_zero, zero_add]

private theorem limitTuple_scalar_two : limitTuple ≫ (limitScalar 2).f 0 = 0 := by
  have hn := congrArg (fun f : K ⟶ limit prefixDiagram => f.f 0)
    (completion_scalar_naturality 2)
  change (originalScalar 2).f 0 ≫ completeMap.f 0 =
    completeMap.f 0 ≫ (limitScalar 2).f 0 at hn
  rw [limitTuple, Category.assoc, ← hn, ← Category.assoc, originalTuple,
    scaled_input_two, zero_comp]

private theorem limitTuple_scalar_three : limitTuple ≫ (limitScalar 3).f 0 = limitTuple := by
  have hn := congrArg (fun f : K ⟶ limit prefixDiagram => f.f 0)
    (completion_scalar_naturality 3)
  change (originalScalar 3).f 0 ≫ completeMap.f 0 =
    completeMap.f 0 ≫ (limitScalar 3).f 0 at hn
  rw [limitTuple, Category.assoc, ← hn, ← Category.assoc, originalTuple, scaled_input_three]

private theorem limitTuple_cycle : limitTuple ≫ (limit prefixDiagram).d 0 1 = 0 := by
  rw [limitTuple, Category.assoc, completeMap.comm 0 1, ← Category.assoc,
    originalTuple, scaled_input_cycle, zero_comp]

example : completeMap ≫ prefixLimitIso.hom = 𝟙 K := originalComplex_reconstructed

example : countableProductPrefixComponentLift K X chart diagonal earlier rows 0 tupleCone =
    originalTuple := tuple_product_reconstruction

example : limitTuple ≠ 0 ∧ limitTuple ≫ (limitScalar 2).f 0 = 0 :=
  ⟨limitTuple_nonzero, limitTuple_scalar_two⟩

example : limitTuple ≫ (limitScalar 3).f 0 = limitTuple := limitTuple_scalar_three

example : limitTuple ≫ (limit.π prefixDiagram (3 : OrderDual ℤ)).f 0 =
    changedLimitTuple ≫ (limit.π prefixDiagram (3 : OrderDual ℤ)).f 0 ∧
    limitTuple ≫ (limit.π prefixDiagram (4 : OrderDual ℤ)).f 0 ≠
      changedLimitTuple ≫ (limit.π prefixDiagram (4 : OrderDual ℤ)).f 0 :=
  ⟨limitTuples_same_depth_three, limitTuples_different_depth_four⟩

example : originalTailInput ≠ 0 ∧ originalTailInput ≫ (tail 3).d 0 1 = 0 :=
  ⟨originalTailInput_nonzero, originalTailInput_cycle⟩

example (m : integers ⟶ (limit prefixDiagram).X 0)
    (hm : ∀ z : OrderDual ℤ, m ≫ (limit.π prefixDiagram z).f 0 =
      originalTuple ≫ (projection (z : ℤ).toNat).f 0) : m = limitTuple :=
  limitTuple_unique m hm

end MathlibExtTest.CountableProductWindowConnectingZModSix
