/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Homology.Double
import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingShiftDegree
import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingHomologyFunctorCoherence
import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingShiftProjection
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Signed splitting transport on integer complexes

The two-term integer complex ℤ → ℤ with identity differential in degrees 1 → 0
has a computed generalized inverse and a contracting homotopy. Odd chain shifts
multiply both the differential and inverse by −1; the unsigned inverse fails the
generalized-inverse identity. Replacing the identity differential by ×2 gives a
nonsplit complex.

Opposite-category components reverse the two indices. Reconstructing the resulting
cochain splitting recovers the same adjacent inverse, including its odd-shift sign.
A constant zero-differential complex has a nonzero complementary projector, so the
acyclicity hypothesis in the zero-projector theorem is necessary. A native universe
lift also exercises functor transport on a genuinely different coefficient carrier.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

namespace SplittingTransportTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private lemma edge : (ComplexShape.down ℤ).Rel (1 : ℤ) 0 := rfl
private abbrev K : ChainComplex C ℤ := HomologicalComplex.double (𝟙 Z) edge
private abbrev high : K.X 1 ≅ Z := HomologicalComplex.doubleXIso₀ (𝟙 Z) edge
private abbrev low : K.X 0 ≅ Z :=
  HomologicalComplex.doubleXIso₁ (𝟙 Z) edge (by decide)
private abbrev inverseEdge : K.X 0 ⟶ K.X 1 := low.hom ≫ high.inv

private lemma differential_edge : K.d 1 0 = high.hom ≫ low.inv := by
  simpa only [Category.id_comp] using
    HomologicalComplex.double_d (𝟙 Z) edge (by decide)

private def family (n : ℤ) : K.X n ⟶ K.X (n + 1) :=
  if hn : n = 0 then
    (K.XIsoOfEq hn).hom ≫ inverseEdge ≫
      (K.XIsoOfEq (show n + 1 = 1 by omega)).inv
  else 0

private lemma family_zero : family 0 = inverseEdge := by
  simp only [family, dite_eq_left rfl, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
  change inverseEdge ≫ 𝟙 (K.X 1) = inverseEdge
  exact Category.comp_id inverseEdge

private lemma family_law (n : ℤ) :
    K.d (n + 1) n = K.d (n + 1) n ≫ family n ≫ K.d (n + 1) n := by
  by_cases hn : n = 0
  · subst n
    change K.d 1 0 = K.d 1 0 ≫ family 0 ≫ K.d 1 0
    rw [family_zero, differential_edge]
    simp only [inverseEdge, Category.assoc, Iso.inv_hom_id_assoc]
  · rw [HomologicalComplex.double_d_eq_zero₁ (𝟙 Z) edge (n + 1) n hn]
    simp only [zero_comp, comp_zero]

private abbrev s : Splitting K :=
  ChainComplex.splittingOfDegreeOneHom K family family_law

private lemma splitting_edge : s.hom 0 1 = inverseEdge := by
  exact (ChainComplex.splittingOfDegreeOneHom_hom_succ K family family_law 0).trans
    family_zero

private lemma splitting_minus : s.hom (-1) 0 = 0 := by
  change s.hom (-1) ((-1 : ℤ) + 1) = 0
  rw [ChainComplex.splittingOfDegreeOneHom_hom_succ]
  simp [family]

private lemma splitting_above : s.hom 1 2 = 0 := by
  change s.hom 1 ((1 : ℤ) + 1) = 0
  rw [ChainComplex.splittingOfDegreeOneHom_hom_succ]
  simp [family]

private lemma next_int (n : ℤ) : (ComplexShape.down ℤ).next n = n - 1 :=
  (ComplexShape.down ℤ).next_eq' (by change n - 1 + 1 = n; omega)

private lemma prev_int (n : ℤ) : (ComplexShape.down ℤ).prev n = n + 1 :=
  (ComplexShape.down ℤ).prev_eq' (by rfl)

private def contraction : Homotopy (𝟙 K) 0 where
  hom := s.hom
  zero := s.zero
  comm n := by
    simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero]
    by_cases hn0 : n = 0
    · subst n
      change 𝟙 (K.X 0) =
        (K.d 0 ((ComplexShape.down ℤ).next 0) ≫
          s.hom ((ComplexShape.down ℤ).next 0) 0) +
        (s.hom 0 ((ComplexShape.down ℤ).prev 0) ≫
          K.d ((ComplexShape.down ℤ).prev 0) 0)
      rw [next_int, prev_int]
      change 𝟙 (K.X 0) = K.d 0 (-1) ≫ s.hom (-1) 0 + s.hom 0 1 ≫ K.d 1 0
      rw [splitting_minus, splitting_edge, differential_edge]
      simp only [inverseEdge, comp_zero, zero_add, Category.assoc,
        Iso.inv_hom_id_assoc, Iso.hom_inv_id]
    · by_cases hn1 : n = 1
      · subst n
        change 𝟙 (K.X 1) =
          (K.d 1 ((ComplexShape.down ℤ).next 1) ≫
            s.hom ((ComplexShape.down ℤ).next 1) 1) +
          (s.hom 1 ((ComplexShape.down ℤ).prev 1) ≫
            K.d ((ComplexShape.down ℤ).prev 1) 1)
        rw [next_int, prev_int]
        change 𝟙 (K.X 1) = K.d 1 0 ≫ s.hom 0 1 + s.hom 1 2 ≫ K.d 2 1
        rw [splitting_above, splitting_edge, differential_edge]
        simp only [inverseEdge, zero_comp, add_zero, zero_add, Category.assoc,
          Iso.inv_hom_id_assoc, Iso.hom_inv_id]
      · exact (HomologicalComplex.isZero_double_X (𝟙 Z) edge n hn1 hn0).eq_of_src _ _

private lemma acyclic : K.Acyclic := acyclic_of_homotopy_id_zero contraction

private lemma projector_zero : s.normalizedHomologyProjector = 0 :=
  s.normalizedHomologyProjector_eq_zero acyclic

private lemma inverse_coordinate : low.inv ≫ s.hom 0 1 ≫ high.hom = 𝟙 Z := by
  rw [splitting_edge]
  simp only [inverseEdge, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

private lemma differential_coordinate : high.inv ≫ K.d 1 0 ≫ low.hom = 𝟙 Z := by
  rw [differential_edge]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

private abbrev shifted := (ChainComplex.nativeShift C 1).obj K

private lemma shifted_inverse_coordinate :
    low.inv ≫ (s.chainShift 1).hom 1 2 ≫ high.hom = -(𝟙 Z) := by
  change low.inv ≫ ((1 : ℤ).negOnePow • s.hom 0 1) ≫ high.hom = -(𝟙 Z)
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, inverse_coordinate]
  simp

private lemma shifted_differential_coordinate :
    high.inv ≫ shifted.d 2 1 ≫ low.hom = -(𝟙 Z) := by
  change high.inv ≫ ((1 : ℤ).negOnePow • K.d 1 0) ≫ low.hom = -(𝟙 Z)
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, differential_coordinate]
  simp

private lemma unsigned_edge :
    shifted.d 2 1 ≫ s.hom 0 1 ≫ shifted.d 2 1 = K.d 1 0 := by
  change ((1 : ℤ).negOnePow • K.d 1 0) ≫ s.hom 0 1 ≫
    ((1 : ℤ).negOnePow • K.d 1 0) = K.d 1 0
  simpa only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
    Int.units_mul_self, one_smul] using s.d_h_d 1 0

example : (low.inv ≫ s.hom 0 1 ≫ high.hom).hom (7 : ℤ) = 7 := by
  rw [inverse_coordinate]
  rfl

example : (s.chainShift 1).hom 1 2 = (1 : ℤ).negOnePow • s.hom 0 1 := rfl

example : (low.inv ≫ (s.chainShift 1).hom 1 2 ≫ high.hom).hom (7 : ℤ) = -7 := by
  rw [shifted_inverse_coordinate]
  rfl

example : (high.inv ≫ shifted.d 2 1 ≫ low.hom).hom (7 : ℤ) = -7 := by
  rw [shifted_differential_coordinate]
  rfl

example : shifted.d 2 1 ≫ s.hom 0 1 ≫ shifted.d 2 1 ≠ shifted.d 2 1 := by
  intro h
  have hc : high.inv ≫ (shifted.d 2 1 ≫ s.hom 0 1 ≫ shifted.d 2 1) ≫ low.hom =
      high.inv ≫ shifted.d 2 1 ≫ low.hom :=
    congrArg (fun f : K.X 1 ⟶ K.X 0 => high.inv ≫ f ≫ low.hom) h
  have hu : high.inv ≫ (shifted.d 2 1 ≫ s.hom 0 1 ≫ shifted.d 2 1) ≫ low.hom = 𝟙 Z :=
    (congrArg (fun f : K.X 1 ⟶ K.X 0 => high.inv ≫ f ≫ low.hom)
      unsigned_edge).trans differential_coordinate
  have hi : (𝟙 Z) = -(𝟙 Z) := hu.symm.trans (hc.trans shifted_differential_coordinate)
  have hv := congrArg (fun f : Z ⟶ Z => f.hom (7 : ℤ)) hi
  norm_num at hv

example : IsSplitExact K := ⟨⟨s⟩, acyclic⟩
example : s.op.unop = s := s.unop_op

example : (low.inv ≫ (s.op.hom 1 0).unop ≫ high.hom).hom (7 : ℤ) = 7 := by
  change (low.inv ≫ s.hom 0 1 ≫ high.hom).hom (7 : ℤ) = 7
  rw [inverse_coordinate]
  rfl

example : s.op.hom 0 1 = 0 := by
  rw [s.op_hom]
  rw [s.zero 1 0 (by change ¬ (1 : ℤ) + 1 = 0; decide), op_zero]

private abbrev reconstructed : Splitting K.op :=
  CochainComplex.splittingOfDegreeMinusOneHom K.op
    (fun n => s.op.hom (n + 1) n) (fun n => (s.op.d_h_d n (n + 1)).symm)

private lemma reconstruction : reconstructed = s.op :=
  CochainComplex.splittingOfDegreeMinusOneHom_ofSplitting K.op s.op

example : reconstructed = s.op := reconstruction

example : reconstructed.hom 1 0 = s.op.hom 1 0 :=
  CochainComplex.splittingOfDegreeMinusOneHom_hom_succ K.op
    (fun n => s.op.hom (n + 1) n) (fun n => (s.op.d_h_d n (n + 1)).symm) 0

example : (low.inv ≫ ((reconstructed.cochainShift 1).hom 0 (-1)).unop ≫ high.hom).hom
    (7 : ℤ) = -7 := by
  have h : low.inv ≫ ((reconstructed.cochainShift 1).hom 0 (-1)).unop ≫ high.hom =
      -(𝟙 Z) := by
    rw [reconstruction]
    change low.inv ≫ ((1 : ℤ).negOnePow • s.hom 0 1) ≫ high.hom = -(𝟙 Z)
    simp only [Linear.comp_units_smul, Linear.units_smul_comp, inverse_coordinate]
    simp
  rw [h]
  rfl

example : s.normalizedHomologyProjector = 0 := projector_zero

example : (s.chainShift 1).normalizedHomologyProjector = 0 := by
  rw [← s.normalizedHomologyProjector_chainShift 1, projector_zero]
  simp

private abbrev two := (2 : ℤ) • (𝟙 Z)
private abbrev nonsplit : ChainComplex C ℤ := HomologicalComplex.double two edge
private abbrev high2 : nonsplit.X 1 ≅ Z := HomologicalComplex.doubleXIso₀ two edge
private abbrev low2 : nonsplit.X 0 ≅ Z :=
  HomologicalComplex.doubleXIso₁ two edge (by decide)

example : ¬ IsSplit nonsplit := by
  rintro ⟨t⟩
  let g : Z ⟶ Z := low2.inv ≫ t.hom 0 1 ≫ high2.hom
  have h := congrArg
    (fun f : nonsplit.X 1 ⟶ nonsplit.X 0 => high2.inv ≫ f ≫ low2.hom) (t.d_h_d 1 0)
  rw [HomologicalComplex.double_d two edge (by decide)] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h
  change two ≫ g ≫ two = two at h
  have hv := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) h
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zsmul, LinearMap.comp_apply,
    LinearMap.smul_apply] at hv
  change (2 : ℤ) * g.hom 2 = 2 at hv
  have hg : g.hom (2 : ℤ) = 2 * g.hom (1 : ℤ) := by
    simpa only [smul_eq_mul, mul_one] using g.hom.map_smul (2 : ℤ) (1 : ℤ)
  rw [hg] at hv
  omega

private def plain : ChainComplex C ℤ where
  X _ := Z
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

private def plainXIso (n : ℤ) : plain.X n ≅ Z := eqToIso (by rfl)

private abbrev plainShift := (ChainComplex.nativeShift C 1).obj plain
private def plainShiftXIso : plainShift.X 1 ≅ Z :=
  ChainComplex.nativeShiftObjXIso plain 1 1 ≪≫ plainXIso ((1 : ℤ) - 1)

private def plainSplit : Splitting plain where
  hom _ _ := 0
  zero _ _ _ := rfl
  d_h_d _ _ := by simp [plain]

private lemma plain_normalize (i j : ℤ) : plainSplit.normalize.hom i j = 0 := by
  simp [Splitting.normalize_hom, Splitting.reflexive_hom, plainSplit]

private lemma plain_projector :
    plainSplit.normalizedHomologyProjector.f 0 = 𝟙 (plain.X 0) := by
  rw [Splitting.normalizedHomologyProjector_f]
  change 𝟙 (plain.X 0) - (plain.d 0 ((ComplexShape.down ℤ).next 0) ≫
    plainSplit.normalize.hom ((ComplexShape.down ℤ).next 0) 0 +
    plainSplit.normalize.hom 0 ((ComplexShape.down ℤ).prev 0) ≫
      plain.d ((ComplexShape.down ℤ).prev 0) 0) = 𝟙 (plain.X 0)
  rw [plain_normalize, plain_normalize]
  simp

private lemma plain_coordinate :
    (plainXIso 0).inv ≫ plainSplit.normalizedHomologyProjector.f 0 ≫
      (plainXIso 0).hom = 𝟙 Z := by
  rw [plain_projector]
  simp only [Category.id_comp, Iso.inv_hom_id]

example : ((plainXIso 0).inv ≫ plainSplit.normalizedHomologyProjector.f 0 ≫
    (plainXIso 0).hom).hom (7 : ℤ) = 7 := by
  rw [plain_coordinate]
  rfl

example : plainSplit.normalizedHomologyProjector ≠ 0 := by
  intro h
  have hc : (𝟙 Z) = 0 := plain_coordinate.symm.trans
    ((congrArg (fun f : plain ⟶ plain =>
      (plainXIso 0).inv ≫ f.f 0 ≫ (plainXIso 0).hom) h).trans (by simp))
  have hv := congrArg (fun f : Z ⟶ Z => f.hom (7 : ℤ)) hc
  norm_num at hv

private lemma plain_shift_projector :
    (plainSplit.chainShift 1).normalizedHomologyProjector.f 1 = 𝟙 (plainShift.X 1) := by
  rw [← plainSplit.normalizedHomologyProjector_chainShift 1]
  simp only [ChainComplex.nativeShift_map_f]
  change plainSplit.normalizedHomologyProjector.f 0 = 𝟙 (plain.X 0)
  exact plain_projector

example : (plainShiftXIso.inv ≫ (plainSplit.chainShift 1).normalizedHomologyProjector.f 1 ≫
    plainShiftXIso.hom).hom (7 : ℤ) = 7 := by
  rw [plain_shift_projector]
  simp only [Category.id_comp, Iso.inv_hom_id]
  rfl

private abbrev F := ModuleCat.uliftFunctor.{1, 0} ℤ

example : (F.map (low.inv ≫ s.hom 0 1 ≫ high.hom)).hom (ULift.up (7 : ℤ)) =
    ULift.up (7 : ℤ) := by
  rw [inverse_coordinate, F.map_id]
  rfl

example : (s.map F).op = s.op.map F.op := s.map_op F

example : (s.map F).normalizedHomologyProjector = 0 := by
  rw [← s.normalizedHomologyProjector_map F, projector_zero]
  simp

example : (s.op.cochainShift 1).cyclesRetraction 0 ≫
    (CochainComplex.shiftCyclesIso K.op 1 0).hom = s.op.cyclesRetraction 1 :=
  s.op.cochainShift_cyclesRetraction 1 0

example : F.map (s.cyclesRetraction 0 ≫ K.homologyπ 0 ≫ s.homologyInclusionComponent 0) =
    (s.map F).cyclesRetraction 0 ≫
      ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K).homologyπ 0 ≫
        (s.map F).homologyInclusionComponent 0 :=
  s.pointwiseHomologyProjectionInclusion_map F 0

end SplittingTransportTests
