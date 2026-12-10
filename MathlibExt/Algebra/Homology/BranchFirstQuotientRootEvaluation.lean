/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.BranchFiniteQuotientCycles

/-!
# An independent evaluator of the original first-quotient root

The original leading product coordinate kills every incoming differential
and the actual next-tail inclusion. The native single-complex and cokernel
universal properties therefore give a map from the actual first quotient.
Its zeroth cohomology evaluator uses the native homology cokernel directly.
The original shared-root class evaluates to the original nonzero root.
No infinity-page or convergence result is supplied to the construction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

universe u

namespace LinearMap.FiniteBranchBackwardLifts

variable (k : Type u) [Field k]

private theorem precedingRootCell_isZero :
    IsZero (unop (((branchProductBicomplex k).X (-1)).X 0)) := by
  have hz := HomologicalComplex.unboundedDiskCochainComplex_component_isZero_outside
    (branchModule k) (ModuleCat.ofHom (step k)) 1 0 (by omega) (by omega)
  have hf : IsZero ((forget₂ (ModuleCat.{u} k) Ab.{u}).obj
      (((branchDiskSource k).X (-1)).X 0)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    have h := congrArg (fun f => (forget₂ (ModuleCat.{u} k) Ab.{u}).map f)
      ((IsZero.iff_id_eq_zero _).mp hz)
    simpa only [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] using h
  exact hf.of_iso (CochainComplex.alternatingProductCellNatIso (branchDiskSource k) (-1) 0)

/-- The evaluator retains the actual original leading product coordinate. -/
def branchTotalDegreeRoot : ((branchProductBicomplex k).dualResolutionTail 0).X 0 ⟶
    branchGroup k :=
  (branchProductBicomplex k).dualResolutionTailDegreeProjection 0 0 0 0 (by omega) ≫
    (branchProductLowCellIso k 0).hom

/-- Both original incoming coordinates of the total differential at
the leading cell vanish: one has a zero disk cell, the other is below
the actual resolution cutoff. -/
@[reassoc]
theorem branchTotalDegreeRoot_incoming_zero :
    ((branchProductBicomplex k).dualResolutionTail 0).d (-1) 0 ≫
      branchTotalDegreeRoot k = 0 := by
  let K := branchProductBicomplex k
  have hp : K.dualResolutionTailDegreeProjection 0 (-1) 0 (-1) (by omega) = 0 :=
    (precedingRootCell_isZero k).eq_of_tgt _ _
  rw [branchTotalDegreeRoot, ← Category.assoc]
  change ((K.dualResolutionTail 0).d (-1) 0 ≫
      K.dualResolutionTailDegreeProjection 0 0 0 0 (by omega)) ≫
        (branchProductLowCellIso k 0).hom = 0
  rw [K.dualResolutionTailDegreeProjection_d 0 0 0 (-1) (by omega), hp,
    K.dualResolutionTailDegreeProjection_eq_zero 0 0 (-1) (-1) (by omega) (by omega)]
  simp only [zero_comp, smul_zero, add_zero]

/-- The actual total-to-single map is earned from the original
incoming-differential equation. -/
def branchTotalRootEvaluation : (branchProductBicomplex k).dualResolutionTail 0 ⟶
    (HomologicalComplex.single Ab.{u} (.up ℤ) 0).obj (branchGroup k) :=
  HomologicalComplex.mkHomToSingle (branchTotalDegreeRoot k) (by
    intro i hi
    obtain rfl : i = -1 := by
      change i + 1 = 0 at hi
      omega
    exact branchTotalDegreeRoot_incoming_zero k)

/-- Its degree-zero chart is exactly the actual leading coordinate. -/
@[reassoc]
theorem branchTotalRootEvaluation_f_zero :
    (branchTotalRootEvaluation k).f 0 ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (branchGroup k)).hom =
      branchTotalDegreeRoot k := by
  rw [branchTotalRootEvaluation, HomologicalComplex.mkHomToSingle_f, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The actual next tail is killed by that evaluator, since its
original leading coordinate is below the cutoff. -/
@[reassoc]
theorem branchTotalRootEvaluation_next_tail_zero :
    (branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega) ≫
      branchTotalRootEvaluation k = 0 := by
  apply HomologicalComplex.to_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply]
  apply (cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (branchGroup k)).hom).mp
  rw [Category.assoc, branchTotalRootEvaluation_f_zero, zero_comp]
  change ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega)).f 0 ≫
    ((branchProductBicomplex k).dualResolutionTailDegreeProjection 0 0 0 0 (by omega) ≫
      (branchProductLowCellIso k 0).hom) = 0
  rw [← Category.assoc,
    (branchProductBicomplex k).dualResolutionTailDegreeProjection_naturality
      0 (0 + 1) 0 0 0 (by omega) (by omega),
    (branchProductBicomplex k).dualResolutionTailDegreeProjection_eq_zero
      (0 + 1) 0 0 0 (by omega) (by omega), zero_comp]

/-- The native cokernel descent supplies an actual map from the
original first product-tail quotient to the original single complex. -/
def branchFirstQuotientRootEvaluation :
    (branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 1 (by omega) ⟶
      (HomologicalComplex.single Ab.{u} (.up ℤ) 0).obj (branchGroup k) :=
  cokernel.desc ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega))
    (branchTotalRootEvaluation k) (branchTotalRootEvaluation_next_tail_zero k)

/-- Descent preserves the actual original quotient projection. -/
@[reassoc]
theorem branchFirstQuotientRootEvaluation_π :
    cokernel.π ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega)) ≫
      branchFirstQuotientRootEvaluation k = branchTotalRootEvaluation k :=
  cokernel.π_desc _ _ _

/-- The actual first-quotient degree-zero evaluator. -/
def branchFirstQuotientDegreeRoot :
    ((branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 1 (by omega)).X 0 ⟶
      branchGroup k :=
  (branchFirstQuotientRootEvaluation k).f 0 ≫
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (branchGroup k)).hom

/-- Its original degreewise quotient-projection law. -/
@[reassoc]
theorem branchFirstQuotientDegreeRoot_π :
    (cokernel.π ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega))).f 0 ≫
      branchFirstQuotientDegreeRoot k = branchTotalDegreeRoot k := by
  change _ ≫ ((branchFirstQuotientRootEvaluation k).f 0 ≫ _) = _
  rw [← Category.assoc, ← HomologicalComplex.comp_f,
    branchFirstQuotientRootEvaluation_π, branchTotalRootEvaluation_f_zero]

/-- Incoming first-quotient boundaries are killed by the actual
native chain map and the zero single-complex differential. -/
@[reassoc]
theorem branchFirstQuotientDegreeRoot_incoming_zero :
    ((branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 1 (by omega)).d (-1) 0 ≫
      branchFirstQuotientDegreeRoot k = 0 := by
  change _ ≫ ((branchFirstQuotientRootEvaluation k).f 0 ≫ _) = _
  rw [← Category.assoc, ← (branchFirstQuotientRootEvaluation k).comm (-1) 0,
    HomologicalComplex.single_obj_d, comp_zero, zero_comp]

/-- The actual zeroth-cohomology evaluator uses the native homology
cokernel, with the original cycle inclusion and no supplied homology iso. -/
def branchFirstQuotientHomologyRoot :
    ((branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 1 (by omega)).homology 0 ⟶
      branchGroup k := by
  let Q := (branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 1 (by omega)
  exact (Q.sc 0).descHomology (Q.iCycles 0 ≫ branchFirstQuotientDegreeRoot k) (by
    rw [← Category.assoc, ShortComplex.toCycles_i]
    change Q.dTo 0 ≫ branchFirstQuotientDegreeRoot k = 0
    rw [Q.dTo_eq (CochainComplex.prev ℤ 0), Category.assoc,
      branchFirstQuotientDegreeRoot_incoming_zero, comp_zero])

/-- The evaluator retains the original homology projection and cycle. -/
@[reassoc]
theorem branchFirstQuotientHomologyRoot_π :
    ((branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 1 (by omega)).homologyπ 0 ≫
      branchFirstQuotientHomologyRoot k =
    ((branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 1 (by omega)).iCycles 0 ≫
      branchFirstQuotientDegreeRoot k :=
  ShortComplex.π_descHomology _ _ _

/-- The original shared-root class evaluates to the original root one. -/
theorem branchFirstQuotientHomologyRoot_class :
    branchFirstQuotientHomologyRoot k (branchFiniteQuotientClass k 0) = root k 1 := by
  have h := ConcreteCategory.congr_hom (branchFirstQuotientHomologyRoot_π k)
    (branchFiniteQuotientCycle k 0)
  change branchFirstQuotientHomologyRoot k (branchFiniteQuotientClass k 0) =
    branchFirstQuotientDegreeRoot k
      (((branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 1 (by omega)).iCycles 0
        (branchFiniteQuotientCycle k 0)) at h
  rw [branchFiniteQuotientCycle_i] at h
  rw [h]
  change (branchFirstQuotientDegreeRoot k)
    ((cokernel.π ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega))).f 0
      (branchPartialTotalElement k 0)) = root k 1
  have he := ConcreteCategory.congr_hom (branchFirstQuotientDegreeRoot_π k)
    (branchPartialTotalElement k 0)
  change (branchFirstQuotientDegreeRoot k)
      ((cokernel.π ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega))).f 0
        (branchPartialTotalElement k 0)) =
    branchTotalDegreeRoot k (branchPartialTotalElement k 0) at he
  rw [he]
  change (branchProductLowCellIso k 0).hom
    ((branchProductBicomplex k).dualResolutionTailDegreeProjection 0 0 0 0 (by omega)
      (branchPartialTotalElement k 0)) = root k 1
  rw [branchPartialTotalElement_root]
  simpa only [ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (branchProductLowCellIso k 0).inv_hom_id (root k 1)

/-- The actual original first-quotient cohomology class is nonzero,
as detected by the independently constructed original root evaluator. -/
theorem branchFiniteQuotientClass_zero_ne_zero : branchFiniteQuotientClass k 0 ≠ 0 := by
  intro h
  have he := branchFirstQuotientHomologyRoot_class k
  rw [h, map_zero] at he
  exact one_ne_zero (congrArg Prod.fst he.symm)

end LinearMap.FiniteBranchBackwardLifts
