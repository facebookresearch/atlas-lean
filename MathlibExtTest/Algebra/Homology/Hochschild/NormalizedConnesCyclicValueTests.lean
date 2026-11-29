/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricRegularNormalized
public import MathlibExt.Algebra.Homology.HomologicalComplex.ConcreteCycleClass
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Normalized Connes coordinates and nonzero cyclic classes

The matrix-ring probes detect the genuine quotient variables and the opposite signs of
normalized B₁. A scalar coefficient5 gives a real mixed cycle, an independently detected
homology class, and the native cyclic inclusion class. Normalization and carrier lifting
are checked on those classes; neither class is selected by a comparison inverse.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct BigOperators

namespace NormalizedConnesCyclicValueTests

private abbrev k := ZMod 6
private abbrev A := Matrix (Fin 2) (Fin 2) k
private abbrev Q := quotientCarrier k A
private def a : A := Matrix.single 0 1 1
private def b : A := Matrix.single 1 0 1
private def entry (i j : Fin 2) : A →ₗ[k] k := (LinearMap.proj j).comp (LinearMap.proj i)

private theorem unit_killed (i j : Fin 2) (h : i ≠ j) :
    unitSubmodule k A ≤ LinearMap.ker (entry i j) := by
  rw [unitSubmodule, Submodule.span_le]
  intro x hx
  obtain rfl := Set.mem_singleton_iff.1 hx
  change (1 : A) i j = 0
  simp [Matrix.one_apply, h]

private def qentry (i j : Fin 2) (h : i ≠ j) : Q →ₗ[k] k :=
  (unitSubmodule k A).liftQ (entry i j) (unit_killed i j h)
private theorem qentry_mk (i j : Fin 2) (h : i ≠ j) (x : A) :
    qentry i j h ((unitSubmodule k A).mkQ x) = x i j := rfl
private abbrev q01 := qentry 0 1 (by decide)
private abbrev q10 := qentry 1 0 (by decide)
private theorem q_one : (unitSubmodule k A).mkQ (1 : A) = 0 :=
  Submodule.Quotient.eq_zero_iff_mem.2 (one_mem_unitSubmodule k A)

private def test (n : ℕ) (c : A →ₗ[k] k) (f : Fin n → Q →ₗ[k] k) :
    normalizedChainLevel k A A n →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map c
    (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap f)))
private theorem test_tprod (n : ℕ) (c : A →ₗ[k] k) (f : Fin n → Q →ₗ[k] k)
    (m : A) (v : Fin n → Q) :
    test n c f (m ⊗ₜ[k] PiTensorProduct.tprod k v) = c m * ∏ i, f i (v i) := by
  rw [test, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul,
    PiTensorProduct.lift.tprod]
  rfl

private abbrev detect1 := test 1 (entry 1 1) (fun _ => q01)
private abbrev detectPlus := test 2 (entry 1 1) (fun i => if i = 0 then q01 else q10)
private abbrev detectMinus := test 2 (entry 1 1) (fun i => if i = 0 then q10 else q01)
private def x0 : normalizedChainLevel k A A 0 :=
  a ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i)
private def x1 : normalizedChainLevel k A A 1 :=
  a ⊗ₜ[k] PiTensorProduct.tprod k (fun _ => (unitSubmodule k A).mkQ b)
private def raw0 : chainLevel k A A 0 :=
  a ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i)

private theorem B0_value : detect1 (((normalizedMixedComplexModel k A).B 0).hom x0) = 1 := by
  rw [normalizedMixedComplexModel_B]
  dsimp only [x0]
  rw [normalizedBoundary_zero_tprod, test_tprod]
  norm_num [entry, qentry_mk, a, Matrix.single, Matrix.one_apply]

private theorem B1_values :
    detectPlus ((normalizedBoundary k A 1).hom x1) = 1 ∧
      detectMinus ((normalizedBoundary k A 1).hom x1) = (-1 : k) := by
  dsimp only [x1]
  rw [normalizedBoundary_one_tprod]
  constructor <;> rw [map_sub, test_tprod, test_tprod]
  all_goals norm_num [Fin.prod_univ_two, entry, qentry_mk, a, b,
    Matrix.single, Matrix.one_apply]

private abbrev U := ModuleCat.uliftFunctor.{1, 0} k
private abbrev p := normalizedProjection k A
private abbrev liftp := (U.mapHomologicalComplex (ComplexShape.down ℕ)).map p
private abbrev Bbar := (normalizedBoundaryHomotopyLift.{0, 0, 1} k A).hom 0 1
private abbrev Bfull := (connesBoundaryHomotopyLift.{0, 0, 1} k A).hom 0 1

-- The normalization quotient kills constants and retains a genuine off-diagonal entry.
example : (unitSubmodule k A).mkQ (1 : A) = 0 := q_one
example : (unitSubmodule k A).mkQ ((5 : k) • (1 : A)) = 0 := by
  rw [map_smul, q_one, smul_zero]
example : q01 ((unitSubmodule k A).mkQ a) = (1 : k) := by
  rw [qentry_mk]
  norm_num [a, Matrix.single]

example : detect1 (((normalizedMixedComplexModel k A).B 0).hom x0) = (1 : k) := B0_value
example : ((normalizedMixedComplexModel k A).B 0).hom x0 ≠ 0 := by
  intro h
  have hv := congrArg detect1 h
  rw [B0_value, map_zero] at hv
  exact one_ne_zero hv

example : detectPlus ((normalizedBoundary k A 1).hom x1) = (1 : k) ∧
    detectMinus ((normalizedBoundary k A 1).hom x1) = (-1 : k) := B1_values

-- This is the actual lifted Connes/normalization square on the supplied nonzero input.
example : Bbar.hom ((liftp.f 0).hom (ULift.up raw0)) =
    (liftp.f 1).hom (Bfull.hom (ULift.up raw0)) := by
  have h := ConcreteCategory.congr_hom
    (normalizedProjection_boundaryLift.{0, 0, 1} k A 0) (ULift.up raw0)
  exact h

-- Scalar regular coefficients give independently projected, nonzero degree-zero classes.
private abbrev M := connesMixedTotal k k
private abbrev MK := connesMixedBicomplex k k
private abbrev J := mixedLevelInclusion k k 0 0 0 rfl
private def five : chainLevel k k k 0 :=
  (5 : k) ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i)
private def scalar0 : chainLevel k k k 0 →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map LinearMap.id
    (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra k (Fin 0) k)))

private theorem scalar0_five : scalar0 five = 5 := by
  change TensorProduct.lid k k
    (TensorProduct.map (LinearMap.id : k →ₗ[k] k)
      (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra k (Fin 0) k))
        ((5 : k) ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i))) = _
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, PiTensorProduct.lift.tprod]
  simp

private theorem scalar_b1_zero : (bComplex k k).d 1 0 = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m t
  let F : TensorPower k 1 k →ₗ[k] chainLevel k k k 0 :=
    ((bComplex k k).d 1 0).hom.comp (TensorProduct.mk k k (TensorPower k 1 k) m)
  have hf : F = 0 := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change ((bComplex k k).d 1 0).hom (m ⊗ₜ[k] PiTensorProduct.tprod k v) = 0
    have hd := bComplex_d k k 0
    simp only [Fin.sum_univ_two, pow_zero, pow_one, one_zsmul, neg_one_zsmul] at hd
    have h := ConcreteCategory.congr_hom hd (m ⊗ₜ[k] PiTensorProduct.tprod k v)
    change ((bComplex k k).d 1 0).hom (m ⊗ₜ[k] PiTensorProduct.tprod k v) =
      (regularFace k k 0 0).hom (m ⊗ₜ[k] PiTensorProduct.tprod k v) -
        (regularFace k k 0 (Fin.last 1)).hom (m ⊗ₜ[k] PiTensorProduct.tprod k v) at h
    rw [regularFace_first_tprod, regularFace_last_tprod] at h
    have hv : hochschildDropFirst v = hochschildDropLast v := by
      funext i
      exact Fin.elim0 i
    simpa only [hv, mul_comm m (v 0), sub_self] using h
  exact DFunLike.congr_fun hf t

private theorem incoming_zero : M.d 1 0 = 0 := by
  apply connesMixedTotal_hom_ext k k 1
  intro p r hr
  have hp : p = 0 := by omega
  have hs : r = 1 := by omega
  subst p r
  rw [mixedInclusion_d_succ]
  simp only [if_pos rfl, scalar_b1_zero, zero_comp, zero_add, comp_zero]

private def scalarCell (p q : ℕ) (h : p + q = 0) :
    (MK.X p).X q ⟶ ModuleCat.of k k := by
  have hp : p = 0 := by omega
  have hq : q = 0 := by omega
  subst p q
  exact (ChainComplex.mixedColumnIso (bComplex k k) 0 0 0 rfl).hom ≫ ModuleCat.ofHom scalar0
private def coefficient0 : M.X 0 ⟶ ModuleCat.of k k := MK.totalDesc scalarCell
private theorem J_coefficient : J ≫ coefficient0 = ModuleCat.ofHom scalar0 := by
  dsimp only [J, coefficient0]
  unfold mixedLevelInclusion
  rw [Category.assoc, HomologicalComplex₂.ι_totalDesc]
  dsimp only [scalarCell]
  change (ChainComplex.mixedColumnIso (bComplex k k) 0 0 0 rfl).inv ≫
    ((ChainComplex.mixedColumnIso (bComplex k k) 0 0 0 rfl).hom ≫
      ModuleCat.ofHom scalar0) = _
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem point_value : coefficient0.hom (J.hom five) = 5 := by
  have h := ConcreteCategory.congr_hom J_coefficient five
  change coefficient0.hom (J.hom five) = scalar0 five at h
  exact h.trans scalar0_five

private theorem cycle0 (K : ChainComplex (ModuleCat.{0} k) ℕ) (x : K.X 0) :
    (K.sc 0).g x = 0 := by
  change (K.d 0 ((ComplexShape.down ℕ).next 0)).hom x = 0
  rw [ChainComplex.next_nat_zero, K.shape 0 0 (by decide)]
  rfl

private def fullClass : M.homology 0 :=
  HomologicalComplex.moduleCatCycleClass M 0 (J.hom five) (cycle0 M (J.hom five))
private abbrev πIso := M.isoHomologyπ 1 0 rfl incoming_zero
private def decodeClass : M.homology 0 ⟶ ModuleCat.of k k :=
  πIso.inv ≫ M.iCycles 0 ≫ coefficient0

private theorem fullClass_value : decodeClass.hom fullClass = 5 := by
  let z : M.cycles 0 := (M.sc 0).cyclesMk (J.hom five) (cycle0 M (J.hom five))
  have hc := ConcreteCategory.congr_hom
    (M.isoHomologyπ_hom_inv_id 1 0 rfl incoming_zero) z
  change πIso.inv.hom ((M.homologyπ 0).hom z) = z at hc
  have hv := congrArg (fun t : M.cycles 0 => coefficient0.hom ((M.iCycles 0).hom t)) hc
  change decodeClass.hom fullClass = coefficient0.hom ((M.iCycles 0).hom z) at hv
  have hi := HomologicalComplex.moduleCat_iCycles_cyclesMk M 0
    (J.hom five) (cycle0 M (J.hom five))
  exact hv.trans ((congrArg coefficient0.hom hi).trans point_value)

private theorem fullClass_ne_zero : fullClass ≠ 0 := by
  intro h
  have hv := congrArg decodeClass.hom h
  rw [fullClass_value, map_zero] at hv
  exact (by decide : (5 : k) ≠ 0) hv

private abbrev N := normalizedMixedTotal k k
private abbrev P := normalizedMixedTotalProjection k k
private abbrev eP := asIso (HomologicalComplex.homologyMap P 0)
private def normalClass : N.homology 0 := (HomologicalComplex.homologyMap P 0).hom fullClass
private abbrev C := cyclicTotal k k
private abbrev I := (cyclicBicomplex k k).ιTotal (ComplexShape.down ℕ) 0 0 0 rfl
private def cyclicClass : cyclicHomology k k 0 :=
  HomologicalComplex.moduleCatCycleClass C 0 (I.hom five) (cycle0 C (I.hom five))
private abbrev E := normalizedMixedCyclicHomologyIso k k 0

private theorem normalClass_ne_zero : normalClass ≠ 0 := by
  intro h
  apply fullClass_ne_zero
  have hc := congrArg eP.inv.hom h
  change eP.inv.hom (eP.hom.hom fullClass) = eP.inv.hom 0 at hc
  rw [ModuleCat.inv_hom_apply, map_zero] at hc
  exact hc

private theorem comparison_class : E.hom.hom normalClass = cyclicClass := by
  rw [normalizedMixedCyclicHomologyIso_hom]
  change (HomologicalComplex.homologyMap (mixedToCyclic k k) 0).hom
    (eP.inv.hom (eP.hom.hom fullClass)) = _
  rw [ModuleCat.inv_hom_apply]
  have h := HomologicalComplex.moduleCatCycleClass_naturality (mixedToCyclic k k) 0
    (J.hom five) (cycle0 M (J.hom five))
  have hi := ConcreteCategory.congr_hom (mixedToCyclic_ι_zero k k 0) five
  change ((mixedToCyclic k k).f 0).hom (J.hom five) = I.hom five at hi
  simpa only [fullClass, cyclicClass, hi] using h

private theorem cyclicClass_ne_zero : cyclicClass ≠ 0 := by
  intro h
  apply normalClass_ne_zero
  have hv := congrArg E.inv.hom (comparison_class.trans h)
  rw [ModuleCat.inv_hom_apply, map_zero] at hv
  exact hv

private abbrev eNormalLift := normalizedMixedHomologyLiftIso.{1} k k 0
private abbrev eCyclicLift := cyclicHomologyLiftIso.{1} k k 0
private abbrev eLift := normalizedMixedCyclicHomologyLiftIso.{1} k k 0
private def liftedNormalClass := eNormalLift.hom.hom (ULift.up normalClass)
private def liftedCyclicClass := eCyclicLift.hom.hom (ULift.up cyclicClass)

private theorem lifted_comparison : eLift.hom.hom liftedNormalClass = liftedCyclicClass := by
  have h := ConcreteCategory.congr_hom
    (normalizedMixedCyclicHomologyLiftIso_lift.{1} k k 0) (ULift.up normalClass)
  change eLift.hom.hom liftedNormalClass =
    eCyclicLift.hom.hom (ULift.up (E.hom.hom normalClass)) at h
  rw [comparison_class] at h
  exact h

-- The coefficient5 class is formed from the real mixed cycle and detected before comparison.
example : decodeClass.hom fullClass = (5 : k) := fullClass_value
example : normalClass ≠ 0 := normalClass_ne_zero
example : E.hom.hom normalClass = cyclicClass := comparison_class
example : cyclicClass ≠ 0 := cyclicClass_ne_zero

-- Independent carrier lifting retains those actual source and target classes.
example : eLift.hom.hom liftedNormalClass = liftedCyclicClass := lifted_comparison
example : liftedNormalClass ≠ 0 := by
  intro h
  have hc := congrArg eNormalLift.inv.hom h
  change eNormalLift.inv.hom (eNormalLift.hom.hom (ULift.up normalClass)) =
    eNormalLift.inv.hom 0 at hc
  rw [ModuleCat.inv_hom_apply, map_zero] at hc
  exact normalClass_ne_zero (congrArg ULift.down hc)

example : liftedCyclicClass ≠ 0 := by
  intro h
  have hc := congrArg eCyclicLift.inv.hom h
  change eCyclicLift.inv.hom (eCyclicLift.hom.hom (ULift.up cyclicClass)) =
    eCyclicLift.inv.hom 0 at hc
  rw [ModuleCat.inv_hom_apply, map_zero] at hc
  have hd := congrArg ULift.down hc
  apply cyclicClass_ne_zero
  exact hd

-- The symmetric normalized term is formed in its own quotient carrier.
private def symmetricFive : normalizedChainLevel k k k 0 :=
  (5 : k) ⊗ₜ[k] PiTensorProduct.tprod k
    (fun i : Fin 0 => (Fin.elim0 i : quotientCarrier k k))
private theorem scalar_five_quotient : (unitSubmodule k k).mkQ (5 : k) = 0 := by
  apply Submodule.Quotient.eq_zero_iff_mem.2
  simpa only [smul_eq_mul, mul_one] using
    (unitSubmodule k k).smul_mem (5 : k) (one_mem_unitSubmodule k k)
private theorem scalar_Connes_zero :
    (Symmetric.regularNormalizedConnes k k 0).hom symmetricFive = 0 := by
  have hb := DFunLike.congr_fun (Symmetric.regularNormalizedConnes_hom k k 0) symmetricFive
  have hn := normalizedBoundary_zero_tprod k k (5 : k)
  have ht : PiTensorProduct.tprod k (fun _ : Fin 1 => (0 : quotientCarrier k k)) = 0 :=
    (PiTensorProduct.tprod k).map_coord_zero 0 rfl
  rw [scalar_five_quotient, ht, TensorProduct.tmul_zero] at hn
  exact hb.trans hn

-- The regular comparison preserves coefficient5; its normalized Connes boundary kills constants.
example : ((Symmetric.regularNormalizedComplexIso k k).hom.f 0).hom symmetricFive =
    symmetricFive := by
  rw [Symmetric.regularNormalizedComplexIso_hom_f]
  rfl
example : (Symmetric.regularNormalizedConnes k k 0).hom symmetricFive = 0 := scalar_Connes_zero

end NormalizedConnesCyclicValueTests
