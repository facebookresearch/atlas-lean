/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.MixedBicomplex
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.NormalizedMixedBicomplex.Comparison
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Noncommutative Connes and mixed-total coordinates

For A = Mat₂(ZMod 6), B₀(E₀₁) is detected by coefficient entry11 and tail entry01, with
value1. The Hochschild boundary of E₀₁⊗E₁₀ has diagonal00 coordinate1. Its p=1 stored
vertical map has coordinate−1; the actual totalization ε factor restores+1.

A nonzero coefficient5 in the (1,1) mixed cell is retained by mixed→cyclic→even and by
the supported inclusion after lifting module carriers to Type1.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct BigOperators

namespace ConnesMixedCyclicValueTests

private abbrev k := ZMod 6
private abbrev A := Matrix (Fin 2) (Fin 2) k
private abbrev K := connesMixedBicomplex k A
private abbrev Total := connesMixedTotal k A
private def e01 : A := Matrix.single 0 1 1
private def e10 : A := Matrix.single 1 0 1
private def e00 : A := Matrix.single 0 0 1
private def entry (i j : Fin 2) : A →ₗ[k] k :=
  (LinearMap.proj j : (Fin 2 → k) →ₗ[k] k).comp
    (LinearMap.proj i : A →ₗ[k] (Fin 2 → k))
private def tailCoordinate (n : ℕ) (i j : Fin 2) : TensorPower k n A →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap
    (fun _ => entry i j))

private theorem entry_apply (i j : Fin 2) (m : A) : entry i j m = m i j := by
  rfl

private theorem tail_tprod (n : ℕ) (i j : Fin 2) (a : Fin n → A) :
    tailCoordinate n i j (PiTensorProduct.tprod k a) = ∏ t, a t i j := by
  rw [tailCoordinate, PiTensorProduct.lift.tprod]
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  rfl

private def detector0 : NonUnital.chainLevel k A A 0 →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp
    (TensorProduct.map (entry 0 0) (tailCoordinate 0 0 0))
private def detector1 : NonUnital.chainLevel k A A 1 →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp
    (TensorProduct.map (entry 1 1) (tailCoordinate 1 0 1))

private theorem detector0_tprod (m : A) (a : Fin 0 → A) :
    detector0 (m ⊗ₜ[k] PiTensorProduct.tprod k a) = m 0 0 := by
  change TensorProduct.lid k k
    (TensorProduct.map (entry 0 0) (tailCoordinate 0 0 0)
      (m ⊗ₜ[k] PiTensorProduct.tprod k a)) = _
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, tail_tprod]
  simp [entry_apply]

private theorem detector1_tprod (m a : A) :
    detector1 (m ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => a)) = m 1 1 * a 0 1 := by
  change TensorProduct.lid k k
    (TensorProduct.map (entry 1 1) (tailCoordinate 1 0 1)
      (m ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => a))) = _
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, tail_tprod]
  simp [entry_apply, smul_eq_mul]

private def x0 : NonUnital.chainLevel k A A 0 :=
  e01 ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i)
private def x1 : NonUnital.chainLevel k A A 1 :=
  e01 ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => e10)
private def y0 : NonUnital.chainLevel k A A 0 :=
  e00 ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i)
private def y5 : NonUnital.chainLevel k A A 0 := (5 : k) • y0

private theorem B0_value : detector1 (((connesMixedComplexModel k A).B 0).hom x0) = 1 := by
  rw [connesMixedComplexModel_B]
  change detector1 ((connesBoundary k A 0).hom
    (e01 ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i))) = _
  rw [connesBoundary_zero_tprod, map_add, detector1_tprod, detector1_tprod]
  norm_num [e01, Matrix.single, Matrix.one_apply]

private theorem b1_value : detector0 (((bComplex k A).d 1 0).hom x1) = 1 := by
  have hd : (bComplex k A).d 1 0 =
      regularFace k A 0 0 - regularFace k A 0 (Fin.last 1) := by
    have h : (bComplex k A).d 1 0 =
        ∑ i : Fin 2, (-1 : ℤ) ^ i.val • regularFace k A 0 i :=
      NonUnital.bComplex_d k A 0
    rw [Fin.sum_univ_two] at h
    change (bComplex k A).d 1 0 =
      (1 : ℤ) • regularFace k A 0 0 +
        (-1 : ℤ) • regularFace k A 0 (Fin.last 1) at h
    simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using h
  have h := ConcreteCategory.congr_hom hd x1
  change ((bComplex k A).d 1 0).hom x1 =
    (regularFace k A 0 0).hom x1 - (regularFace k A 0 (Fin.last 1)).hom x1 at h
  dsimp only [x1] at h
  rw [regularFace_first_tprod, regularFace_last_tprod] at h
  have hv := congrArg detector0 h
  rw [map_sub, detector0_tprod, detector0_tprod] at hv
  norm_num [e01, e10, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two] at hv
  exact hv

private abbrev sourceIso : (K.X 1).X 2 ≅ NonUnital.chainLevel k A A 1 :=
  connesMixedCellIso k A 1 2 (by decide)
private abbrev targetIso : (K.X 1).X 1 ≅ NonUnital.chainLevel k A A 0 :=
  connesMixedBottomIso k A 1
private def storedVertical : NonUnital.chainLevel k A A 1 ⟶ NonUnital.chainLevel k A A 0 :=
  sourceIso.inv ≫ (K.X 1).d 2 1 ≫ targetIso.hom
private def totalVertical : NonUnital.chainLevel k A A 1 ⟶ NonUnital.chainLevel k A A 0 :=
  sourceIso.inv ≫ ((ComplexShape.down ℕ).ε 1 • (K.X 1).d 2 1) ≫ targetIso.hom

private theorem totalVertical_eq_b : totalVertical = (bComplex k A).d 1 0 := by
  have hc : (ComplexShape.down ℕ).ε 1 • (K.X 1).d 2 1 =
      sourceIso.hom ≫ (bComplex k A).d 1 0 ≫ targetIso.inv := by
    change (ComplexShape.down ℕ).ε 1 • (K.X 1).d 2 1 =
      (ChainComplex.mixedColumnIso (bComplex k A) 1 1 2 rfl).hom ≫
        (bComplex k A).d 1 0 ≫
          (ChainComplex.mixedColumnIso (bComplex k A) 1 0 1 rfl).inv
    exact connesMixedTotal_vertical k A 1 0
  change sourceIso.inv ≫ ((ComplexShape.down ℕ).ε 1 • (K.X 1).d 2 1) ≫
    targetIso.hom = _
  calc
    _ = sourceIso.inv ≫ (sourceIso.hom ≫ (bComplex k A).d 1 0 ≫ targetIso.inv) ≫
        targetIso.hom := congrArg (fun f => sourceIso.inv ≫ f ≫ targetIso.hom) hc
    _ = (bComplex k A).d 1 0 := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

private theorem totalVertical_eq_neg : totalVertical = -storedVertical := by
  change sourceIso.inv ≫ ((ComplexShape.down ℕ).ε 1 • (K.X 1).d 2 1) ≫ targetIso.hom =
    -(sourceIso.inv ≫ (K.X 1).d 2 1 ≫ targetIso.hom)
  rw [ComplexShape.ε_down_ℕ, pow_one]
  change sourceIso.inv ≫ ((-1 : ℤ) • (K.X 1).d 2 1) ≫ targetIso.hom = _
  simp only [neg_one_zsmul, comp_neg, neg_comp]

private theorem stored_value : detector0 (storedVertical.hom x1) = (-1 : k) := by
  have h := ConcreteCategory.congr_hom (totalVertical_eq_neg.symm.trans totalVertical_eq_b) x1
  change -(storedVertical.hom x1) = ((bComplex k A).d 1 0).hom x1 at h
  have hv := congrArg detector0 h
  rw [map_neg, b1_value] at hv
  simpa only [neg_neg] using congrArg Neg.neg hv

private def cellDetector (p q : ℕ) (_h : p + q = 2) :
    (K.X p).X q ⟶ ModuleCat.of k k := by
  by_cases hp : p = 1
  · subst p
    by_cases hq : q = 1
    · subst q
      exact (connesMixedBottomIso k A 1).hom ≫ ModuleCat.ofHom detector0
    · exact 0
  · exact 0

private def projection : Total.X 2 ⟶ ModuleCat.of k k := K.totalDesc cellDetector
private abbrev inclusion := mixedLevelInclusion k A 1 0 2 rfl
private theorem inclusion_projection : inclusion ≫ projection = ModuleCat.ofHom detector0 := by
  have hi : inclusion = targetIso.inv ≫
      K.ιTotal (ComplexShape.down ℕ) 1 1 2 rfl := by
    rfl
  rw [hi, Category.assoc]
  change targetIso.inv ≫
    (K.ιTotal (ComplexShape.down ℕ) 1 1 2 rfl ≫ K.totalDesc cellDetector) = _
  rw [HomologicalComplex₂.ι_totalDesc]
  simp only [cellDetector, dif_pos rfl]
  change targetIso.inv ≫ (targetIso.hom ≫ ModuleCat.ofHom detector0) = _
  exact Iso.inv_hom_id_assoc targetIso (ModuleCat.ofHom detector0)

private theorem coefficient5_value : projection.hom (inclusion.hom y5) = 5 := by
  have h := ConcreteCategory.congr_hom inclusion_projection y5
  change projection.hom (inclusion.hom y5) = detector0 ((5 : k) • y0) at h
  rw [map_smul] at h
  dsimp only [y0] at h
  rw [detector0_tprod] at h
  norm_num [e00, Matrix.single] at h
  exact h


private abbrev U := ModuleCat.uliftFunctor.{1, 0} k
private abbrev liftIso := connesMixedTotalLiftIso.{1, 0, 0} k A
private abbrev liftedInclusion := mixedLevelInclusionLift.{1, 0, 0} k A 1 0 2 rfl
private def liftedProjection := liftIso.inv.f 2 ≫ U.map projection
private theorem lifted_inclusion_inverse : liftedInclusion ≫ liftIso.inv.f 2 = U.map inclusion := by
  have h := map_mixedLevelInclusion_lift.{1, 0, 0} k A 1 0 2 rfl
  have hc := congrArg (fun f => f ≫ liftIso.inv.f 2) h
  have hi := congrArg (fun f : (U.mapHomologicalComplex (ComplexShape.down ℕ)).obj Total ⟶
    (U.mapHomologicalComplex (ComplexShape.down ℕ)).obj Total => f.f 2) liftIso.hom_inv_id
  change liftIso.hom.f 2 ≫ liftIso.inv.f 2 = 𝟙 _ at hi
  rw [Category.assoc, hi] at hc
  exact hc.symm.trans (Category.comp_id (U.map inclusion))

private theorem lift_value :
    (liftedProjection.hom (liftedInclusion.hom (ULift.up y5))).down = (5 : k) := by
  have h := ConcreteCategory.congr_hom lifted_inclusion_inverse (ULift.up y5)
  change (liftIso.inv.f 2).hom (liftedInclusion.hom (ULift.up y5)) =
    ULift.up (inclusion.hom y5) at h
  have hp := congrArg (fun x : U.obj (Total.X 2) => (U.map projection).hom x) h
  change liftedProjection.hom (liftedInclusion.hom (ULift.up y5)) =
    ULift.up (projection.hom (inclusion.hom y5)) at hp
  rw [coefficient5_value] at hp
  exact congrArg ULift.down hp

-- The matrix endpoints are genuinely noncommuting.
example : e01 * e10 ≠ e10 * e01 := by
  intro h
  have hv := congrArg (fun m : A => m 0 0) h
  norm_num [e01, e10, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two] at hv
  exact (by decide : (1 : k) ≠ 0) hv

example : detector1 (((connesMixedComplexModel k A).B 0).hom x0) = (1 : k) := B0_value
example : ((connesMixedComplexModel k A).B 0).hom x0 ≠ 0 := by
  let B : NonUnital.chainLevel k A A 0 ⟶ NonUnital.chainLevel k A A 1 :=
    (connesMixedComplexModel k A).B 0
  change B.hom x0 ≠ (0 : NonUnital.chainLevel k A A 1)
  intro h
  have hb : detector1 (B.hom x0) = (1 : k) := by
    change detector1 (((connesMixedComplexModel k A).B 0).hom x0) = (1 : k)
    exact B0_value
  have hv := congrArg (fun x : NonUnital.chainLevel k A A 1 => detector1 x) h
  have hz : detector1 (0 : NonUnital.chainLevel k A A 1) = (0 : k) := detector1.map_zero
  exact (by decide : (1 : k) ≠ 0) (hb.symm.trans (hv.trans hz))

-- The raw p=1 column and its ε-scaled total vertical contribution have different signs.
example : detector0 (storedVertical.hom x1) = (-1 : k) := stored_value
example : detector0 (totalVertical.hom x1) = (1 : k) := by
  rw [totalVertical_eq_b]
  exact b1_value

example : projection.hom (inclusion.hom y5) = (5 : k) := coefficient5_value
example : projection.hom ((mixedEvenProjection k A 2).hom
    (((mixedToCyclic k A).f 2).hom (inclusion.hom y5))) = (5 : k) := by
  have h := ConcreteCategory.congr_hom (mixedToCyclic_evenProjection k A 2) (inclusion.hom y5)
  change (mixedEvenProjection k A 2).hom
    (((mixedToCyclic k A).f 2).hom (inclusion.hom y5)) = inclusion.hom y5 at h
  rw [h]
  exact coefficient5_value

example : projection.hom ((mixedEvenProjection k A 2).hom
    (((cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) 2 0 2 rfl).hom y5)) = (5 : k) := by
  have h := ConcreteCategory.congr_hom (mixedEvenProjection_even k A 1 0 2 rfl) y5
  change (mixedEvenProjection k A 2).hom
    (((cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) 2 0 2 rfl).hom y5) = inclusion.hom y5 at h
  rw [h]
  exact coefficient5_value

example : ((mixedToCyclic k A).f 0).hom
    ((mixedLevelInclusion k A 0 0 0 rfl).hom y5) =
      ((cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) 0 0 0 rfl).hom y5 := by
  have h := ConcreteCategory.congr_hom (mixedToCyclic_ι_zero k A 0) y5
  exact h

example : (liftedProjection.hom (liftedInclusion.hom (ULift.up y5))).down = (5 : k) := lift_value


/-!
# Descended degree-one Connes coordinates

The actual normalized boundary sends E01 ⊗ q(E10) to the difference of the
ordered quotient words. Off-diagonal matrix entries vanish on scalar matrices,
so they define independent quotient-tail detectors. Together with coefficient
entry11, they read the forward and reverse words as one and minus one in ZMod6.
The actual normalization projection kills an identity tail before applying B̄.
-/

private abbrev NormalizedQ := quotientCarrier k A
private abbrev normalizedQ : A →ₗ[k] NormalizedQ := (unitSubmodule k A).mkQ

private def normalizedCoordinate (i j : Fin 2) (h : i ≠ j) : NormalizedQ →ₗ[k] k :=
  (unitSubmodule k A).liftQ (entry i j) (by
    change Submodule.span k ({1} : Set A) ≤ LinearMap.ker (entry i j)
    apply Submodule.span_le.mpr
    intro m hm
    obtain rfl := Set.mem_singleton_iff.mp hm
    change (1 : A) i j = 0
    simp only [Matrix.one_apply, if_neg h])

private theorem normalizedCoordinate_mk (i j : Fin 2) (h : i ≠ j) (m : A) :
    normalizedCoordinate i j h (normalizedQ m) = m i j := rfl

private abbrev normalized01 := normalizedCoordinate 0 1 (by decide)
private abbrev normalized10 := normalizedCoordinate 1 0 (by decide)

private def normalizedForwardTail : TensorPower k 2 NormalizedQ →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin 2) k).compLinearMap
    (Fin.cons normalized01 (fun _ : Fin 1 => normalized10)))

private def normalizedReverseTail : TensorPower k 2 NormalizedQ →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin 2) k).compLinearMap
    (Fin.cons normalized10 (fun _ : Fin 1 => normalized01)))

private def normalizedForward : A ⊗[k] TensorPower k 2 NormalizedQ →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp
    (TensorProduct.map (entry 1 1) normalizedForwardTail)

private def normalizedReverse : A ⊗[k] TensorPower k 2 NormalizedQ →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp
    (TensorProduct.map (entry 1 1) normalizedReverseTail)

private theorem normalizedForward_tprod (m a b : A) :
    normalizedForward (m ⊗ₜ[k] PiTensorProduct.tprod k
      (Fin.cons (normalizedQ a) (fun _ : Fin 1 => normalizedQ b))) =
      m 1 1 * a 0 1 * b 1 0 := by
  change TensorProduct.lid k k
    (TensorProduct.map (entry 1 1) normalizedForwardTail
      (m ⊗ₜ[k] PiTensorProduct.tprod k
        (Fin.cons (normalizedQ a) (fun _ : Fin 1 => normalizedQ b)))) = _
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  rw [normalizedForwardTail, PiTensorProduct.lift.tprod]
  simp [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Fin.prod_univ_two, normalized01, normalized10, normalizedCoordinate_mk,
    entry_apply, smul_eq_mul, mul_assoc]

private theorem normalizedReverse_tprod (m a b : A) :
    normalizedReverse (m ⊗ₜ[k] PiTensorProduct.tprod k
      (Fin.cons (normalizedQ a) (fun _ : Fin 1 => normalizedQ b))) =
      m 1 1 * a 1 0 * b 0 1 := by
  change TensorProduct.lid k k
    (TensorProduct.map (entry 1 1) normalizedReverseTail
      (m ⊗ₜ[k] PiTensorProduct.tprod k
        (Fin.cons (normalizedQ a) (fun _ : Fin 1 => normalizedQ b)))) = _
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  rw [normalizedReverseTail, PiTensorProduct.lift.tprod]
  simp [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Fin.prod_univ_two, normalized01, normalized10, normalizedCoordinate_mk,
    entry_apply, smul_eq_mul, mul_assoc]

private def normalizedB1Input : A ⊗[k] TensorPower k 1 NormalizedQ :=
  e01 ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => normalizedQ e10)

private theorem normalizedB1_ordered_readbacks :
    normalizedForward ((normalizedBoundary k A 1).hom normalizedB1Input) = (1 : k) ∧
      normalizedReverse ((normalizedBoundary k A 1).hom normalizedB1Input) = (-1 : k) := by
  constructor
  · unfold normalizedB1Input
    rw [normalizedBoundary_one_tprod, map_sub,
      normalizedForward_tprod, normalizedForward_tprod]
    norm_num [e01, e10, Matrix.single, Matrix.one_apply]
  · unfold normalizedB1Input
    rw [normalizedBoundary_one_tprod, map_sub,
      normalizedReverse_tprod, normalizedReverse_tprod]
    norm_num [e01, e10, Matrix.single, Matrix.one_apply]

private def rawIdentityTail : A ⊗[k] TensorPower k 1 A :=
  e01 ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (1 : A))

private def projectedIdentityTail : A ⊗[k] TensorPower k 1 NormalizedQ :=
  (normalizationLevelMap k A A 1).hom rawIdentityTail

private theorem projectedIdentityTail_zero : projectedIdentityTail = 0 := by
  unfold projectedIdentityTail rawIdentityTail
  rw [normalizationLevelMap_tmul_tprod]
  have hq : normalizedQ (1 : A) = 0 :=
    (Submodule.Quotient.mk_eq_zero (unitSubmodule k A)).mpr (one_mem_unitSubmodule k A)
  change e01 ⊗ₜ[k] PiTensorProduct.tprod k
    (fun _ : Fin 1 => normalizedQ (1 : A)) = _
  rw [hq]
  have ht : PiTensorProduct.tprod k (fun _ : Fin 1 => (0 : NormalizedQ)) = 0 := by
    apply (PiTensorProduct.subsingletonEquiv
      (R := k) (s := fun _ : Fin 1 => NormalizedQ) (0 : Fin 1)).injective
    rw [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero]
  rw [ht, TensorProduct.tmul_zero]

example :
    normalizedForward ((normalizedBoundary k A 1).hom normalizedB1Input) = (1 : k) ∧
      normalizedReverse ((normalizedBoundary k A 1).hom normalizedB1Input) = (-1 : k) :=
  normalizedB1_ordered_readbacks

example : projectedIdentityTail = 0 ∧
    normalizedForward ((normalizedBoundary k A 1).hom projectedIdentityTail) = 0 := by
  constructor
  · exact projectedIdentityTail_zero
  · rw [projectedIdentityTail_zero, map_zero, map_zero]

example : (normalizedBoundary k A 1).hom normalizedB1Input ≠ 0 := by
  intro hzero
  have h := congrArg normalizedForward hzero
  rw [normalizedB1_ordered_readbacks.1, map_zero] at h
  exact (by decide : (1 : k) ≠ 0) h


/-!
# Actual odd cyclic-cell readback

The cyclic total is read directly in column1,row1. Its selector kills the
even column2,row0 term, so the positive unit-insertion correction remains.
For the original mixed input y5, coefficient entry11 and tail entry00 read
five in ZMod6, distinct from zero and minus five.
-/

private def oddRawDetector : NonUnital.chainLevel k A A 1 →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp
    (TensorProduct.map (entry 1 1) (tailCoordinate 1 0 0))

private theorem oddRawDetector_tprod (m a : A) :
    oddRawDetector (m ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => a)) =
      m 1 1 * a 0 0 := by
  change TensorProduct.lid k k
    (TensorProduct.map (entry 1 1) (tailCoordinate 1 0 0)
      (m ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => a))) = _
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, tail_tprod]
  simp [entry_apply, smul_eq_mul]

private def actualOddCellDetector (c r : ℕ) (_h : c + r = 2) :
    ((cyclicBicomplex k A).X c).X r ⟶ ModuleCat.of k k := by
  by_cases hc : c = 1
  · subst c
    by_cases hr : r = 1
    · subst r
      exact ModuleCat.ofHom oddRawDetector
    · exact 0
  · exact 0

private def actualOddProjection : (cyclicTotal k A).X 2 ⟶ ModuleCat.of k k :=
  (cyclicBicomplex k A).totalDesc actualOddCellDetector

private theorem actualOddProjection_even_zero :
    (cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) 2 0 2 rfl ≫
      actualOddProjection = 0 := by
  rw [actualOddProjection, HomologicalComplex₂.ι_totalDesc]
  simp only [actualOddCellDetector, dif_neg (by decide : (2 : ℕ) ≠ 1)]

private theorem actualOddProjection_odd :
    (cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) 1 1 2 rfl ≫
      actualOddProjection = ModuleCat.ofHom oddRawDetector := by
  rw [actualOddProjection, HomologicalComplex₂.ι_totalDesc]
  simp only [actualOddCellDetector, dif_pos rfl]

private theorem actualOdd_mixed_image :
    inclusion ≫ (mixedToCyclic k A).f 2 ≫ actualOddProjection =
      normMap k A 0 ≫ extraDegeneracy k A 0 ≫ ModuleCat.ofHom oddRawDetector := by
  have h := mixedToCyclic_ι_succ k A 0 0 2 rfl
  change inclusion ≫ (mixedToCyclic k A).f 2 =
    (cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) 2 0 2 rfl +
      normMap k A 0 ≫ extraDegeneracy k A 0 ≫
        (cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) 1 1 2 rfl at h
  have hp := congrArg
    (fun f : NonUnital.chainLevel k A A 0 ⟶ (cyclicTotal k A).X 2 =>
      f ≫ actualOddProjection) h
  simpa only [Preadditive.add_comp, Category.assoc,
    actualOddProjection_even_zero, actualOddProjection_odd, zero_add] using hp

private theorem normMap_zero_y5 : (normMap k A 0).hom y5 = y5 := by
  change TensorPower.consNorm k A 0 y5 = y5
  rw [TensorPower.consNorm_zero]
  rfl

private theorem oddExtraUnit_y0 :
    oddRawDetector ((extraDegeneracy k A 0).hom y0) = (1 : k) := by
  dsimp only [y0]
  change oddRawDetector ((extraDegeneracyWith k A (1 : A) 0).hom
    (e00 ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i))) = _
  rw [extraDegeneracyWith_tprod]
  have h : Fin.cons e00 (fun i : Fin 0 => (Fin.elim0 i : A)) =
      (fun _ : Fin 1 => e00) := by
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    rfl
  rw [h, oddRawDetector_tprod]
  norm_num [e00, Matrix.single, Matrix.one_apply]

private theorem oddExtraUnit_y5 :
    oddRawDetector ((extraDegeneracy k A 0).hom y5) = (5 : k) := by
  dsimp only [y5]
  rw [map_smul, map_smul, oddExtraUnit_y0]
  simp only [smul_eq_mul, mul_one]

private theorem actualOdd_readback :
    actualOddProjection.hom
      (((mixedToCyclic k A).f 2).hom (inclusion.hom y5)) = (5 : k) := by
  have h := ConcreteCategory.congr_hom actualOdd_mixed_image y5
  change actualOddProjection.hom
    (((mixedToCyclic k A).f 2).hom (inclusion.hom y5)) =
      oddRawDetector ((extraDegeneracy k A 0).hom ((normMap k A 0).hom y5)) at h
  rw [normMap_zero_y5] at h
  exact h.trans oddExtraUnit_y5

example : actualOddProjection.hom
    (((mixedToCyclic k A).f 2).hom (inclusion.hom y5)) = (5 : k) :=
  actualOdd_readback

example : actualOddProjection.hom
    (((mixedToCyclic k A).f 2).hom (inclusion.hom y5)) ≠ (-5 : k) ∧
      actualOddProjection.hom
        (((mixedToCyclic k A).f 2).hom (inclusion.hom y5)) ≠ (0 : k) := by
  rw [actualOdd_readback]
  constructor <;> decide

end ConnesMixedCyclicValueTests
