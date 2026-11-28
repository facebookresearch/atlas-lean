/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.CochainChainGradedPairingHomology
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Genuine cochain boundaries in a cap pairing over ZMod 6

The cochain differential K⁰→K¹ and output chain differential M₁→M₀ are multiplication by two.
The input chain has zero differential. The (1,0) pairing is multiplication and the (0,1)
pairing is its negative. The represented cochain boundary two pairs nontrivially at chain
level and becomes zero in output homology. A coefficient quotient to ZMod 2 detects the
surviving output class of one. All tensor cokernel-preservation instances are earned from
the native closed module-category structure.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct

namespace MathlibExtTest.CochainChainBoundaryZMod

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} R
private abbrev V : C := ModuleCat.of R R
private def scale (r : R) : V ⟶ V := ModuleCat.ofHom (r • LinearMap.id)
private def product : V ⊗ V ⟶ V :=
  ModuleCat.ofHom (TensorProduct.lid R R).toLinearMap

private abbrev K : CochainComplex C ℕ where
  X _ := V
  d i j := if i = 0 ∧ j = 1 then scale (2 : R) else 0
  shape i j hn := by
    by_cases h : i = 0 ∧ j = 1
    · rcases h with ⟨rfl, rfl⟩
      exact False.elim (hn rfl)
    · exact ite_eq_right h
  d_comp_d' i j k _ _ := by
    by_cases h : i = 0 ∧ j = 1
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp [h]

private abbrev L : ChainComplex C ℕ where
  X _ := V
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private abbrev M : ChainComplex C ℕ where
  X _ := V
  d i j := if i = 1 ∧ j = 0 then scale (2 : R) else 0
  shape i j hn := by
    by_cases h : i = 1 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩
      exact False.elim (hn rfl)
    · exact ite_eq_right h
  d_comp_d' i j k _ _ := by
    by_cases h : i = 1 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp [h]

private def component (p q : ℕ) : K.X p ⊗ L.X (p + q) ⟶ M.X q :=
  if p = 1 ∧ q = 0 then product else if p = 0 ∧ q = 1 then -product else 0

private def cap : CochainChainGradedPairing K L M := by
  refine { pair := component, boundary := ?_ }
  intro p q
  simp only [MonoidalPreadditive.tensor_zero, zero_comp, zero_sub]
  by_cases hp : p = 0
  · subst p
    simp only [pow_zero, one_smul]
    by_cases hq : q = 0
    · subst q
      change (-product) ≫ scale (2 : R) =
        -((scale (2 : R) ⊗ₘ 𝟙 V) ≫ product)
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      simp only [ModuleCat.hom_comp, ModuleCat.hom_neg, LinearMap.comp_apply,
        LinearMap.neg_apply,
        product, scale, ModuleCat.hom_ofHom, LinearMap.id_apply,
        LinearMap.smul_apply, smul_eq_mul]
      change (2 : R) * (-((x : R) * (y : R))) = -((2 * x) * y)
      ring
    · have hpq : component 0 (q + 1) = 0 := by simp [component, hq]
      have hpq' : component 1 q = 0 := by simp [component, hq]
      simp only [hpq, hpq', comp_zero, zero_comp, neg_zero]
  · have hpif : ¬ (p = 0 ∧ p + 1 = 1) := fun h => hp h.1
    have hpq : component p (q + 1) = 0 := by simp [component, hp]
    simp only [hpq, ite_eq_right hpif, MonoidalPreadditive.zero_tensor,
      zero_comp, neg_zero, smul_zero]

private def cochainUnit : V ⟶ K.cycles 1 :=
  K.liftCycles (𝟙 V) 2 ((ComplexShape.up ℕ).next_eq' rfl) (by simp)
private def chainUnit : V ⟶ L.cycles 1 :=
  L.liftCycles (𝟙 V) 0 ((ComplexShape.down ℕ).next_eq' rfl) (by simp)
private def outputUnit : V ⟶ M.cycles 0 :=
  M.liftCycles (i := 0) (𝟙 V) 0 (by simp) (by simp)

private lemma cochainUnit_i : cochainUnit ≫ K.iCycles 1 = 𝟙 V := K.liftCycles_i _ _ _ _
private lemma chainUnit_i : chainUnit ≫ L.iCycles 1 = 𝟙 V := L.liftCycles_i _ _ _ _
private lemma outputUnit_i : outputUnit ≫ M.iCycles 0 = 𝟙 V :=
  M.liftCycles_i (i := 0) (𝟙 V) 0 (by simp) (by simp)

private lemma cycles_pair_unit :
    (cochainUnit ⊗ₘ chainUnit) ≫ cap.pairCycles 1 0 = product ≫ outputUnit := by
  apply (cancel_mono (M.iCycles 0)).1
  rw [Category.assoc, cap.pairCycles_i, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, cochainUnit_i, chainUnit_i]
  change (𝟙 V ⊗ₘ 𝟙 V) ≫ product = (product ≫ outputUnit) ≫ M.iCycles 0
  rw [Category.assoc, outputUnit_i]
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Category.comp_id]

private lemma cycles_pair_boundary :
    (K.toCycles 0 1 ⊗ₘ chainUnit) ≫ cap.pairCycles 1 0 =
      product ≫ M.toCycles 1 0 := by
  apply (cancel_mono (M.iCycles 0)).1
  rw [Category.assoc, cap.pairCycles_i, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, K.toCycles_i, chainUnit_i]
  change (scale (2 : R) ⊗ₘ 𝟙 V) ≫ product = (product ≫ M.toCycles 1 0) ≫ M.iCycles 0
  rw [Category.assoc, M.toCycles_i]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change ((2 : R) * x) * y = 2 * ((x : R) * y)
  ring

private lemma paired_boundary_class :
    (K.toCycles 0 1 ⊗ₘ chainUnit) ≫ cap.pairCycles 1 0 ≫ M.homologyπ 0 = 0 := by
  rw [← Category.assoc, cycles_pair_boundary, Category.assoc,
    M.toCycles_comp_homologyπ, comp_zero]

private instance : PreservesColimit (parallelPair (L.toCycles 2 1) 0)
    (tensorLeft (K.homology 1)) := inferInstance
private instance : PreservesColimit (parallelPair (K.toCycles 0 1) 0)
    (tensorRight (L.cycles 1)) := inferInstance
private instance : PreservesColimit (parallelPair (K.toCycles 0 1) 0)
    (tensorRight (L.X 2)) := inferInstance

private lemma descended_boundary_class :
    (K.toCycles 0 1 ⊗ₘ chainUnit) ≫
      (K.homologyπ 1 ⊗ₘ L.homologyπ 1) ≫ cap.pairHomology 1 0 = 0 := by
  rw [cap.tensor_homologyπ_comp_pairHomology 1 0]
  exact paired_boundary_class

private abbrev S := ZMod 2
private def reduceHom : R →+* S := ZMod.castHom (by decide : 2 ∣ 6) S
private instance : Algebra R S := reduceHom.toAlgebra
private abbrev W : C := ModuleCat.of R S
private def reduction : V ⟶ W := ModuleCat.ofHom (Algebra.linearMap R S)

private lemma reduction_two : reduction.hom (2 : R) = (0 : S) := by
  change reduceHom (2 : R) = 0
  decide

private lemma output_boundary_reduction : M.d 1 0 ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change reduceHom ((2 : R) * x) = 0
  have h : reduceHom (2 : R) = 0 := reduction_two
  rw [reduceHom.map_mul, h, zero_mul]

private lemma cycle_boundary_reduction :
    M.toCycles 1 0 ≫ (M.iCycles 0 ≫ reduction) = 0 := by
  rw [← Category.assoc, M.toCycles_i, output_boundary_reduction]

private def detector : M.homology 0 ⟶ W :=
  (M.homologyIsCokernel (i := 1) (j := 0) ((ComplexShape.down ℕ).prev_eq' rfl)).desc
    (CokernelCofork.ofπ (M.iCycles 0 ≫ reduction) cycle_boundary_reduction)

private lemma homologyπ_detector : M.homologyπ 0 ≫ detector = M.iCycles 0 ≫ reduction :=
  (M.homologyIsCokernel (i := 1) (j := 0) ((ComplexShape.down ℕ).prev_eq' rfl)).fac
    (CokernelCofork.ofπ (M.iCycles 0 ≫ reduction) cycle_boundary_reduction)
    WalkingParallelPair.one

private def outputClass : M.homology 0 := (M.homologyπ 0).hom (outputUnit.hom 1)

private lemma output_value : detector.hom outputClass = (1 : S) := by
  have h : outputUnit ≫ M.homologyπ 0 ≫ detector = reduction := by
    rw [homologyπ_detector, ← Category.assoc, outputUnit_i, Category.id_comp]
  have hv := congrArg (fun f : V ⟶ W => f.hom (1 : R)) h
  change detector.hom outputClass = reduceHom (1 : R) at hv
  exact hv.trans reduceHom.map_one

private lemma output_nonzero : outputClass ≠ 0 := by
  intro hzero
  have hz : detector.hom outputClass = (0 : S) :=
    (congrArg detector.hom hzero).trans detector.hom.map_zero
  exact (by decide : (1 : S) ≠ 0) (output_value.symm.trans hz)

private def cochainClass : K.homology 1 := (K.homologyπ 1).hom (cochainUnit.hom 1)
private def chainClass : L.homology 1 := (L.homologyπ 1).hom (chainUnit.hom 1)

private lemma descended_unit_map :
    (cochainUnit ⊗ₘ chainUnit) ≫ (K.homologyπ 1 ⊗ₘ L.homologyπ 1) ≫
      cap.pairHomology 1 0 = product ≫ outputUnit ≫ M.homologyπ 0 := by
  rw [cap.tensor_homologyπ_comp_pairHomology 1 0, ← Category.assoc, cycles_pair_unit,
    Category.assoc]

private lemma descended_unit :
    (cap.pairHomology 1 0).hom (cochainClass ⊗ₜ[R] chainClass) = outputClass := by
  have h := congrArg
    (fun f : (V ⊗ V : C) ⟶ M.homology 0 => f.hom ((1 : R) ⊗ₜ[R] (1 : R)))
    descended_unit_map
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  have ht : (cochainUnit ⊗ₘ chainUnit).hom ((1 : R) ⊗ₜ[R] (1 : R)) =
      cochainUnit.hom 1 ⊗ₜ[R] chainUnit.hom 1 :=
    ModuleCat.MonoidalCategory.tensorHom_tmul cochainUnit chainUnit (1 : R) (1 : R)
  have hp : (K.homologyπ 1 ⊗ₘ L.homologyπ 1).hom
      (cochainUnit.hom 1 ⊗ₜ[R] chainUnit.hom 1) = cochainClass ⊗ₜ[R] chainClass :=
    ModuleCat.MonoidalCategory.tensorHom_tmul (K.homologyπ 1) (L.homologyπ 1)
      (cochainUnit.hom 1) (chainUnit.hom 1)
  have hu : product.hom ((1 : R) ⊗ₜ[R] (1 : R)) = 1 := rfl
  rw [ht, hp, hu] at h
  exact h

example : (cap.pair 1 0).hom ((2 : R) ⊗ₜ[R] (1 : R)) = (2 : R) := by
  change (2 : R) * 1 = 2
  exact mul_one _

example : (cap.pair 1 0).hom ((2 : R) ⊗ₜ[R] (1 : R)) ≠ 0 := by
  change (2 : R) * 1 ≠ 0
  decide

example : ((K.d 0 1 ⊗ₘ 𝟙 V) ≫ cap.pair 1 0).hom
    ((1 : R) ⊗ₜ[R] (1 : R)) = (2 : R) := by
  change (2 : R) * 1 * 1 = 2
  decide

example : ((cap.pair 0 1) ≫ M.d 1 0).hom
    ((1 : R) ⊗ₜ[R] (1 : R)) = (-2 : R) := by
  change (2 : R) * (-(1 * 1)) = -2
  decide

example : ((K.toCycles 0 1 ⊗ₘ chainUnit) ≫ cap.pairCycles 1 0 ≫
    M.iCycles 0).hom ((1 : R) ⊗ₜ[R] (1 : R)) = (2 : R) := by
  rw [← Category.assoc, cycles_pair_boundary, Category.assoc, M.toCycles_i]
  change (2 : R) * (1 * 1) = 2
  decide

example : ((K.toCycles 0 1 ⊗ₘ chainUnit) ≫ cap.pairCycles 1 0 ≫
    M.homologyπ 0).hom ((1 : R) ⊗ₜ[R] (1 : R)) = 0 := by
  rw [paired_boundary_class]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]

example : ((K.toCycles 0 1 ⊗ₘ chainUnit) ≫
    (K.homologyπ 1 ⊗ₘ L.homologyπ 1) ≫ cap.pairHomology 1 0).hom
      ((1 : R) ⊗ₜ[R] (1 : R)) = 0 := by
  rw [descended_boundary_class]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]

example : (cap.pairHomology 1 0).hom (cochainClass ⊗ₜ[R] chainClass) = outputClass :=
  descended_unit

example : detector.hom ((cap.pairHomology 1 0).hom
    (cochainClass ⊗ₜ[R] chainClass)) = (1 : S) := by
  rw [descended_unit]
  exact output_value

example : (cap.pairHomology 1 0).hom (cochainClass ⊗ₜ[R] chainClass) ≠ 0 := by
  rw [descended_unit]
  exact output_nonzero

end MathlibExtTest.CochainChainBoundaryZMod
