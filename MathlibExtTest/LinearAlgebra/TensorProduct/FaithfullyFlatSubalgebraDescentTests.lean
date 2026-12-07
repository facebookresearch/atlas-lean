/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FaithfullyFlatSubalgebraDescent
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Basis.Fin

/-!
For the split scalar algebra, the two double extensions impose their respective
coordinate restrictions on the rows and columns of the four coefficient positions.
-/

open scoped TensorProduct
open Subalgebra

noncomputable section

namespace FaithfullyFlatSubalgebraDescentTests

private abbrev A := ℚ × ℚ
private abbrev B := ℚ × ℚ
private abbrev N := B ⊗[ℚ] A
private abbrev D := (B ⊗[ℚ] B) ⊗[ℚ] A
private abbrev assocB := Algebra.TensorProduct.assoc ℚ ℚ ℚ B B A
private abbrev diagonal : Subalgebra ℚ A := ⊥

private instance : Module.Free ℚ B := Module.Free.of_basis (Module.Basis.finTwoProd ℚ)

private def proj (i : Bool) : B →ₐ[ℚ] ℚ :=
  if i then AlgHom.snd ℚ ℚ ℚ else AlgHom.fst ℚ ℚ ℚ

private def e (i : Bool) : B := if i then (0, 1) else (1, 0)

private def splitEval (M : Type*) [Semiring M] [Algebra ℚ M] (i : Bool) :
    B ⊗[ℚ] M →ₐ[ℚ] M :=
  (Algebra.TensorProduct.lid ℚ M).toAlgHom.comp
    (Algebra.TensorProduct.map (proj i) (AlgHom.id ℚ M))

private theorem splitEval_tmul {M : Type*} [Semiring M] [Algebra ℚ M]
    (i : Bool) (b : B) (x : M) : splitEval M i (b ⊗ₜ[ℚ] x) = proj i b • x := rfl

private theorem splitEval_basis {M : Type*} [Semiring M] [Algebra ℚ M]
    (i j : Bool) (x : M) : splitEval M i (e j ⊗ₜ[ℚ] x) = if i = j then x else 0 := by
  rw [splitEval_tmul]
  cases i <;> cases j <;> simp [proj, e]

private theorem split_reconstruct {M : Type*} [Ring M] [Algebra ℚ M] (z : B ⊗[ℚ] M) :
    e false ⊗ₜ[ℚ] splitEval M false z + e true ⊗ₜ[ℚ] splitEval M true z = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simpa only [TensorProduct.tmul_add, map_add, add_add_add_comm] using congrArg₂ (· + ·) hx hy
  | tmul b x =>
    rw [splitEval_tmul, splitEval_tmul, ← TensorProduct.smul_tmul (proj false b) (e false) x,
      ← TensorProduct.smul_tmul (proj true b) (e true) x, ← TensorProduct.add_tmul]
    congr 1
    ext <;> simp [proj, e]

private def splitSub (V W : Subalgebra ℚ A) : Subalgebra B N where
  carrier := {z | splitEval A false z ∈ V ∧ splitEval A true z ∈ W}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' hx hy := ⟨by rw [map_add]; exact V.add_mem hx.1 hy.1,
    by rw [map_add]; exact W.add_mem hx.2 hy.2⟩
  mul_mem' hx hy := ⟨by rw [map_mul]; exact V.mul_mem hx.1 hy.1,
    by rw [map_mul]; exact W.mul_mem hx.2 hy.2⟩
  algebraMap_mem' b := by
    change splitEval A false (b ⊗ₜ[ℚ] (1 : A)) ∈ V ∧
      splitEval A true (b ⊗ₜ[ℚ] (1 : A)) ∈ W
    rw [splitEval_tmul, splitEval_tmul, ← Algebra.algebraMap_eq_smul_one,
      ← Algebra.algebraMap_eq_smul_one]
    exact ⟨V.algebraMap_mem _, W.algebraMap_mem _⟩

private def cell (i j : Bool) (z : D) : A := splitEval A j (splitEval N i (assocB z))

private theorem cell_tmul (i j : Bool) (b c : B) (a : A) :
    cell i j ((b ⊗ₜ[ℚ] c) ⊗ₜ[ℚ] a) = (proj i b * proj j c) • a := by
  simp only [cell, Algebra.TensorProduct.assoc_tmul, splitEval_tmul, map_smul, smul_smul]

private theorem cell_add (i j : Bool) (x y : D) : cell i j (x + y) = cell i j x + cell i j y := by
  simp only [cell, map_add]

private theorem cell_swap (i j : Bool) (z : D) :
    cell i j (tensorCoefficientSwap z) = cell j i z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, cell_add, hx, hy]
  | tmul bc a =>
    induction bc using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, cell_add, hx, hy]
    | tmul b c => simp only [tensorCoefficientSwap_tmul, cell_tmul, mul_comm (proj i c)]

private theorem mem_second_iff (U : Subalgebra B N) (z : D) :
    z ∈ (tensorExtendSecond U).range ↔ ∀ i, splitEval N i (assocB z) ∈ U := by
  constructor
  · rintro ⟨t, rfl⟩ i
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simpa only [map_add] using U.add_mem hx hy
    | tmul b u =>
      change splitEval N i (assocB (tensorExtendSecond U (b ⊗ₜ[ℚ] u))) ∈ U
      rw [tensorExtendSecond_tmul, AlgEquiv.apply_symm_apply, splitEval_tmul]
      exact (U.restrictScalars ℚ).smul_mem u.property (proj i b)
  · intro h
    let u (i : Bool) : U.restrictScalars ℚ := ⟨splitEval N i (assocB z), h i⟩
    refine ⟨e false ⊗ₜ[ℚ] u false + e true ⊗ₜ[ℚ] u true, ?_⟩
    apply assocB.injective
    change assocB (tensorExtendSecond U _) = assocB z
    simp only [map_add, tensorExtendSecond_tmul, AlgEquiv.apply_symm_apply]
    exact split_reconstruct (assocB z)

private theorem mem_first_iff (U : Subalgebra B N) (z : D) :
    z ∈ (tensorExtendFirst U).range ↔ tensorCoefficientSwap z ∈ (tensorExtendSecond U).range := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    change tensorExtendSecond U t = tensorCoefficientSwap (tensorExtendFirst U t)
    rw [tensorExtendFirst_apply, tensorCoefficientSwap_involutive]
  · rintro ⟨t, ht⟩
    change tensorExtendSecond U t = tensorCoefficientSwap z at ht
    refine ⟨t, ?_⟩
    change tensorExtendFirst U t = z
    rw [tensorExtendFirst_apply, ht, tensorCoefficientSwap_involutive]

private theorem second_cells (V W : Subalgebra ℚ A) (z : D) :
    z ∈ (tensorExtendSecond (splitSub V W)).range ↔
      ∀ i j, cell i j z ∈ if j then W else V := by
  rw [mem_second_iff]
  constructor
  · intro h i j
    have hi := h i
    change cell i false z ∈ V ∧ cell i true z ∈ W at hi
    cases j
    · exact hi.1
    · exact hi.2
  · intro h i
    exact ⟨h i false, h i true⟩

private theorem first_cells (V W : Subalgebra ℚ A) (z : D) :
    z ∈ (tensorExtendFirst (splitSub V W)).range ↔
      ∀ i j, cell i j z ∈ if i then W else V := by
  rw [mem_first_iff, second_cells]
  simp only [cell_swap]
  exact ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

private abbrev repeated := splitSub diagonal diagonal
private abbrev unequal := splitSub (⊤ : Subalgebra ℚ A) diagonal

private theorem repeated_ranges :
    (tensorExtendFirst repeated).range = (tensorExtendSecond repeated).range := by
  ext z
  rw [first_cells, second_cells]
  simp

private def equalPoint : A := (2, 2)

private theorem equalPoint_mem : equalPoint ∈ diagonal := Algebra.mem_bot.mpr ⟨2, rfl⟩

private def repeatedEntry (i : Bool) : repeated.restrictScalars ℚ := by
  refine ⟨e i ⊗ₜ[ℚ] equalPoint, ?_⟩
  change splitEval A false (e i ⊗ₜ[ℚ] equalPoint) ∈ diagonal ∧
    splitEval A true (e i ⊗ₜ[ℚ] equalPoint) ∈ diagonal
  cases i <;> simp [splitEval_basis, equalPoint_mem]

private def repeatedCell : D := (e true ⊗ₜ[ℚ] e false) ⊗ₜ[ℚ] equalPoint

/-- The same nonzero entry has explicit preimages in each of the two native ranges. -/
example : tensorExtendFirst repeated (e false ⊗ₜ[ℚ] repeatedEntry true) = repeatedCell ∧
    tensorExtendSecond repeated (e true ⊗ₜ[ℚ] repeatedEntry false) = repeatedCell ∧
    cell true false repeatedCell = equalPoint ∧ cell false true repeatedCell = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tensorExtendFirst_apply, tensorExtendSecond_tmul]
    change tensorCoefficientSwap ((assocB).symm (e false ⊗ₜ[ℚ] (e true ⊗ₜ[ℚ] equalPoint))) = _
    simp only [Algebra.TensorProduct.assoc_symm_tmul, tensorCoefficientSwap_tmul, repeatedCell]
  · rw [tensorExtendSecond_tmul]
    rfl
  · simp [repeatedCell, cell_tmul, proj, e]
  · simp [repeatedCell, cell_tmul, proj, e]

private theorem repeated_contract : tensorContract repeated = diagonal := by
  ext a
  rw [mem_tensorContract]
  change splitEval A false (1 ⊗ₜ[ℚ] a) ∈ diagonal ∧
    splitEval A true (1 ⊗ₜ[ℚ] a) ∈ diagonal ↔ _
  simp only [splitEval_tmul, map_one, one_smul, and_self]

example : ∃! V : Subalgebra ℚ A, V.baseChange B = repeated :=
  (tensorExtend_ranges_eq_iff repeated).mp repeated_ranges

example : diagonal.baseChange B = repeated := by
  rw [← repeated_contract]
  exact tensorContract_baseChange_of_ranges_eq repeated repeated_ranges

private def offDiagonal : A := (1, 0)

private theorem offDiagonal_not_mem : offDiagonal ∉ diagonal := by
  intro h
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp h
  have hl : r = (1 : ℚ) := congrArg Prod.fst hr
  have hr' : r = (0 : ℚ) := congrArg Prod.snd hr
  exact one_ne_zero (hl.symm.trans hr')

private def separated : D := (e true ⊗ₜ[ℚ] e false) ⊗ₜ[ℚ] offDiagonal

/-- An off-diagonal entry in position `(true, false)` distinguishes the ranges. -/
example : cell true false separated = offDiagonal ∧ cell false true separated = 0 ∧
    separated ∈ (tensorExtendSecond unequal).range ∧
    separated ∉ (tensorExtendFirst unequal).range := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [separated, cell_tmul, proj, e]
  · simp [separated, cell_tmul, proj, e]
  · apply (second_cells ⊤ diagonal _).mpr
    intro i j
    cases j
    · exact Algebra.mem_top
    · have h : cell i true separated = 0 := by simp [separated, cell_tmul, proj, e]
      simp [h]
  · intro h
    have hm := (first_cells ⊤ diagonal _).mp h true false
    have he : cell true false separated = offDiagonal := by simp [separated, cell_tmul, proj, e]
    exact offDiagonal_not_mem (he ▸ hm)

/-- Read the first extension on its own preimage in both off-diagonal positions. -/
example : cell true false (tensorExtendFirst repeated (e false ⊗ₜ[ℚ] repeatedEntry true)) =
      equalPoint ∧
    cell false true (tensorExtendFirst repeated (e false ⊗ₜ[ℚ] repeatedEntry true)) = 0 := by
  have hu : (repeatedEntry true : N) = e true ⊗ₜ[ℚ] equalPoint := rfl
  constructor <;>
    simp only [tensorExtendFirst, tensorExtendSecond, tensorCoefficientSwap, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.val_apply,
      hu, Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.comm_tmul, cell_tmul] <;>
    simp [proj, e]

/-- Read the second extension independently on its own preimage. -/
example : cell true false (tensorExtendSecond repeated (e true ⊗ₜ[ℚ] repeatedEntry false)) =
      equalPoint ∧
    cell false true (tensorExtendSecond repeated (e true ⊗ₜ[ℚ] repeatedEntry false)) = 0 := by
  have hu : (repeatedEntry false : N) = e false ⊗ₜ[ℚ] equalPoint := rfl
  constructor <;>
    simp only [tensorExtendSecond, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.val_apply, hu,
      Algebra.TensorProduct.assoc_symm_tmul, cell_tmul] <;>
    simp [proj, e]

/-- The native comap contracts each coordinate at the unit of the split algebra. -/
example : tensorContract repeated = diagonal := by
  ext a
  unfold tensorContract
  change splitEval A false ((1 : B) ⊗ₜ[ℚ] a) ∈ diagonal ∧
    splitEval A true ((1 : B) ⊗ₜ[ℚ] a) ∈ diagonal ↔ a ∈ diagonal
  simp only [splitEval_tmul, map_one, one_smul, and_self]

private def unequalEntry : unequal.restrictScalars ℚ := by
  refine ⟨e false ⊗ₜ[ℚ] offDiagonal, ?_⟩
  change splitEval A false (e false ⊗ₜ[ℚ] offDiagonal) ∈ (⊤ : Subalgebra ℚ A) ∧
    splitEval A true (e false ⊗ₜ[ℚ] offDiagonal) ∈ diagonal
  exact ⟨Algebra.mem_top, by simp [splitEval_basis]⟩

private theorem first_output_constrained (t : B ⊗[ℚ] unequal.restrictScalars ℚ) :
    cell true false (tensorExtendFirst unequal t) ∈ diagonal := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simpa only [map_add, cell_add] using add_mem hx hy
  | tmul b u =>
    have hu : splitEval A true (u : N) ∈ diagonal := u.property.2
    have he : cell true false (tensorExtendFirst unequal (b ⊗ₜ[ℚ] u)) =
        proj false b • splitEval A true (u : N) := by
      simp only [tensorExtendFirst, tensorExtendSecond, tensorCoefficientSwap,
        AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Subalgebra.val_apply]
      generalize (u : N) = z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add, cell_add, hx, hy, smul_add]
      | tmul c a =>
        simp only [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.congr_apply,
          Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.comm_tmul,
          cell_tmul, splitEval_tmul, smul_smul, mul_comm (proj true c)]
        rfl
    rw [he]
    exact diagonal.smul_mem hu (proj false b)

/-- An explicit second-range preimage produces an output forbidden in the first range. -/
example : let z := tensorExtendSecond unequal (e true ⊗ₜ[ℚ] unequalEntry)
    cell true false z = offDiagonal ∧ cell false true z = 0 ∧
      z ∈ (tensorExtendSecond unequal).range ∧ z ∉ (tensorExtendFirst unequal).range := by
  let t := e true ⊗ₜ[ℚ] unequalEntry
  have hu : (unequalEntry : N) = e false ⊗ₜ[ℚ] offDiagonal := rfl
  have hval : cell true false (tensorExtendSecond unequal t) = offDiagonal := by
    simp only [t, tensorExtendSecond, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.val_apply, hu,
      Algebra.TensorProduct.assoc_symm_tmul, cell_tmul]
    simp [proj, e]
  have hzero : cell false true (tensorExtendSecond unequal t) = 0 := by
    simp only [t, tensorExtendSecond, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.val_apply, hu,
      Algebra.TensorProduct.assoc_symm_tmul, cell_tmul]
    simp [proj, e]
  refine ⟨hval, hzero, ⟨t, rfl⟩, ?_⟩
  rintro ⟨s, hs⟩
  change tensorExtendFirst unequal s = tensorExtendSecond unequal t at hs
  have hc := first_output_constrained s
  rw [hs, hval] at hc
  exact offDiagonal_not_mem hc

#print axioms tensorContract_baseChange_of_ranges_eq
#print axioms tensorExtend_ranges_eq_of_baseChange
#print axioms tensorExtend_ranges_eq_iff

end FaithfullyFlatSubalgebraDescentTests
