/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.UnitalSBI
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Tactic.FinCases
public meta import Lean.Elab.Tactic.Omega

/-!
# Two cyclic-provider boundaries on a nonunital matrix algebra

The top-row matrices over ZMod 6 have left unit E₁₁ and contain E₁₂,
with E₁₁ E₁₂=E₁₂ and E₁₂ E₁₁=0. The same algebra tests the actual
two-column cyclic quotient and the public left-unit contraction of its
odd-column quotient. The readouts are the original tensor and extension
coordinates; the residue 1 differs from both 0 and -1.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct

namespace SBIProviderMatrixBoundaryTests

private abbrev R := ZMod 6

private def topRow : NonUnitalSubalgebra R (Matrix (Fin 2) (Fin 2) R) where
  carrier := {m | ∀ j, m 1 j = 0}
  zero_mem' := by intro j; rfl
  add_mem' := by
    intro m n hm hn j
    change m 1 j + n 1 j = 0
    rw [hm, hn, add_zero]
  mul_mem' := by
    intro m n hm _hn j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hm, zero_mul, add_zero]
  smul_mem' := by
    intro r m hm j
    change r * m 1 j = 0
    rw [hm, mul_zero]

private abbrev A := ↥topRow

private def e : A := ⟨Matrix.single 0 0 1, by intro j; simp [Matrix.single]⟩
private def a : A := ⟨Matrix.single 0 1 1, by intro j; simp [Matrix.single]⟩

private lemma left_unit (x : A) : e * x = x := by
  apply Subtype.ext
  ext i j
  fin_cases i
  · simp [e, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]
  · simpa [e, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] using (x.property j).symm

private def entry12 : A →ₗ[R] R where
  toFun x := x.val 0 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The chosen left unit multiplies E₁₂ on the required side. -/
theorem matrix_ea : e * a = a := left_unit a

/-- Multiplication on the other side is zero in this same nonunital algebra. -/
theorem matrix_ae : a * e = 0 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a, e, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]

/-- The coefficient in position (1,2), with zero-based indices (0,1), is 1. -/
theorem matrix_a_entry : entry12 a = 1 := rfl

/-- The positive residue is nonzero in ZMod 6. -/
theorem residue_one_ne_zero : (1 : R) ≠ 0 := by decide

/-- The positive residue is distinct from the negative sign in ZMod 6. -/
theorem residue_one_ne_neg_one : (1 : R) ≠ -1 := by decide

private abbrev W (n : ℕ) := chainLevel R A A n
private abbrev B := cyclicBicomplex R A
private abbrev T := cyclicTotal R A

private def word0 (x : A) : W 0 := x ⊗ₜ[R] PiTensorProduct.tprod R (Fin.elim0 : Fin 0 → A)
private def word1 (x y : A) : W 1 := x ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => y)
private def word2 : W 2 := a ⊗ₜ[R] PiTensorProduct.tprod R ![e, a]

private lemma empty_word_function (x : A) :
    (fun _ : Fin 0 => x) = (Fin.elim0 : Fin 0 → A) := Subsingleton.elim _ _

private def word0Coefficient : W 0 →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : A →ₗ[R] A)
      (PiTensorProduct.isEmptyEquiv (R := R) (s := fun _ : Fin 0 => A) (Fin 0)).toLinearMap)

private lemma word0Coefficient_word0 (x : A) : word0Coefficient (word0 x) = x := by
  simp [word0Coefficient, word0, TensorProduct.map_tmul, TensorProduct.rid_tmul]

private def total0Read : T.X 0 ⟶ W 0 :=
  B.totalDesc (c₁₂ := ComplexShape.down ℕ) (fun p q h =>
    eqToHom (congrArg W (show q = 0 by change p + q = 0 at h; omega)))

private lemma total0Read_cell :
    B.ιTotal (.down ℕ) 0 0 0 rfl ≫ total0Read = 𝟙 (W 0) := by
  simp only [total0Read, ι_totalDesc, eqToHom_refl]

private def shiftedTotal0 : (T.extend (partialTotalOuterEmbedding 2)).X 2 ≅ T.X 0 :=
  T.extendXIso (partialTotalOuterEmbedding 2) rfl

private def tail2Read : (cyclicTwoColumnTail R A).X 2 ⟶ W 0 :=
  (cyclicTwoColumnTailNatIso R A).hom.f 2 ≫ shiftedTotal0.hom ≫ total0Read

private lemma actual_tail_cell20 :
    B.ιTotal (.down ℕ) 2 0 2 rfl ≫ (cyclicTwoColumnSequence R A).g.f 2 ≫
        tail2Read = 𝟙 (W 0) := by
  let c := ComplexShape.down ℕ
  let emb := partialTotalOuterEmbedding 2
  let D := B.restriction emb
  let P := HomologicalComplex.natTailProjection B 2
  let F := total.map (cyclicOuterTailTwoIso R A).hom c
  have hπ : (cyclicTwoColumnSequence R A).g.f 2 ≫
      (B.partialTotalCokernelTailIso 1).hom.f 2 = (total.map P c).f 2 := by
    change (cokernel.π (B.partialTotalι 1)).f 2 ≫
      (B.partialTotalCokernelTailIso 1).hom.f 2 = (total.map P c).f 2
    simpa only [HomologicalComplex.comp_f] using
        congrArg (fun f => f.f 2) (B.partialTotalCokernelTailIso_π 1)
  have hPhi : (cyclicTwoColumnTailNatIso R A).hom.f 2 ≫ shiftedTotal0.hom =
      (B.partialTotalCokernelTailIso 1).hom.f 2 ≫
        (outerExtensionTotalXIso D 2 2 0 rfl).hom ≫ F.f 0 := by
    change ((B.partialTotalCokernelTailIso 1).hom.f 2 ≫
        (evenOuterExtensionTotalIso D 1).hom.f 2) ≫
      (extendMap F emb).f 2 ≫ shiftedTotal0.hom = _
    rw [extendMap_f F emb (show emb.f 0 = 2 from rfl)]
    change ((B.partialTotalCokernelTailIso 1).hom.f 2 ≫
        ((outerExtensionTotalXIso D 2 2 0 rfl).hom ≫
          ((D.total c).extendXIso emb rfl).inv)) ≫
      (((D.total c).extendXIso emb rfl).hom ≫ F.f 0 ≫ shiftedTotal0.inv) ≫
        shiftedTotal0.hom = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id]
  have hP : P.f 2 ≫ (D.extendXIso emb rfl).hom = (B.restrictionXIso emb rfl).inv := by
    rw [HomologicalComplex.natTailProjection_f B 2 0 2 rfl,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hP0 : (P.f 2).f 0 ≫ ((D.extendXIso emb rfl).hom).f 0 = 𝟙 (W 0) := by
    have h := congrArg (fun f => f.f 0) hP
    simpa only [HomologicalComplex.comp_f] using h
  have hC : B.ιTotal c 2 0 2 rfl ≫ (total.map P c).f 2 =
      (P.f 2).f 0 ≫ (D.extend emb).ιTotal c 2 0 2 rfl :=
    ιTotal_map B (D.extend emb) P c 2 0 2 rfl
  have hE : (D.extend emb).ιTotal c 2 0 2 rfl ≫
      (outerExtensionTotalXIso D 2 2 0 rfl).hom =
        ((D.extendXIso emb rfl).hom).f 0 ≫ D.ιTotal c 0 0 0 rfl :=
    ι_outerExtensionTotalXIso_hom D 2 2 0 0 0 rfl rfl
  have hF : D.ιTotal c 0 0 0 rfl ≫ F.f 0 = B.ιTotal c 0 0 0 rfl := by
    rw [ιTotal_map, cyclicOuterTailTwoIso_hom_f_f, Category.id_comp]
  calc
    _ = (B.ιTotal c 2 0 2 rfl ≫ (cyclicTwoColumnSequence R A).g.f 2 ≫
        ((cyclicTwoColumnTailNatIso R A).hom.f 2 ≫ shiftedTotal0.hom)) ≫ total0Read := by
      simp only [tail2Read, Category.assoc]
    _ = (B.ιTotal c 2 0 2 rfl ≫ (cyclicTwoColumnSequence R A).g.f 2 ≫
        ((B.partialTotalCokernelTailIso 1).hom.f 2 ≫
          (outerExtensionTotalXIso D 2 2 0 rfl).hom ≫ F.f 0)) ≫ total0Read := by
      rw [hPhi]
    _ = ((B.ιTotal c 2 0 2 rfl ≫ ((cyclicTwoColumnSequence R A).g.f 2 ≫
        (B.partialTotalCokernelTailIso 1).hom.f 2)) ≫
          (outerExtensionTotalXIso D 2 2 0 rfl).hom ≫ F.f 0) ≫ total0Read := by
      simp only [Category.assoc]
    _ = ((B.ιTotal c 2 0 2 rfl ≫ (total.map P c).f 2) ≫
        (outerExtensionTotalXIso D 2 2 0 rfl).hom ≫ F.f 0) ≫ total0Read := by rw [hπ]
    _ = (((P.f 2).f 0 ≫ (D.extend emb).ιTotal c 2 0 2 rfl) ≫
        (outerExtensionTotalXIso D 2 2 0 rfl).hom ≫ F.f 0) ≫ total0Read := by rw [hC]
    _ = (((P.f 2).f 0 ≫ ((D.extend emb).ιTotal c 2 0 2 rfl ≫
        (outerExtensionTotalXIso D 2 2 0 rfl).hom)) ≫ F.f 0) ≫ total0Read := by
      simp only [Category.assoc]
    _ = (((P.f 2).f 0 ≫ (((D.extendXIso emb rfl).hom).f 0 ≫
        D.ιTotal c 0 0 0 rfl)) ≫ F.f 0) ≫ total0Read := by rw [hE]
    _ = ((((P.f 2).f 0 ≫ ((D.extendXIso emb rfl).hom).f 0) ≫
        D.ιTotal c 0 0 0 rfl) ≫ F.f 0) ≫ total0Read := by simp only [Category.assoc]
    _ = (D.ιTotal c 0 0 0 rfl ≫ F.f 0) ≫ total0Read := by rw [hP0, Category.id_comp]
    _ = B.ιTotal c 0 0 0 rfl ≫ total0Read := by rw [hF]
    _ = _ := total0Read_cell

private def tailCell20 : (cyclicTwoColumnTail R A).X 2 :=
  ((cyclicTwoColumnSequence R A).g.f 2) (B.ιTotal (.down ℕ) 2 0 2 rfl (word0 a))

/-- The actual quotient, read through the public period-two isomorphism,
retains the nonzero (column 2,row 0) coefficient as entry (1,2)=1. -/
theorem twoColumnTail_column20_entry :
    entry12 (word0Coefficient (tail2Read tailCell20)) = 1 := by
  have h := congrArg (fun f => f (word0 a)) actual_tail_cell20
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h
  rw [show tail2Read tailCell20 = word0 a from h,
    word0Coefficient_word0, matrix_a_entry]

/-- The surviving degree-two quotient value cannot be the zero class. -/
theorem twoColumnTail_column20_nonzero : tailCell20 ≠ 0 := by
  intro h
  have hv := twoColumnTail_column20_entry
  rw [h, map_zero, map_zero, map_zero] at hv
  exact residue_one_ne_zero hv.symm

/-- The same actual quotient kills the (column 0,row 2) pure tensor. -/
theorem twoColumnTail_column02_zero :
    ((cyclicTwoColumnSequence R A).g.f 2)
      (B.ιTotal (.down ℕ) 0 2 2 rfl word2) = 0 := by
  have h := congrArg (fun f => f word2)
    (cyclicTwoColumnProjection_retained R A ⟨0, by decide⟩ 2 2 rfl)
  simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using h

/-- The same actual quotient also kills (column 1,row 1), detecting
the second retained column rather than a one-column cutoff. -/
theorem twoColumnTail_column11_zero :
    ((cyclicTwoColumnSequence R A).g.f 2)
      (B.ιTotal (.down ℕ) 1 1 2 rfl (word1 a e)) = 0 := by
  have h := congrArg (fun f => f (word1 a e))
    (cyclicTwoColumnProjection_retained R A ⟨1, by decide⟩ 1 2 rfl)
  simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using h

private abbrev Odd := (B.partialTotalSuccShortComplex 0).X₃
private def oddBottom : Odd.X 1 ≅ W 0 :=
  (B.signedRow 1).extendXIso (partialTotalOuterEmbedding 1) rfl
private def oddContraction := cyclicFirstSuccessorContractionOfLeftUnit R A e left_unit

private lemma signed_bottom_identity :
    oddContraction.hom 1 2 ≫ Odd.d 2 1 = 𝟙 (Odd.X 1) := by
  have hz : IsZero (Odd.X 0) :=
    (B.signedRow 1).isZero_extend_X (partialTotalOuterEmbedding 1) 0 (by
      intro i hi
      change i + 1 = 0 at hi
      omega)
  have hd : Odd.d 1 0 = 0 := hz.eq_of_tgt _ _
  have h := oddContraction.comm 1
  rw [dNext_eq _ (show (.down ℕ).Rel 1 0 from rfl),
    prevD_eq _ (show (.down ℕ).Rel 2 1 from rfl), hd] at h
  simpa only [HomologicalComplex.id_f, HomologicalComplex.zero_f_apply,
    CategoryTheory.Limits.zero_comp, zero_add, add_zero] using h.symm

private def oddInput : Odd.X 1 := oddBottom.inv (word0 a)
private def oddRead : W 0 := oddBottom.hom
  (Odd.d 2 1 (oddContraction.hom 1 2 oddInput))

/-- The public contraction acts on the actual signed odd quotient:
its bottom homotopy identity reads back as entry (1,2)=1. -/
theorem oddLeftUnit_signed_bottom_entry : entry12 (word0Coefficient oddRead) = 1 := by
  have h := congrArg (fun f => f oddInput) signed_bottom_identity
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h
  have hc := congrArg (fun f => f (word0 a)) oddBottom.inv_hom_id
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at hc
  simp only [oddRead, h, oddInput, hc]
  rw [word0Coefficient_word0, matrix_a_entry]

/-- The signed bottom result is nonzero. -/
theorem oddLeftUnit_signed_bottom_ne_zero : entry12 (word0Coefficient oddRead) ≠ 0 := by
  rw [oddLeftUnit_signed_bottom_entry]
  exact residue_one_ne_zero

/-- The signed bottom result has the positive sign, distinct from -1. -/
theorem oddLeftUnit_signed_bottom_ne_neg_one : entry12 (word0Coefficient oddRead) ≠ -1 := by
  rw [oddLeftUnit_signed_bottom_entry]
  exact residue_one_ne_neg_one

/-- The actual first b′ differential reads the left insertion as
entry (1,2)=1, with the ordered product E₁₁ E₁₂. -/
theorem leftSide_bPrime_bottom_entry :
    entry12 (word0Coefficient (((bPrimeComplex R A).d 1 0) (word1 e a))) = 1 := by
  rw [show ((bPrimeComplex R A).d 1 0) (word1 e a) = word0 (e * a) by
    simpa only [word1, word0, empty_word_function] using
      bPrimeComplex_d_one_tprod R A e (fun _ : Fin 1 => a)]
  rw [word0Coefficient_word0, matrix_ea, matrix_a_entry]

/-- Wrong-side insertion would yield zero under the actual first b′
differential, since E₁₂ E₁₁=0 in the same algebra. -/
theorem wrongSide_bPrime_bottom_zero :
    word0Coefficient (((bPrimeComplex R A).d 1 0) (word1 a e)) = 0 := by
  rw [show ((bPrimeComplex R A).d 1 0) (word1 a e) = word0 (a * e) by
    simpa only [word1, word0, empty_word_function] using
      bPrimeComplex_d_one_tprod R A a (fun _ : Fin 1 => e)]
  rw [word0Coefficient_word0, matrix_ae]

end SBIProviderMatrixBoundaryTests
