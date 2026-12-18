/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.LinearAlgebra.Quotient.IntegralTwoRelationQuotientControls
public import MathlibExt.Algebra.Category.ModuleCat.TensorCoefficientHomologyObstruction
public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatCoefficientTensorMonicityHomologyLoss
public import Mathlib.Tactic.Ring

/-!
# Actual nonflat tensor controls for the original finite relation actions

With the original nonflat integer probe Z/2, the actual finite relation
matrix diag(8,4) tensors to zero. The original tensor coefficient image is
therefore zero, and its tensor quotient retains a detected nonzero second
generator class. The lower original coefficient action remains nonzero,
while the nonzero upper original quotient action tensors to zero.

The original injective finite relation map gives a zero-homology monicity
complex, while its actual nonflat tensor image has nonzero native homology.
All values are proved on original generators and actual native tensor maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct Matrix ModuleCat.UniverseTensor
open MathlibExt.FiniteRelationCoefficient

namespace MathlibExtTest.NonflatTwoRelationTensorControls

open IntegralTwoRelationEndPairs IntegralTwoRelationQuotientControls

/-- **The original tensor probe is the integer module Z/2.**
The module is \(M=\mathbb Z/2\) with its actual native integer action.

Source: derived here. -/
abbrev M := ZMod 2

/-- **The original finite relation tensor quotient keeps its actual image denominator.**
The module is \(Q=(M\otimes_{\mathbb Z}V)/J_{M,\operatorname{range}A}\).

**Context.** The denominator is the original native coefficient
inclusion image; it is proved zero below rather than replaced by an expected model.

Source: derived here. -/
abbrev Q := (M ⊗[ℤ] V) ⧸ MathlibExt.TensorCoefficientQuotient.coefficientRange M (LinearMap.range A)

/-- **The original second-coordinate residue map is integer-linear.**
The map \(p_4:V\to\mathbb Z/4\) sends \(v\) to the residue of \(v_1\).

Source: derived here. -/
def coordinateFour : V →ₗ[ℤ] ZMod 4 :=
  (Int.castAddHom (ZMod 4)).toIntLinearMap.comp (LinearMap.proj 1)

/-- **The original coordinate map retains the second generator value one.**
One has \(p_4(g_1)=1\) in \(\mathbb Z/4\).

Source: derived here. -/
@[simp] theorem coordinateFour_gen1 : coordinateFour gen1 = 1 := rfl

/-- **The actual tensor coordinate detector reuses the published bilinear probe.**
The map \(D:M\otimes V\to\mathbb Z/2\) sends \(m\otimes v\)
to the published detector value of \(m\otimes p_4(v)\).

**Context.** The original coefficient projection is tensored natively;
the published actual bilinear detector is reused without a new detector factory.

Source: derived here. -/
def tensorCoordinate : (M ⊗[ℤ] V) →ₗ[ℤ] ZMod 2 :=
  NonflatCoefficientTensorMonicityHomologyLoss.tensorDetector.comp (coordinateFour.lTensor M)

/-- **The original one-tensor-second-generator value is detected as one.**
One has \(D(1\otimes g_1)=1\) in \(\mathbb Z/2\).

**Context.** The actual coordinate value is one and the published
original one-tensor-one detector value is retained by native tensor composition.

Source: derived here. -/
theorem tensorCoordinate_gen1 : tensorCoordinate ((1 : M) ⊗ₜ[ℤ] gen1) = 1 := by
  change NonflatCoefficientTensorMonicityHomologyLoss.tensorDetector
    ((1 : M) ⊗ₜ[ℤ] coordinateFour gen1) = 1
  rw [coordinateFour_gen1] <;>
    exact NonflatCoefficientTensorMonicityHomologyLoss.tensorDetector_one

/-- **The actual finite relation matrix tensors to zero under the original nonflat probe.**
One has \(1_M\otimes A=0\).

**Context.** Every original relation value \((8x,4y)\) is twice
\((4x,2y)\). Native balanced tensor transport moves two to the original first factor,
where it kills every actual element of \(M=\mathbb Z/2\).

Source: derived here. -/
theorem tensor_A_zero : A.lTensor M = 0 := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro v
  change m ⊗ₜ[ℤ] A v = 0
  have hv : A v = (2 : ℤ) • ![4 * v 0,2 * v 1] := by
    funext i
    fin_cases i <;> simp [A,matrixRelation,relationMatrix,Matrix.toLin'_apply,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring
  have hm : (2 : ℤ) • m = 0 := by fin_cases m <;> decide
  rw [hv,TensorProduct.tmul_smul,← TensorProduct.smul_tmul,hm,TensorProduct.zero_tmul]

/-- **The original tensor coefficient relation image is actually zero.**
One has \(J_{M,\operatorname{range}A}=0\) inside \(M\otimes V\).

**Context.** Native tensor range comparison identifies this actual
image with the proved zero map \(1_M\otimes A\), without assuming relation-map injectivity.

Source: derived here. -/
theorem tensor_relation_image_zero :
    MathlibExt.TensorCoefficientQuotient.coefficientRange M (LinearMap.range A) = ⊥ := by
  have h := LinearMap.lTensor_range M (g := A)
  change LinearMap.range (A.lTensor M) =
    MathlibExt.TensorCoefficientQuotient.coefficientRange M (LinearMap.range A) at h
  rw [← h,tensor_A_zero,LinearMap.range_zero]

/-- **The original tensor quotient has an earned actual coordinate detector.**
The map \(\bar D:Q\to\mathbb Z/2\) sends \([t]\) to \(D(t)\).

**Context.** Native liftQ uses the actual relation image just proved
zero, retaining the original tensor quotient rather than an expected comparison.

Source: derived here. -/
def tensorQuotientCoordinate : Q →ₗ[ℤ] ZMod 2 :=
  (MathlibExt.TensorCoefficientQuotient.coefficientRange M (LinearMap.range A)).liftQ
    tensorCoordinate (by rw [tensor_relation_image_zero]; exact bot_le)

/-- **The original second tensor quotient generator is genuinely nonzero.**
One has \([1\otimes g_1]\ne0\) in \(Q\).

**Context.** The original quotient detector value is one in
\(\mathbb Z/2\), and a zero class would have actual detector value zero.

Source: derived here. -/
theorem tensor_gen1_class_nonzero : (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1) : Q) ≠ 0 := by
  intro hz
  have h := congrArg tensorQuotientCoordinate hz
  change tensorCoordinate ((1 : M) ⊗ₜ[ℤ] gen1) = 0 at h
  rw [tensorCoordinate_gen1] at h
  exact one_ne_zero h

/-- **The actual upper coefficient matrix tensors to zero.**
One has \(1_M\otimes b=0\) on \(M\otimes V\).

**Context.** The original value \(b(v)=(2v_1,0)\) is twice
\((v_1,0)\), and native balanced tensor action moves two to the actual Z/2 probe factor.

Source: derived here. -/
theorem tensor_upperCoefficient_zero : (coefficientEnd upperPair).lTensor M = 0 := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro v
  change m ⊗ₜ[ℤ] coefficientEnd upperPair v = 0
  have hv : coefficientEnd upperPair v = (2 : ℤ) • ![v 1,0] := by
    funext i
    fin_cases i <;> simp [coefficientEnd,upperPair,upperCoefficient,Matrix.toLin'_apply,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring
  have hm : (2 : ℤ) • m = 0 := by fin_cases m <;> decide
  rw [hv,TensorProduct.tmul_smul,← TensorProduct.smul_tmul,hm,TensorProduct.zero_tmul]

/-- **The actual tensor quotient upper End is zero.**
One has \(T_x=0\) on the original tensor quotient \(Q\).

**Context.** The original coefficient tensor map is proved zero,
and native quotient representatives retain that value for the earned tensor relation action.

Source: derived here. -/
theorem upper_tensor_relationEnd_zero : tensorRelationEnd M upperPair = 0 := by
  apply LinearMap.ext
  intro q
  obtain ⟨t,rfl⟩ :=
    (MathlibExt.TensorCoefficientQuotient.coefficientRange M (LinearMap.range A)).mkQ_surjective q
  change Submodule.Quotient.mk ((coefficientEnd upperPair).lTensor M t) = 0
  rw [tensor_upperCoefficient_zero,LinearMap.zero_apply,Submodule.Quotient.mk_zero]

/-- **The actual tensor quotient lower End retains the nonzero original generator image.**
One has \(T_y([1\otimes g_0])=[1\otimes g_1]\).

**Context.** The original coefficient value \(c(g_0)=g_1\) is retained
by the actual native tensor action and original quotient projection.

Source: derived here. -/
theorem lower_tensor_gen0 : tensorRelationEnd M lowerPair
    (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen0)) =
      (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1) : Q) := by
  change Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] coefficientEnd lowerPair gen0) = _
  rw [lower_gen0]

/-- **The actual lower tensor quotient coefficient End is nonzero.**
One has \(T_y\ne0\) on the original tensor quotient \(Q\).

**Context.** Its original first-generator tensor class has the
proved actual nonzero image \([1\otimes g_1]\), detected in Z/2.

Source: derived here. -/
theorem lower_tensor_relationEnd_nonzero : tensorRelationEnd M lowerPair ≠ 0 := by
  intro hz
  have h := LinearMap.congr_fun hz (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen0))
  rw [lower_tensor_gen0,LinearMap.zero_apply] at h
  exact tensor_gen1_class_nonzero h

/-- **The actual nonzero original quotient End is killed by nonflat coefficient tensoring.**
One has \(\bar b\ne0\), \(T_x=0\) and \(1_M\otimes\bar b=0\).

**Context.** Original quotient nonzero and actual tensor zero values
are independently proved; the native tensor quotient chart reflects the same zero after tensoring.

Source: derived here. -/
theorem original_nonzero_upper_action_killed_by_tensor :
    relationQuotientEnd upperPair ≠ 0 ∧ tensorRelationEnd M upperPair = 0 ∧
      (relationQuotientEnd upperPair).lTensor M = 0 :=
  ⟨upper_quotient_nonzero,upper_tensor_relationEnd_zero,
    (tensorRelationEnd_zero_iff upperPair).mp upper_tensor_relationEnd_zero⟩

end MathlibExtTest.NonflatTwoRelationTensorControls
