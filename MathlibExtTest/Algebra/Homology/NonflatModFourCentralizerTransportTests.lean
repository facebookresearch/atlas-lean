/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.OriginalCentralizerHomologyFunctorMap
public import MathlibExt.Algebra.Homology.HomComplex.ZeroDifferentialClassDetection
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Nonflat tensor transport with nonzero original classes and coefficient two

Take the native functor \(F=(\mathbb Z/4)\otimes_{\mathbb Z}-\) on
\(\mathbb Z\)-modules. Its coefficient module is genuinely nonflat: the
nonzero element \(1\in\mathbb Z/4\) is annihilated by the regular integer \(4\).
The original scalar endomorphism \(4:\mathbb Z\to\mathbb Z\) is nonzero,
but its actual tensor image is zero. The image of scalar \(2\) is nonzero,
different from the identity, square-zero and nonmonic.

For the original complex with term \(\mathbb Z\) in every integer degree
and zero differentials, the scalar-four cocycle gives a nonzero native class
and nonzero native Hom-complex homology in every degree. Its image under the
original tensor class map, and under the chart-defined semilinear native
homology map, is zero. The mapped scalar-one cocycle remains nonzero.
These actual examples distinguish preservation from reflection and use
neither an expected class model nor a flatness premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory CochainComplex.HomComplex

namespace NonflatModFourCentralizerTransport

abbrev C := ModuleCat ℤ
abbrev U : C := ModuleCat.of ℤ ℤ
abbrev T : C := ModuleCat.of ℤ (ZMod 4)

/-- **The comparison functor is actual tensoring with the torsion module.**
The native additive endofunctor sends a \(\mathbb Z\)-module \(M\) to
\((\mathbb Z/4)\otimes_{\mathbb Z}M\).

Source: derived here. -/
def tensorF : C ⥤ C := tensorLeft T

instance : tensorF.Additive := inferInstanceAs (tensorLeft T).Additive

/-- **The original coefficient is multiplication on the regular integer module.**
For \(a\in\mathbb Z\), the endomorphism of \(U=\mathbb Z\) sends \(x\) to \(ax\).

Source: derived here. -/
def scalar (a : ℤ) : End U := End.of (ModuleCat.ofHom (LinearMap.mulLeft ℤ a))

/-- **The original scalar has its literal integer value.**
Multiplication by \(a\) sends the original element \(x\in\mathbb Z\) to \(ax\).

Source: derived here. -/
@[simp]
theorem scalar_apply (a x : ℤ) : (scalar a).asHom x = a * x := rfl

/-- **Scalar four on the original regular module is nonzero.**
Its value on \(1\in\mathbb Z\) is \(4\), so the original endomorphism is nonzero.

Source: derived here. -/
theorem scalar_four_ne_zero : scalar 4 ≠ 0 := by
  intro h
  have hv := congrArg (fun f : End U => f.asHom (1 : ℤ)) h
  change (4 : ℤ) * 1 = 0 at hv
  norm_num at hv

/-- **The actual tensor scalar has its original pure-tensor formula.**
For \(s\in\mathbb Z/4\) and \(m\in\mathbb Z\), tensoring multiplication
by \(a\) sends \(s\otimes m\) to \(s\otimes am\).

Source: derived here. -/
@[simp]
theorem tensor_scalar_apply (a : ℤ) (s : ZMod 4) (m : ℤ) :
    (tensorF.mapEndRingHom U (scalar a)).asHom (s ⊗ₜ[ℤ] m) = s ⊗ₜ[ℤ] (a * m) := rfl

/-- **The native tensor-unit reader gives the actual reduced coefficient.**
On the pure tensor \(1\otimes1\), the original right-unitor readout of the
mapped scalar is \(a\bmod4\).

Source: derived here. -/
theorem tensor_scalar_value (a : ℤ) :
    (ρ_ T).hom
        ((tensorF.mapEndRingHom U (scalar a)).asHom ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ))) =
      (a : ZMod 4) := by
  rw [tensor_scalar_apply, mul_one,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply, Int.smul_one_eq_cast]

/-- **The torsion coefficient module is not flat over the integers.**
Flatness would make multiplication by the regular scalar \(4\) injective,
contradicting its equal values on \(1\) and \(0\) in \(\mathbb Z/4\).

Source: derived here. -/
theorem coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 4) := by
  intro h
  letI := h
  have hi : Function.Injective (fun x : ZMod 4 => (4 : ℤ) • x) :=
    Module.Flat.isSMulRegular_of_isRegular (M := ZMod 4)
      (isRegular_iff_ne_zero.mpr (show (4 : ℤ) ≠ 0 by decide))
  have hz : (4 : ℤ) • (1 : ZMod 4) = (4 : ℤ) • (0 : ZMod 4) := by norm_num
  exact one_ne_zero (hi hz)

/-- **The actual tensor image of the original scalar four is zero.**
Moving the integer scalar to the \(\mathbb Z/4\) factor kills every pure tensor,
so the whole original mapped endomorphism is zero.

Source: derived here. -/
theorem tensor_scalar_four_zero : tensorF.mapEndRingHom U (scalar 4) = 0 := by
  apply End.homEquiv.injective
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro s m
  change s ⊗ₜ[ℤ] ((4 : ℤ) * m) = 0
  have hs : (4 : ℤ) • s = 0 := by
    rw [← Int.cast_smul_eq_zsmul (R := ZMod 4)]
    norm_num
  change s ⊗ₜ[ℤ] ((4 : ℤ) • m) = 0
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', hs, TensorProduct.zero_tmul]

/-- **The mapped coefficient two is genuinely nonzero.**
Its native tensor-unit value is the nonzero element \(2\in\mathbb Z/4\).

Source: derived here. -/
theorem tensor_scalar_two_ne_zero : tensorF.mapEndRingHom U (scalar 2) ≠ 0 := by
  intro h
  have he := congrArg End.asHom h
  have hx := congrArg (fun f : tensorF.obj U ⟶ tensorF.obj U =>
    f ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ))) he
  have hv := congrArg (ρ_ T).hom.hom hx
  rw [LinearMap.map_zero] at hv
  rw [tensor_scalar_value] at hv
  exact (show (2 : ZMod 4) ≠ 0 by decide) hv

/-- **The mapped coefficient two is different from the identity.**
The native tensor-unit reader distinguishes \(2\) from \(1\) in \(\mathbb Z/4\).

Source: derived here. -/
theorem tensor_scalar_two_ne_one : tensorF.mapEndRingHom U (scalar 2) ≠ 1 := by
  intro h
  have he := congrArg End.asHom h
  have hx := congrArg (fun f : tensorF.obj U ⟶ tensorF.obj U =>
    f ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ))) he
  have hv := congrArg (ρ_ T).hom.hom hx
  change (ρ_ T).hom
      ((tensorF.mapEndRingHom U (scalar 2)).asHom
        ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ))) =
    (ρ_ T).hom ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ)) at hv
  rw [tensor_scalar_value, ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
    one_smul] at hv
  exact (show (2 : ZMod 4) ≠ 1 by decide) hv

/-- **The original square of coefficient two is coefficient four.**
Native endomorphism multiplication is reversed composition, and the two
equal multiplication maps give \(2(2x)=4x\) on the original integer module.

Source: derived here. -/
theorem scalar_two_square : scalar 2 * scalar 2 = scalar 4 := by
  apply End.homEquiv.injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) * ((2 : ℤ) * x) = 4 * x
  rw [← mul_assoc]
  norm_num

/-- **The actual mapped coefficient two is square-zero.**
The canonical tensor endomorphism-ring map preserves the original square,
and its actual scalar-four image is zero.

Source: derived here. -/
theorem tensor_scalar_two_square_zero :
    tensorF.mapEndRingHom U (scalar 2) * tensorF.mapEndRingHom U (scalar 2) = 0 := by
  rw [← map_mul, scalar_two_square, tensor_scalar_four_zero]

/-- **The actual mapped coefficient two is not monic.**
Its square-zero relation would force it to be zero if its underlying arrow
were monic, contradicting the original tensor-unit readout.

Source: derived here. -/
theorem tensor_scalar_two_not_mono : ¬ Mono (tensorF.mapEndRingHom U (scalar 2)).asHom := by
  intro h
  letI := h
  have hs := congrArg End.asHom tensor_scalar_two_square_zero
  have hz : (tensorF.mapEndRingHom U (scalar 2)).asHom = 0 :=
    zero_of_comp_mono _ hs
  exact tensor_scalar_two_ne_zero (End.homEquiv.injective hz)

/-- **The actual nonflat tensor functor does not reflect original arrows.**
Faithfulness would reflect the mapped scalar-four equality to the false
original equality \(4:\mathbb Z\to\mathbb Z=0\).

Source: derived here. -/
theorem tensorF_not_faithful : ¬ tensorF.Faithful := by
  intro h
  letI := h
  apply scalar_four_ne_zero
  apply End.homEquiv.injective
  apply tensorF.map_injective
  rw [tensorF.map_zero]
  exact congrArg End.asHom tensor_scalar_four_zero

/-- **The original test complex has the regular integer module in every degree.**
Every differential is literally zero, in both positive and negative degrees.

Source: derived here. -/
def K : CochainComplex C ℤ where
  X _ := U
  d _ _ := 0

private lemma K_d_zero (i j : ℤ) : K.d i j = 0 := rfl

private lemma tensorK_d_zero (i j : ℤ) :
    ((tensorF.mapHomologicalComplex (.up ℤ)).obj K).d i j = 0 := by
  change tensorF.map (0 : U ⟶ U) = 0
  exact tensorF.map_zero

/-- **The original scalar cocycle has its same component in every integer degree.**
For \(n,a\in\mathbb Z\), all components are multiplication by \(a\), and
the native Hom-complex differential is zero by the actual differentials of \(K\).

Source: derived here. -/
def scalarCocycle (n a : ℤ) : Cocycle K K n :=
  Cocycle.mk (Cochain.mk (fun _ _ _ => (scalar a).asHom)) (n + 1) rfl
    (delta_eq_zero_of_zeroDifferentials K_d_zero K_d_zero n (n + 1) _)

/-- **The original scalar cocycle has its literal component value.**
At every admissible degree pair, it sends \(x\in\mathbb Z\) to \(ax\).

Source: derived here. -/
@[simp]
theorem scalarCocycle_v (n a p q : ℤ) (hpq : p + n = q) (x : ℤ) :
    (scalarCocycle n a).val.v p q hpq x = a * x := rfl

/-- **The client class is the original native scalar-cocycle class.**
For every integer \(n,a\), this is the existing quotient class of the actual scalar cocycle.

Source: derived here. -/
def scalarClass (n a : ℤ) : CohomologyClass K K n :=
  CohomologyClass.mk (scalarCocycle n a)

/-- **Every nonzero integer scalar gives a nonzero original class in every degree.**
The component at \((0,n)\) evaluates to \(a\) on \(1\), and the native
class projection is injective for the original zero-differential complex.

Source: derived here. -/
theorem scalarClass_ne_zero (n a : ℤ) (ha : a ≠ 0) : scalarClass n a ≠ 0 := by
  apply mk_ne_zero_of_zeroDifferentials K_d_zero K_d_zero n
  intro h
  have hv := congrArg (fun z : Cocycle K K n => z.val.v 0 n (zero_add n) (1 : ℤ)) h
  change a * 1 = 0 at hv
  exact ha (by simpa only [mul_one] using hv)

/-- **The actual tensor class map kills the nonzero scalar-four class in every degree.**
Its mapped original cocycle has zero components because the actual tensor
endomorphism of scalar four is zero.

Source: derived here. -/
theorem tensor_scalarClass_four_zero (n : ℤ) :
    CohomologyClass.functorMap tensorF (scalarClass n 4) = 0 := by
  change CohomologyClass.functorMap tensorF
    (CohomologyClass.mk (scalarCocycle n 4)) = 0
  rw [CohomologyClass.functorMap_mk]
  have hc : Cocycle.functorMap tensorF (scalarCocycle n 4) = 0 := by
    apply Subtype.ext
    ext p q hpq : 1
    change tensorF.map (scalar 4).asHom = 0
    exact congrArg End.asHom tensor_scalar_four_zero
  rw [hc]
  exact (CohomologyClass.mkAddMonoidHom _ _ n).map_zero

/-- **The mapped scalar-one class remains nonzero in every integer degree.**
The actual tensor-unit component of its mapped cocycle reads \(1\in\mathbb Z/4\),
and the mapped complex retains zero differentials.

Source: derived here. -/
theorem tensor_scalarClass_one_ne_zero (n : ℤ) :
    CohomologyClass.functorMap tensorF (scalarClass n 1) ≠ 0 := by
  rw [show scalarClass n 1 = CohomologyClass.mk (scalarCocycle n 1) by rfl,
    CohomologyClass.functorMap_mk]
  apply mk_ne_zero_of_zeroDifferentials tensorK_d_zero tensorK_d_zero n
  intro h
  have hx := congrArg (fun z : Cocycle
      ((tensorF.mapHomologicalComplex (.up ℤ)).obj K)
      ((tensorF.mapHomologicalComplex (.up ℤ)).obj K) n =>
    z.val.v 0 n (zero_add n) ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ))) h
  have hv := congrArg (ρ_ T).hom.hom hx
  rw [LinearMap.map_zero] at hv
  change (ρ_ T).hom
      ((tensorF.mapEndRingHom U (scalar 1)).asHom
        ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ))) = 0 at hv
  rw [tensor_scalar_value] at hv
  exact one_ne_zero hv

/-- **Scalar four gives nonzero actual original Hom-complex homology.**
For every integer degree, this is the inverse of the existing native class chart
applied to the original scalar-four class, and it is nonzero.

Source: derived here. -/
theorem scalar_four_native_homology_nonzero (n : ℤ) :
    (homologyAddEquiv K K n).symm (scalarClass n 4) ≠ 0 := by
  intro h
  have hc := congrArg (homologyAddEquiv K K n) h
  apply scalarClass_ne_zero n 4 (by decide)
  simpa only [AddEquiv.apply_symm_apply, map_zero] using hc

/-- **The original coefficient-two chain map is explicit in every component.**
The map of \(K\) has multiplication by \(2\) in every degree and commutes
with the original zero differentials.

Source: derived here. -/
def chainScalarTwo : End K := End.of
  { f _ := (scalar 2).asHom
    comm' := by intro i j hij; simp [K] }

/-- **The semilinear native homology map kills the nonzero scalar-four homology.**
Use the original chain coefficient \(2\) to select the centralizer module
structure. The chart square of the actual tensor homology map sends the
nonzero scalar-four original homology class to zero in every integer degree.

Source: derived here. -/
theorem tensor_scalar_four_native_homology_zero (n : ℤ) :
    originalCentralizerHomologyMap K K n chainScalarTwo tensorF
      ((homologyAddEquiv K K n).symm (scalarClass n 4)) = 0 := by
  apply (homologyAddEquiv ((tensorF.mapHomologicalComplex (.up ℤ)).obj K)
    ((tensorF.mapHomologicalComplex (.up ℤ)).obj K) n).injective
  rw [originalCentralizerHomologyMap_chart, AddEquiv.apply_symm_apply, map_zero]
  exact tensor_scalarClass_four_zero n

/-- **The positive-degree control is nonzero before actual tensor transport.**
The original degree-one scalar-four homology is nonzero and has zero actual tensor image.

Source: derived here. -/
theorem positive_degree_nonflat_control :
    (homologyAddEquiv K K 1).symm (scalarClass 1 4) ≠ 0 ∧
      originalCentralizerHomologyMap K K 1 chainScalarTwo tensorF
        ((homologyAddEquiv K K 1).symm (scalarClass 1 4)) = 0 :=
  ⟨scalar_four_native_homology_nonzero 1, tensor_scalar_four_native_homology_zero 1⟩

/-- **The negative-degree control is nonzero before actual tensor transport.**
The original degree-minus-two scalar-four homology is nonzero and has zero actual tensor image.

Source: derived here. -/
theorem negative_degree_nonflat_control :
    (homologyAddEquiv K K (-2)).symm (scalarClass (-2) 4) ≠ 0 ∧
      originalCentralizerHomologyMap K K (-2) chainScalarTwo tensorF
        ((homologyAddEquiv K K (-2)).symm (scalarClass (-2) 4)) = 0 :=
  ⟨scalar_four_native_homology_nonzero (-2), tensor_scalar_four_native_homology_zero (-2)⟩

end NonflatModFourCentralizerTransport
