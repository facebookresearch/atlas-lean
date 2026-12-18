/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.ModFourLocalCoefficientKernelImageTests
public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveHomologyReader

/-!
# Genuine failure of the native local preservation input

The nonflat two-coordinate tensor preserves the actual zero homology data.
It does not preserve the native data of the original unbounded double complex,
whose homology is zero but whose mapped original coordinate class is genuinely
nonzero. Native homology comparison and the actual projective reader give the
contradiction, without claiming a global absence or a desired homology outcome.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourLocalPreservationFailure

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourDoubleComplexProjective
open MathlibExtTest.ModFourTensorCoefficientMatrix
open MathlibExtTest.ModFourLocalCoefficientKernelImageTests

private instance : tensorVectorCoefficient.Additive := by infer_instance

/-- **The actual nonflat tensor cannot preserve the native data of the double complex.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, $V=M^2$, actual nonflat
$U=V\otimes_R-$, original unbounded $K^n=R,d_K=2$ and $n\in\mathbb Z$.
The native left homology data of $K.sc(n)$ is not preserved by $U$.
Otherwise its actual native homology comparison would identify the mapped
homology with $U(H^nK)=0$. The retained nonzero coordinate class from the actual
free projective source $P=R$ and native reader contradict that result.
No mapped-source projectivity or vanishing outcome is assumed.

Source: derived here. -/
lemma nonflat_double_data_not_preserved (n : ℤ) :
    ¬ (doubleComplex.sc n).leftHomologyData.IsPreservedBy tensorVectorCoefficient := by
  intro hp
  letI : (doubleComplex.sc n).leftHomologyData.IsPreservedBy tensorVectorCoefficient := hp
  letI : tensorVectorCoefficient.PreservesLeftHomologyOf (doubleComplex.sc n) :=
    Functor.PreservesLeftHomologyOf.mk' (F := tensorVectorCoefficient)
      (doubleComplex.sc n).leftHomologyData
  have ho : IsZero (doubleComplex.homology n) := (doubleComplex_exactAt n).isZero_homology
  have ht : IsZero (tensorVectorCoefficient.obj (doubleComplex.homology n)) :=
    tensorVectorCoefficient.map_isZero ho
  let e := (doubleComplex.sc n).mapHomologyIso tensorVectorCoefficient
  have he : e.hom = 0 := ht.eq_of_tgt _ _
  have hi : 𝟙 (vectorComplex.homology n) = 0 := by
    calc
      𝟙 _ = e.hom ≫ e.inv := e.hom_inv_id.symm
      _ = 0 := by rw [he, zero_comp]
  have hm : IsZero (vectorComplex.homology n) := (IsZero.iff_id_eq_zero _).2 hi
  apply coordinateClassZero_ne_zero n
  apply (projectiveHomologyReader P vectorComplex n).injective
  rw [map_zero]
  exact hm.eq_of_tgt _ _

/-- **The actual tensor preserves one native local data set and fails another.**
For $R=\mathbb Z/4$, actual nonflat $U=(\mathbb Z/2)^2\otimes_R-$,
native $S_0=(R\xrightarrow{0}R\xrightarrow{0}R)$ with its zero data $h_0$,
original unbounded $K^n=R,d_K=2$ and $n\in\mathbb Z$, one has
$h_0$ preserved by $U$ and the native $K.sc(n)$ data not preserved.
Both assertions concern actual native kernel/boundary-cokernel properties,
so the positive zero-data comparison does not assert global exactness.

Source: derived here. -/
lemma nonflat_two_local_preservation_outcomes (n : ℤ) :
    localZeroData.IsPreservedBy tensorVectorCoefficient ∧
      ¬ (doubleComplex.sc n).leftHomologyData.IsPreservedBy tensorVectorCoefficient :=
  ⟨nonflat_local_data_preserved.1, nonflat_double_data_not_preserved n⟩

end MathlibExtTest.ModFourLocalPreservationFailure
