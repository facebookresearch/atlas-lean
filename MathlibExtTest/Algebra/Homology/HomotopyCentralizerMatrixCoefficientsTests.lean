/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.HomotopyCoefficientRetract
public import MathlibExtTest.Algebra.Homology.AllDegreeMatrixHomComplexTests
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Nonzero matrix centralizer coefficients in positive and negative degrees

Use the existing regular-module zero-differential complex \(K\) over
\(S=M_2(\mathbb Z/4)\). Its original degree-\(n\) cocycle \(x_a\) is right
multiplication by \(a\), and its actual class evaluates to \(a\). A coefficient
\(\theta\) acts by the native shifted homotopy endomorphism of right
multiplication; consequently \(\theta[x_a]=[x_{a\theta}]\).

The nonzero class \([x_{E_{12}}]\) is killed by the projector \(E_{11}\).
The centralizing coefficient \(E_{22}\) preserves it, whereas \(E_{21}\)
sends it to \([x_{E_{11}}]\) and leaves the projector kernel. The nonzero
coefficient \(2I\) kills the nonzero class \([x_{2E_{12}}]\). These are actual
native class and homology controls in degree \(1\) and degree \(-2\), with
the same original complex and no homology-vanishing premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CochainComplex.HomComplex
open MatrixScalarHomotopyCoherence AllDegreeMatrixHomComplex

namespace HomotopyCentralizerMatrixCoefficients

def projector : S := !![1, 0; 0, 0]
def kernelMatrix : S := !![0, 1; 0, 0]
def stableMatrix : S := !![0, 0; 0, 1]
def escapingMatrix : S := !![0, 0; 1, 0]
def torsionMatrix : S := kernelMatrix * (2 : S)

def matrixEnd (a : S) : End K := End.of (Cocycle.homOf (rightCocycle a 0))

def homotopyScalar (n : ℤ) (a : S) :
    End ((HomotopyCategory.quotient C (.up ℤ)).obj (K⟦n⟧)) :=
  ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) n) ⋙
    HomotopyCategory.quotient C (.up ℤ)).mapEnd (matrixEnd a)

local instance classModule (n : ℤ) :
    Module (End ((HomotopyCategory.quotient C (.up ℤ)).obj (K⟦n⟧)))
      (CohomologyClass K K n) :=
  moduleOfHomotopyCoefficients K K n (RingHom.id _)

local instance homologyModule (n : ℤ) :
    Module (End ((HomotopyCategory.quotient C (.up ℤ)).obj (K⟦n⟧)))
      ((HomComplex K K).homology n) :=
  homologyModuleOfHomotopyCoefficients K K n (RingHom.id _)

/-- **The actual matrix coefficient has its original ordered class value.**
On the existing complex \(K\), the homotopy coefficient of right multiplication
by \(b\) sends \([x_a]\) in every integer degree to \([x_{ab}]\).

Source: derived here.
-/
theorem homotopyScalar_rightClass (n : ℤ) (a b : S) :
    homotopyScalar n b • rightClass a n = rightClass (a * b) n := by
  change (((CategoryTheory.shiftFunctor (CochainComplex C ℤ) n) ⋙
      HomotopyCategory.quotient C (.up ℤ)).mapEnd (matrixEnd b)) •
        CohomologyClass.mk (rightCocycle a n) = CohomologyClass.mk (rightCocycle (a * b) n)
  rw [mapEnd_smul_eq_original_comp, CohomologyClass.comp_mk]
  apply congrArg CohomologyClass.mk
  apply Subtype.ext
  ext p q hpq : 1
  subst q
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  change rightMul a ≫ rightMul b = rightMul (a * b)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x * a) * b = x * (a * b)
  exact mul_assoc x a b

/-- **Zero is the zero original matrix class.**
The existing right-multiplication cocycle of the zero matrix is the native
zero cocycle in every degree, so its original quotient class is zero.

Source: derived here.
-/
theorem rightClass_zero (n : ℤ) : rightClass (0 : S) n = 0 := by
  change CohomologyClass.mk (rightCocycle (0 : S) n) = 0
  have h : rightCocycle (0 : S) n = 0 := by
    apply Subtype.ext
    ext p q hpq : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x * (0 : S) = 0
    exact mul_zero x
  rw [h, CohomologyClass.mk_zero]

/-- **A nonzero matrix has a nonzero original class in every degree.**
The existing native class evaluation reads \([x_a]\) as \(a\); hence
\(a\ne0\) implies \([x_a]\ne0\), including positive and negative degrees.

Source: derived here.
-/
theorem rightClass_ne_zero (n : ℤ) (a : S) (ha : a ≠ 0) : rightClass a n ≠ 0 := by
  intro h
  have hv := congrArg (classValue n) h
  rw [classValue_rightClass, map_zero] at hv
  exact ha hv

/-- **The projector kills a nonzero original class.**
In every integer degree, right multiplication by \(E_{11}\) kills
\([x_{E_{12}}]\), whose actual matrix value is nonzero.

Source: derived here.
-/
theorem projector_kernel_nonzero (n : ℤ) :
    rightClass kernelMatrix n ≠ 0 ∧
      homotopyScalar n projector • rightClass kernelMatrix n = 0 := by
  constructor
  · exact rightClass_ne_zero n kernelMatrix (by decide)
  · rw [homotopyScalar_rightClass, show kernelMatrix * projector = 0 by decide,
      rightClass_zero]

/-- **The centralizing diagonal coefficient preserves the actual kernel class.**
For the actual matrix coefficients in every integer degree,
\(E_{12}E_{22}=E_{12}\), so \(E_{22}\) fixes the nonzero kernel class.

Source: derived here.
-/
theorem stable_coefficient_fixes_kernel (n : ℤ) :
    homotopyScalar n stableMatrix • rightClass kernelMatrix n = rightClass kernelMatrix n := by
  rw [homotopyScalar_rightClass, show kernelMatrix * stableMatrix = kernelMatrix by decide]

/-- **The diagonal coefficient belongs to the actual homotopy centralizer.**
The native chain endomorphisms of right multiplication by \(E_{11}\) and
\(E_{22}\) commute. Their shifted homotopy images therefore commute in
every integer degree, giving an actual centralizer element.

Source: derived here.
-/
theorem stable_coefficient_mem_centralizer (n : ℤ) :
    homotopyScalar n stableMatrix ∈
      Subring.centralizer ({homotopyScalar n projector} : Set (End _)) := by
  have h : Commute (matrixEnd projector) (matrixEnd stableMatrix) := by
    change matrixEnd projector * matrixEnd stableMatrix =
      matrixEnd stableMatrix * matrixEnd projector
    apply End.ext
    ext p : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x * stableMatrix) * projector = (x * projector) * stableMatrix
    rw [mul_assoc, mul_assoc, show stableMatrix * projector = 0 by decide,
      show projector * stableMatrix = 0 by decide]
  exact mapEnd_mem_homotopy_centralizer K K n (matrixEnd projector) (matrixEnd stableMatrix) h

/-- **An off-diagonal coefficient leaves the actual projector kernel.**
In every degree, \(E_{12}E_{21}=E_{11}\), and the projector fixes that
nonzero class. Thus the off-diagonal coefficient sends a genuine kernel
class outside the kernel.

Source: derived here.
-/
theorem escaping_coefficient_leaves_kernel (n : ℤ) :
    homotopyScalar n projector •
      (homotopyScalar n escapingMatrix • rightClass kernelMatrix n) = rightClass projector n := by
  rw [homotopyScalar_rightClass, show kernelMatrix * escapingMatrix = projector by decide,
    homotopyScalar_rightClass, show projector * projector = projector by decide]

/-- **Centralization is necessary for the displayed kernel-preservation assertion.**
The actual coefficient \(E_{21}\) is outside the homotopy centralizer of
\(E_{11}\): membership would preserve its kernel, contradicting the nonzero
class \([x_{E_{11}}]\) reached from \([x_{E_{12}}]\).

Source: derived here.
-/
theorem escaping_coefficient_not_mem_centralizer (n : ℤ) :
    homotopyScalar n escapingMatrix ∉
      Subring.centralizer ({homotopyScalar n projector} : Set (End _)) := by
  intro h
  have hc : homotopyScalar n projector * homotopyScalar n escapingMatrix =
      homotopyScalar n escapingMatrix * homotopyScalar n projector :=
    (Subring.mem_centralizer_iff.mp h) _ (by simp)
  have hz : homotopyScalar n projector •
      (homotopyScalar n escapingMatrix • rightClass kernelMatrix n) = 0 := by
    rw [← mul_smul, hc, mul_smul, (projector_kernel_nonzero n).2, smul_zero]
  rw [escaping_coefficient_leaves_kernel] at hz
  exact rightClass_ne_zero n projector (by decide) hz

/-- **A nonzero two-torsion matrix class is killed by the actual coefficient \(2I\).**
The concrete matrix \(2E_{12}\) is nonzero over \(\mathbb Z/4\), while
\((2E_{12})(2I)=0\). Both facts descend to the actual all-degree classes.

Source: derived here.
-/
theorem coefficient_two_nonzero_kernel (n : ℤ) :
    rightClass torsionMatrix n ≠ 0 ∧
      homotopyScalar n (2 : S) • rightClass torsionMatrix n = 0 := by
  constructor
  · exact rightClass_ne_zero n torsionMatrix (by decide)
  · rw [homotopyScalar_rightClass, show torsionMatrix * (2 : S) = 0 by decide,
      rightClass_zero]

/-- **The actual homotopy coefficient \(2I\) is nonzero.**
Its action on \([x_{E_{11}}]\) has nonzero matrix value \(2E_{11}\), so the
shifted homotopy endomorphism \(\sigma_n(2I)\) is nonzero in every degree.

Source: derived here.
-/
theorem coefficient_two_ne_zero (n : ℤ) : homotopyScalar n (2 : S) ≠ 0 := by
  intro h
  have hz : homotopyScalar n (2 : S) • rightClass projector n = 0 := by
    rw [h, zero_smul]
  rw [homotopyScalar_rightClass] at hz
  exact rightClass_ne_zero n (projector * (2 : S)) (by decide) hz

/-- **The coefficient \(2I\) is a genuine nonidentity homotopy endomorphism.**
It sends \([x_{E_{12}}]\) to the distinct class \([x_{2E_{12}}]\), as
detected by the existing original matrix-value reader.

Source: derived here.
-/
theorem coefficient_two_ne_one (n : ℤ) : homotopyScalar n (2 : S) ≠ 1 := by
  intro h
  have he : rightClass (kernelMatrix * (2 : S)) n = rightClass kernelMatrix n := by
    rw [← homotopyScalar_rightClass, h, one_smul]
  have hv := congrArg (classValue n) he
  rw [classValue_rightClass, classValue_rightClass] at hv
  exact (by decide : kernelMatrix * (2 : S) ≠ kernelMatrix) hv

/-- **The nonzero coefficient \(2I\) is not a monomorphism in the native homotopy category.**
Its actual right action kills the nonzero class \([x_{2E_{12}}]\). The native
class chart is an additive equivalence to homotopy morphisms, so categorical
monicity would force that original class to be zero.

Source: derived here.
-/
theorem coefficient_two_not_mono (n : ℤ) : ¬ Mono (homotopyScalar n (2 : S)).asHom := by
  intro h
  letI := h
  have hz := (coefficient_two_nonzero_kernel n).2
  have he : CohomologyClass.homAddEquiv K K n (rightClass torsionMatrix n) ≫
      (homotopyScalar n (2 : S)).asHom =
    CohomologyClass.homAddEquiv K K n (0 : CohomologyClass K K n) ≫
      (homotopyScalar n (2 : S)).asHom := by
    rw [← homAddEquiv_homotopyCoefficients, ← homAddEquiv_homotopyCoefficients, hz,
      smul_zero]
  have hc := (cancel_mono (homotopyScalar n (2 : S)).asHom).1 he
  exact (coefficient_two_nonzero_kernel n).1
    ((CohomologyClass.homAddEquiv K K n).injective hc)

def nativeHomologyClass (n : ℤ) (a : S) : (HomComplex K K).homology n :=
  (homologyAddEquiv K K n).symm (rightClass a n)

/-- **A nonzero matrix gives nonzero native Hom-complex homology.**
The native homology class of \(a\ne0\) has original class chart \([x_a]\),
so it is nonzero in every integer degree of the original Hom complex.

Source: derived here.
-/
theorem nativeHomologyClass_ne_zero (n : ℤ) (a : S) (ha : a ≠ 0) :
    nativeHomologyClass n a ≠ 0 := by
  intro h
  have hc := congrArg (homologyAddEquiv K K n) h
  rw [nativeHomologyClass, AddEquiv.apply_symm_apply, map_zero] at hc
  exact rightClass_ne_zero n a ha hc

/-- **The actual native homology projector kills a nonzero class.**
The original homology chart preserves the coefficient action, so the native
homology class of \(E_{12}\) is nonzero and killed by \(\sigma_n(E_{11})\).

Source: derived here.
-/
theorem nativeHomology_projector_kernel_nonzero (n : ℤ) :
    nativeHomologyClass n kernelMatrix ≠ 0 ∧
      homotopyScalar n projector • nativeHomologyClass n kernelMatrix = 0 := by
  constructor
  · exact nativeHomologyClass_ne_zero n kernelMatrix (by decide)
  · apply (homologyAddEquiv K K n).injective
    rw [homologyAddEquiv_homotopyCoefficients, map_zero]
    change homotopyScalar n projector •
      homologyAddEquiv K K n ((homologyAddEquiv K K n).symm (rightClass kernelMatrix n)) = 0
    rw [AddEquiv.apply_symm_apply, (projector_kernel_nonzero n).2]

/-- **Degree-one nonzero kernel control.**
The original native Hom-complex homology in degree \(1\) has a nonzero
matrix class killed by the actual projector coefficient.

Source: derived here.
-/
theorem degree_one_native_kernel_nonzero :
    nativeHomologyClass 1 kernelMatrix ≠ 0 ∧
      homotopyScalar 1 projector • nativeHomologyClass 1 kernelMatrix = 0 :=
  nativeHomology_projector_kernel_nonzero 1

/-- **Negative-degree nonzero kernel control.**
The same original complex in degree \(-2\) has a nonzero native homology
class killed by the actual projector coefficient.

Source: derived here.
-/
theorem degree_minus_two_native_kernel_nonzero :
    nativeHomologyClass (-2) kernelMatrix ≠ 0 ∧
      homotopyScalar (-2) projector • nativeHomologyClass (-2) kernelMatrix = 0 :=
  nativeHomology_projector_kernel_nonzero (-2)

/-- **Degree-one centralizer-preservation control.**
The actual degree-one homotopy coefficient of \(E_{22}\) centralizes the
projector and fixes the nonzero original \(E_{12}\) class.

Source: derived here.
-/
theorem degree_one_centralizer_preserves :
    homotopyScalar 1 stableMatrix ∈
        Subring.centralizer ({homotopyScalar 1 projector} : Set (End _)) ∧
      homotopyScalar 1 stableMatrix • rightClass kernelMatrix 1 = rightClass kernelMatrix 1 :=
  ⟨stable_coefficient_mem_centralizer 1, stable_coefficient_fixes_kernel 1⟩

/-- **Negative-degree centralizer-preservation control.**
In degree \(-2\), the actual coefficient \(E_{22}\) remains in the
homotopy centralizer and fixes the same original matrix kernel class.

Source: derived here.
-/
theorem degree_minus_two_centralizer_preserves :
    homotopyScalar (-2) stableMatrix ∈
        Subring.centralizer ({homotopyScalar (-2) projector} : Set (End _)) ∧
      homotopyScalar (-2) stableMatrix • rightClass kernelMatrix (-2) =
        rightClass kernelMatrix (-2) :=
  ⟨stable_coefficient_mem_centralizer (-2), stable_coefficient_fixes_kernel (-2)⟩

/-- **Degree-one off-diagonal escape control.**
The actual coefficient \(E_{21}\) is outside the degree-one homotopy
centralizer and sends a projector-kernel class to the nonzero \(E_{11}\) class.

Source: derived here.
-/
theorem degree_one_off_diagonal_escape :
    homotopyScalar 1 escapingMatrix ∉
        Subring.centralizer ({homotopyScalar 1 projector} : Set (End _)) ∧
      homotopyScalar 1 projector •
        (homotopyScalar 1 escapingMatrix • rightClass kernelMatrix 1) = rightClass projector 1 :=
  ⟨escaping_coefficient_not_mem_centralizer 1, escaping_coefficient_leaves_kernel 1⟩

/-- **Negative-degree off-diagonal escape control.**
In degree \(-2\), the same actual off-diagonal coefficient is outside the
homotopy centralizer and again leaves the original projector kernel.

Source: derived here.
-/
theorem degree_minus_two_off_diagonal_escape :
    homotopyScalar (-2) escapingMatrix ∉
        Subring.centralizer ({homotopyScalar (-2) projector} : Set (End _)) ∧
      homotopyScalar (-2) projector •
        (homotopyScalar (-2) escapingMatrix • rightClass kernelMatrix (-2)) =
          rightClass projector (-2) :=
  ⟨escaping_coefficient_not_mem_centralizer (-2), escaping_coefficient_leaves_kernel (-2)⟩

/-- **Degree-one nonzero two-torsion coefficient control.**
The actual nonzero degree-one homotopy coefficient \(2I\) kills the
nonzero original \(2E_{12}\) class.

Source: derived here.
-/
theorem degree_one_two_torsion_control :
    homotopyScalar 1 (2 : S) ≠ 0 ∧ rightClass torsionMatrix 1 ≠ 0 ∧
      homotopyScalar 1 (2 : S) • rightClass torsionMatrix 1 = 0 :=
  ⟨coefficient_two_ne_zero 1, coefficient_two_nonzero_kernel 1⟩

/-- **Negative-degree nonzero two-torsion coefficient control.**
The actual nonzero coefficient \(2I\) in degree \(-2\) kills the same
nonzero original \(2E_{12}\) class.

Source: derived here.
-/
theorem degree_minus_two_two_torsion_control :
    homotopyScalar (-2) (2 : S) ≠ 0 ∧ rightClass torsionMatrix (-2) ≠ 0 ∧
      homotopyScalar (-2) (2 : S) • rightClass torsionMatrix (-2) = 0 :=
  ⟨coefficient_two_ne_zero (-2), coefficient_two_nonzero_kernel (-2)⟩

/-- **Degree-one genuine nonmonic coefficient control.**
The actual degree-one homotopy endomorphism \(2I\) is nonidentity and is
not a categorical monomorphism, as detected by its original class action.

Source: derived here.
-/
theorem degree_one_two_nonmonic :
    homotopyScalar 1 (2 : S) ≠ 1 ∧ ¬ Mono (homotopyScalar 1 (2 : S)).asHom :=
  ⟨coefficient_two_ne_one 1, coefficient_two_not_mono 1⟩

/-- **Negative-degree genuine nonmonic coefficient control.**
The actual coefficient \(2I\) is also nonidentity and nonmonic in degree
\(-2\), without an assumed homology comparison or vanishing premise.

Source: derived here.
-/
theorem degree_minus_two_two_nonmonic :
    homotopyScalar (-2) (2 : S) ≠ 1 ∧ ¬ Mono (homotopyScalar (-2) (2 : S)).asHom :=
  ⟨coefficient_two_ne_one (-2), coefficient_two_not_mono (-2)⟩

end HomotopyCentralizerMatrixCoefficients
