/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceRetractCoefficientRestriction
public import MathlibExt.Algebra.Homology.HomComplex.SourceRetractClassQuotient

/-!
# Coefficient restriction on original source-retract class maps

For \(r:QK\triangleleft QP\), an arbitrary ring map
\(\rho:A\to\operatorname{Cent}(i\circ r)\) reindexes the published original
Hom-complex class modules. Their source restriction and extension remain the
original class maps and become linear over \(A^{\mathrm{op}}\).

The native class charts retain original homotopy precomposition by \(\rho(a)\)
and by its actual compression. The original class retract identity survives
without a faithful scalar map or a vanishing premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CochainComplex.HomComplex

universe uC vC uA

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (K P L : CochainComplex C ℤ) (n : ℤ)
  (r : Retract ((HomotopyCategory.quotient C (.up ℤ)).obj K)
    ((HomotopyCategory.quotient C (.up ℤ)).obj P))
  {A : Type uA} [Ring A]
  (ρ : A →+* Subring.centralizer ({retractEndProjector r} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P))))

/-- **The original smaller class module restricts its source coefficients.**
For actual \(\rho:A\to\operatorname{Cent}(i\circ r)\), restrict the published
opposite-centralizer module along \(\rho^{\mathrm{op}}\).

Source: derived here.
-/
def smallerClassCoefficients : Module Aᵐᵒᵖ (CohomologyClass K L n) := by
  letI := sourceRetractSmallerClassModule K P L n r
  exact Module.compHom _ (RingHom.op ρ)

/-- **The original larger class module restricts its actual source action.**
For the same \(\rho\), native scalar restriction reindexes the published
larger degree-\(n\) class module over \(A^{\mathrm{op}}\).

Source: derived here.
-/
def largerClassCoefficients : Module Aᵐᵒᵖ (CohomologyClass P L n) := by
  letI := sourceRetractLargerClassModule K P L n r
  exact Module.compHom _ (RingHom.op ρ)

/-- **Restricted smaller coefficients retain their actual compressed chart.**
For \(a\in A\), the native chart of \(a^{\mathrm{op}}\xi\) is
\(\operatorname{chart}(\xi)\circ c(\rho(a))\) on the original source class.

Source: derived here.
-/
theorem smallerClassCoefficients_chart (a : A) (x : CohomologyClass K L n) :
    letI := smallerClassCoefficients K P L n r ρ
    CohomologyClass.homAddEquiv K L n (MulOpposite.op a • x) =
      (retractCentralizerAction r (ρ a)).asHom ≫ CohomologyClass.homAddEquiv K L n x := by
  letI := smallerClassCoefficients K P L n r ρ
  exact sourceRetractSmallerClass_smul_chart K P L n r (ρ a) x

/-- **Restricted larger coefficients retain original native precomposition.**
For \(a\in A\), the native chart of \(a^{\mathrm{op}}\xi\) is
\(\operatorname{chart}(\xi)\circ\rho(a)\), with its original class quotient.

Source: derived here.
-/
theorem largerClassCoefficients_chart (a : A) (x : CohomologyClass P L n) :
    letI := largerClassCoefficients K P L n r ρ
    CohomologyClass.homAddEquiv P L n (MulOpposite.op a • x) =
      (ρ a).val.asHom ≫ CohomologyClass.homAddEquiv P L n x := by
  letI := largerClassCoefficients K P L n r ρ
  exact sourceRetractLargerClass_smul_chart K P L n r (ρ a) x

/-- **The original class restriction remains linear after coefficient restriction.**
Use only native restriction of scalars on the published source class map.
Its original class values and native homotopy reader are unchanged.

Source: derived here.
-/
def restrictClassCoefficients :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    CohomologyClass P L n →ₗ[Aᵐᵒᵖ] CohomologyClass K L n := by
  letI := sourceRetractSmallerClassModule K P L n r
  letI := sourceRetractLargerClassModule K P L n r
  letI := smallerClassCoefficients K P L n r ρ
  letI := largerClassCoefficients K P L n r ρ
  letI := compatibleSMul_compHom
    (M := CohomologyClass P L n) (N := CohomologyClass K L n) (RingHom.op ρ)
  exact (sourceRetractClassRestrict K P L n r).restrictScalars Aᵐᵒᵖ

/-- **The original class extension remains linear over the restricted coefficients.**
Apply native scalar restriction to the existing extension class map;
no alternate class or source comparison is constructed.

Source: derived here.
-/
def extendClassCoefficients :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    CohomologyClass K L n →ₗ[Aᵐᵒᵖ] CohomologyClass P L n := by
  letI := sourceRetractSmallerClassModule K P L n r
  letI := sourceRetractLargerClassModule K P L n r
  letI := smallerClassCoefficients K P L n r ρ
  letI := largerClassCoefficients K P L n r ρ
  letI := compatibleSMul_compHom
    (M := CohomologyClass K L n) (N := CohomologyClass P L n) (RingHom.op ρ)
  exact (sourceRetractClassExtend K P L n r).restrictScalars Aᵐᵒᵖ

/-- **The reindexed class restriction has the original inclusion reader.**
For an original class \(\xi\) from \(P\), its smaller chart is
\(\operatorname{chart}(\xi)\circ i\), in every integer degree.

Source: derived here.
-/
theorem restrictClassCoefficients_chart (x : CohomologyClass P L n) :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    CohomologyClass.homAddEquiv K L n (restrictClassCoefficients K P L n r ρ x) =
      r.i ≫ CohomologyClass.homAddEquiv P L n x := by
  letI := smallerClassCoefficients K P L n r ρ
  letI := largerClassCoefficients K P L n r ρ
  exact sourceRetractClassRestrict_chart K P L n r x

/-- **The reindexed class extension has the original retraction reader.**
For an original smaller class, its larger chart is precomposition by \(r\).
The scalar restriction changes only the coefficient module structure.

Source: derived here.
-/
theorem extendClassCoefficients_chart (x : CohomologyClass K L n) :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    CohomologyClass.homAddEquiv P L n (extendClassCoefficients K P L n r ρ x) =
      r.r ≫ CohomologyClass.homAddEquiv K L n x := by
  letI := smallerClassCoefficients K P L n r ρ
  letI := largerClassCoefficients K P L n r ρ
  exact sourceRetractClassExtend_chart K P L n r x

/-- **The original class retract identity survives arbitrary coefficient reindexing.**
Restriction after extension is the same smaller original class, with no
injectivity premise on the coefficient-ring map.

Source: derived here.
-/
theorem restrictClassCoefficients_extend (x : CohomologyClass K L n) :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    restrictClassCoefficients K P L n r ρ (extendClassCoefficients K P L n r ρ x) = x := by
  letI := smallerClassCoefficients K P L n r ρ
  letI := largerClassCoefficients K P L n r ρ
  exact sourceRetractClassRestrict_extend K P L n r x

end CochainComplex.HomComplex
