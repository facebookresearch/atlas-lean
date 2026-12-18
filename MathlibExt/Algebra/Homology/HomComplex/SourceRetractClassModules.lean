/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.RetractSourceHomCancellation
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Module.TransferInstance

/-!
# Opposite source coefficients on original Hom-complex classes

Let \(K,P,L\) be cochain complexes in preadditive \(C\), let \(n\in\mathbb Z\),
and let \(r:QK\triangleleft QP\) be an actual retract in the native homotopy
category. The centralizer \(A=\operatorname{Cent}(i\circ r)\) acts through
its opposite on the original degree-\(n\) Hom-complex class groups.

On classes from \(P\), the action is original precomposition by \(a\).
On classes from \(K\), it is precomposition by the compressed coefficient \(c(a)\).
The native additive charts transfer the already constructed hom-group modules.
Their original class quotients, shifts and representatives are unchanged.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (K P L : CochainComplex C ℤ) (n : ℤ)
  (r : Retract ((HomotopyCategory.quotient C (.up ℤ)).obj K)
    ((HomotopyCategory.quotient C (.up ℤ)).obj P))

local notation "A" => Subring.centralizer
  ({retractEndProjector r} : Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P)))

/-- **The smaller original class group uses compressed opposite source coefficients.**
For \(r:QK\triangleleft QP\), transfer the smaller hom-group module through
the native chart \(H^n\operatorname{Hom}^{\bullet}(K,L)\simeq\operatorname{Hom}(QK,Q(L[n]))\).
The coefficient ring is \(A^{\mathrm{op}}\), with \(A=\operatorname{Cent}(i\circ r)\).

Source: derived here.
-/
def sourceRetractSmallerClassModule : Module Aᵐᵒᵖ (CohomologyClass K L n) := by
  letI := retractSmallerSourceHomModule r
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧))
  exact (CohomologyClass.homAddEquiv K L n).module Aᵐᵒᵖ

/-- **The larger original class group has the native opposite centralizer action.**
For \(r:QK\triangleleft QP\), transfer the original larger hom-group module
through the native class chart for \(P,L,n\). Its action is precomposition
by the actual centralizer endomorphism of \(QP\).

Source: derived here.
-/
def sourceRetractLargerClassModule : Module Aᵐᵒᵖ (CohomologyClass P L n) := by
  letI := retractLargerSourceHomModule r
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧))
  exact (CohomologyClass.homAddEquiv P L n).module Aᵐᵒᵖ

/-- **The smaller class action reads the compressed source endomorphism.**
For \(a\in A\) and an original class \(\xi\) from \(K\), the native chart of
\(a^{\mathrm{op}}\xi\) is \(\operatorname{chart}(\xi)\circ c(a)\).
The formula uses ordinary composition in this description.

Source: derived here.
-/
theorem sourceRetractSmallerClass_smul_chart (a : A) (x : CohomologyClass K L n) :
    letI := sourceRetractSmallerClassModule K P L n r
    CohomologyClass.homAddEquiv K L n (MulOpposite.op a • x) =
      (retractCentralizerAction r a).asHom ≫ CohomologyClass.homAddEquiv K L n x := by
  letI := retractSmallerSourceHomModule r
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧))
  letI := sourceRetractSmallerClassModule K P L n r
  change CohomologyClass.homAddEquiv K L n
      ((CohomologyClass.homAddEquiv K L n).symm
        ((retractCentralizerAction r a).asHom ≫ CohomologyClass.homAddEquiv K L n x)) = _
  exact (CohomologyClass.homAddEquiv K L n).apply_symm_apply _

/-- **The larger class action reads the original centralizer source endomorphism.**
For \(a\in A\) and a class \(\xi\) from \(P\), the chart of \(a^{\mathrm{op}}\xi\)
is \(\operatorname{chart}(\xi)\circ a\). No target-endomorphism coefficient
map or homology-vanishing premise is introduced.

Source: derived here.
-/
theorem sourceRetractLargerClass_smul_chart (a : A) (x : CohomologyClass P L n) :
    letI := sourceRetractLargerClassModule K P L n r
    CohomologyClass.homAddEquiv P L n (MulOpposite.op a • x) =
      a.val.asHom ≫ CohomologyClass.homAddEquiv P L n x := by
  letI := retractLargerSourceHomModule r
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧))
  letI := sourceRetractLargerClassModule K P L n r
  change CohomologyClass.homAddEquiv P L n
      ((CohomologyClass.homAddEquiv P L n).symm
        (a.val.asHom ≫ CohomologyClass.homAddEquiv P L n x)) = _
  exact (CohomologyClass.homAddEquiv P L n).apply_symm_apply _

/-- **Original source restriction is linear on the original class groups.**
For the actual homotopy retract and its two opposite-centralizer modules,
restriction transports the original hom map \(f\mapsto f\circ i\) through
the native degree-\(n\) additive charts.

Source: derived here.
-/
def sourceRetractClassRestrict :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    CohomologyClass P L n →ₗ[Aᵐᵒᵖ] CohomologyClass K L n := by
  letI := retractLargerSourceHomModule r
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧))
  letI := retractSmallerSourceHomModule r
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧))
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  let eP := (CohomologyClass.homAddEquiv P L n).linearEquiv Aᵐᵒᵖ
  let eK := (CohomologyClass.homAddEquiv K L n).linearEquiv Aᵐᵒᵖ
  exact eK.symm.toLinearMap.comp
    ((retractSourceRestrict r ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧))).comp
      eP.toLinearMap)

/-- **Original source extension is linear on the original class groups.**
For the same homotopy retract, extension transports the actual hom map
\(g\mapsto g\circ r\). Its scalar compatibility is already earned on the
native hom groups from the original centralizer equations.

Source: derived here.
-/
def sourceRetractClassExtend :
    letI := sourceRetractSmallerClassModule K P L n r
    letI := sourceRetractLargerClassModule K P L n r
    CohomologyClass K L n →ₗ[Aᵐᵒᵖ] CohomologyClass P L n := by
  letI := retractLargerSourceHomModule r
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧))
  letI := retractSmallerSourceHomModule r
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧))
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  let eP := (CohomologyClass.homAddEquiv P L n).linearEquiv Aᵐᵒᵖ
  let eK := (CohomologyClass.homAddEquiv K L n).linearEquiv Aᵐᵒᵖ
  exact eP.symm.toLinearMap.comp
    ((retractSourceExtend r ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧))).comp
      eK.toLinearMap)

/-- **The original class restriction has its actual inclusion reader.**
For \(\xi\in H^n\operatorname{Hom}^{\bullet}(P,L)\), the smaller chart is
\(\operatorname{chart}(\xi)\circ i\), in the original homotopy category.

Source: derived here.
-/
theorem sourceRetractClassRestrict_chart (x : CohomologyClass P L n) :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    CohomologyClass.homAddEquiv K L n (sourceRetractClassRestrict K P L n r x) =
      r.i ≫ CohomologyClass.homAddEquiv P L n x := by
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  exact (CohomologyClass.homAddEquiv K L n).apply_symm_apply _

/-- **The original class extension has its actual retraction reader.**
For a class \(\xi\) from \(K\), the larger chart is
\(\operatorname{chart}(\xi)\circ r\), with its original integer shift retained.

Source: derived here.
-/
theorem sourceRetractClassExtend_chart (x : CohomologyClass K L n) :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    CohomologyClass.homAddEquiv P L n (sourceRetractClassExtend K P L n r x) =
      r.r ≫ CohomologyClass.homAddEquiv K L n x := by
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  exact (CohomologyClass.homAddEquiv P L n).apply_symm_apply _

/-- **Restriction after extension is the original smaller class.**
For the actual source retract, \(R(E(\xi))=\xi\) follows from the original
retract equation after applying the native additive chart.

Source: derived here.
-/
theorem sourceRetractClassRestrict_extend (x : CohomologyClass K L n) :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    sourceRetractClassRestrict K P L n r (sourceRetractClassExtend K P L n r x) = x := by
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  apply (CohomologyClass.homAddEquiv K L n).injective
  rw [sourceRetractClassRestrict_chart, sourceRetractClassExtend_chart,
    ← Category.assoc, r.retract, Category.id_comp]

/-- **The original class restriction is surjective.**
Every degree-\(n\) smaller class is the restriction of its actual extension.
Neither resolution choices nor a cohomology decomposition premise is used.

Source: derived here.
-/
theorem sourceRetractClassRestrict_surjective :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    Function.Surjective (sourceRetractClassRestrict K P L n r) := by
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  intro x
  exact ⟨sourceRetractClassExtend K P L n r x,
    sourceRetractClassRestrict_extend K P L n r x⟩

/-- **A coefficient in the actual compression kernel kills every smaller class.**
For \(a\in\operatorname{Cent}(i\circ r)\) with \(c(a)=0\), the opposite
source coefficient annihilates every original degree-\(n\) class from \(K\).

Source: derived here.
-/
theorem sourceRetractSmallerClass_smul_zero (a : A)
    (ha : retractCentralizerAction r a = 0) (x : CohomologyClass K L n) :
    letI := sourceRetractSmallerClassModule K P L n r
    MulOpposite.op a • x = 0 := by
  letI := sourceRetractSmallerClassModule K P L n r
  apply (CohomologyClass.homAddEquiv K L n).injective
  rw [sourceRetractSmallerClass_smul_chart, ha, map_zero]
  exact zero_comp

/-- **Commutation of compressed coefficients gives commuting original source actions.**
For \(a,b\) in the actual projector centralizer, if \(c(a)c(b)=c(b)c(a)\),
their opposite actions commute on every original smaller class.
Commutation of the larger coefficients themselves is unnecessary.

Source: derived here.
-/
theorem sourceRetractSmallerClass_smul_commute (a b : A)
    (h : Commute (retractCentralizerAction r a) (retractCentralizerAction r b))
    (x : CohomologyClass K L n) :
    letI := sourceRetractSmallerClassModule K P L n r
    MulOpposite.op a • (MulOpposite.op b • x) =
      MulOpposite.op b • (MulOpposite.op a • x) := by
  letI := sourceRetractSmallerClassModule K P L n r
  apply (CohomologyClass.homAddEquiv K L n).injective
  rw [sourceRetractSmallerClass_smul_chart, sourceRetractSmallerClass_smul_chart,
    sourceRetractSmallerClass_smul_chart, sourceRetractSmallerClass_smul_chart]
  have hc : (retractCentralizerAction r b).asHom ≫ (retractCentralizerAction r a).asHom =
      (retractCentralizerAction r a).asHom ≫ (retractCentralizerAction r b).asHom :=
    congrArg End.asHom h.eq
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ CohomologyClass.homAddEquiv K L n x) hc.symm).trans
      (Category.assoc _ _ _))

end CochainComplex.HomComplex
