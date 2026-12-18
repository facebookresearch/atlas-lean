/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.SourceClassCoefficientRestriction
public import MathlibExt.CategoryTheory.Preadditive.SourceRetractQuotientComparison

/-!
# Original class maps from supplied homotopy source comparisons

Let \(u:QK\to QK'\) and \(v:QP\to QP'\) be an actual retract of arrows.
Compatible coefficient maps \(\rho,\sigma,\chi\) make precomposition by
\(u,v\) linear on the original Hom-complex classes after scalar restriction.

The class maps use the original native homotopy charts in every integer
degree. The actual source restriction and extension squares commute.
An epic \(u\) gives injectivity on the smaller original classes.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CochainComplex.HomComplex

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (K P K' P' L : CochainComplex C ℤ) (n : ℤ)
  {u : (HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj K'}
  {v : (HomotopyCategory.quotient C (.up ℤ)).obj P ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj P'}
  (h : RetractArrow u v)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (ρ : A →+* Subring.centralizer ({retractEndProjector h.left} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P))))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P'))))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)

/-- **The actual larger homotopy source map gives an original coefficient-linear class map.**
Precompose the original native class chart by \(v\), and return through the
original target chart. The proved larger hom-group comparison supplies linearity.

Source: derived here.
-/
def largerClassComparison :
    letI := largerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    CohomologyClass P' L n →ₗ[Aᵐᵒᵖ] CohomologyClass P L n := by
  letI := largerSourceCoefficients h.left
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) ρ
  letI := largerSourceCoefficients h.right
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) (σ.comp χ)
  letI := largerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  let eP := (CohomologyClass.homAddEquiv P L n).linearEquiv Aᵐᵒᵖ
  let eP' := (CohomologyClass.homAddEquiv P' L n).linearEquiv Aᵐᵒᵖ
  exact eP.symm.toLinearMap.comp
    ((largerSourceComparison h ρ σ χ hv
      ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧))).comp eP'.toLinearMap)

/-- **The smaller homotopy source map gives the earned original class comparison.**
Precomposition by \(u\) is linear for the actual compressed coefficients,
because the smaller coefficient square was proved from the supplied retract data.

Source: derived here.
-/
def smallerClassComparison :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    CohomologyClass K' L n →ₗ[Aᵐᵒᵖ] CohomologyClass K L n := by
  letI := smallerSourceCoefficients h.left
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) ρ
  letI := smallerSourceCoefficients h.right
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) (σ.comp χ)
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  let eK := (CohomologyClass.homAddEquiv K L n).linearEquiv Aᵐᵒᵖ
  let eK' := (CohomologyClass.homAddEquiv K' L n).linearEquiv Aᵐᵒᵖ
  exact eK.symm.toLinearMap.comp
    ((smallerSourceComparison h ρ σ χ hv
      ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧))).comp eK'.toLinearMap)

/-- **The larger original class comparison has its actual homotopy-source reader.**
For \(\xi\) from \(P'\), the chart of its comparison is
\(\operatorname{chart}(\xi)\circ v\), in the original degree-\(n\) homotopy target.

Source: derived here.
-/
theorem largerClassComparison_chart (x : CohomologyClass P' L n) :
    letI := largerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    CohomologyClass.homAddEquiv P L n (largerClassComparison K P K' P' L n h ρ σ χ hv x) =
      v ≫ CohomologyClass.homAddEquiv P' L n x := by
  letI := largerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  exact (CohomologyClass.homAddEquiv P L n).apply_symm_apply _

/-- **The smaller original class comparison reads the actual source arrow.**
For \(\xi\) from \(K'\), the native chart of its comparison is
\(\operatorname{chart}(\xi)\circ u\), with the original source retract retained.

Source: derived here.
-/
theorem smallerClassComparison_chart (x : CohomologyClass K' L n) :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    CohomologyClass.homAddEquiv K L n (smallerClassComparison K P K' P' L n h ρ σ χ hv x) =
      u ≫ CohomologyClass.homAddEquiv K' L n x := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  exact (CohomologyClass.homAddEquiv K L n).apply_symm_apply _

/-- **Original class restriction is natural in the supplied source comparison.**
For the actual retract of homotopy arrows, the two original class maps
satisfy \(R\,v^*=u^*R'\), over the reindexed opposite coefficient ring.

Source: derived here.
-/
theorem restrictClassCoefficients_comparison :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    (restrictClassCoefficients K P L n h.left ρ).comp
        (largerClassComparison K P K' P' L n h ρ σ χ hv) =
      (smallerClassComparison K P K' P' L n h ρ σ χ hv).comp
        (restrictClassCoefficients K' P' L n h.right (σ.comp χ)) := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  apply LinearMap.ext
  intro x
  apply (CohomologyClass.homAddEquiv K L n).injective
  simp only [LinearMap.comp_apply, restrictClassCoefficients_chart,
    largerClassComparison_chart, smallerClassComparison_chart]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun g => g ≫ CohomologyClass.homAddEquiv P' L n x) h.i_w).trans
      (Category.assoc _ _ _))

/-- **Original class extension is natural in the actual source-retract comparison.**
The supplied original homotopy arrows give \(E\,u^*=v^*E'\), preserving
the original class maps and restricted coefficient module structures.

Source: derived here.
-/
theorem extendClassCoefficients_comparison :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    (extendClassCoefficients K P L n h.left ρ).comp
        (smallerClassComparison K P K' P' L n h ρ σ χ hv) =
      (largerClassComparison K P K' P' L n h ρ σ χ hv).comp
        (extendClassCoefficients K' P' L n h.right (σ.comp χ)) := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  apply LinearMap.ext
  intro x
  apply (CohomologyClass.homAddEquiv P L n).injective
  simp only [LinearMap.comp_apply, extendClassCoefficients_chart,
    largerClassComparison_chart, smallerClassComparison_chart]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun g => g ≫ CohomologyClass.homAddEquiv K' L n x) h.r_w).trans
      (Category.assoc _ _ _))

/-- **Epic actual smaller homotopy source maps reflect original class equality.**
If \(u\) is epic in the native homotopy category, the smaller original
class comparison is injective in every integer degree.

Source: derived here.
-/
theorem smallerClassComparison_injective [Epi u] :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    Function.Injective (smallerClassComparison K P K' P' L n h ρ σ χ hv) := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  intro x y he
  apply (CohomologyClass.homAddEquiv K' L n).injective
  apply (cancel_epi u).1
  have hc := congrArg (CohomologyClass.homAddEquiv K L n) he
  rw [smallerClassComparison_chart, smallerClassComparison_chart] at hc
  exact hc

end CochainComplex.HomComplex
