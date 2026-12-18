/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.SourceClassBlockFaithfulness
public import MathlibExt.CategoryTheory.Preadditive.SourceRetractWeightedKernel

/-!
# Integer weights on original source class kernel components

For an actual homotopy source retract and its original projector \(p\), a
source arrow \(w=p+m(1-p)\), \(m\in\mathbb Z\), acts by \(m\) on the original
restriction-kernel classes. The native homotopy chart proves this without
changing the class quotient or degree-\(n\) shift.

For a supplied weighted source comparison, its actual class kernel component
has this same integer reader. Its injectivity is therefore detected by
integer torsion of the original class kernel, not by a supplied outcome.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CochainComplex.HomComplex

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (K P L : CochainComplex C ℤ) (n : ℤ)
  (r : Retract ((HomotopyCategory.quotient C (.up ℤ)).obj K)
    ((HomotopyCategory.quotient C (.up ℤ)).obj P))
  {A : Type uA} [Ring A]
  (ρ : A →+* Subring.centralizer ({retractEndProjector r} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P))))

/-- **The native chart of an original kernel class reads the actual integer weight.**
For \(w=p+m(1-p)\) and \(R\xi=0\), precomposition of its original homotopy
chart by \(w\) is \(m\) times that chart.

Source: derived here.
-/
theorem weightedSourceClassKernel_chart (m : ℤ)
    (w : (HomotopyCategory.quotient C (.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj P)
    (hw : w = (retractEndProjector r).asHom +
      m • (𝟙 _ - (retractEndProjector r).asHom)) :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    ∀ x : (restrictClassCoefficients K P L n r ρ).ker,
      w ≫ CohomologyClass.homAddEquiv P L n x.val =
        m • CohomologyClass.homAddEquiv P L n x.val := by
  letI := smallerClassCoefficients K P L n r ρ
  letI := largerClassCoefficients K P L n r ρ
  letI := largerSourceCoefficients r
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) ρ
  letI := smallerSourceCoefficients r
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) ρ
  intro x
  have hx := congrArg (CohomologyClass.homAddEquiv K L n) (LinearMap.mem_ker.mp x.property)
  rw [restrictClassCoefficients_chart, map_zero] at hx
  exact weightedSource_comp_kernel r
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) ρ m w hw
    (CohomologyClass.homAddEquiv P L n x.val) hx

/-- **The actual weighted source transport is integer multiplication on original kernel classes.**
For an original kernel class, return the weighted native homotopy chart
through the same additive equivalence; the resulting class is \(m\xi\).

Source: derived here.
-/
theorem weightedSourceClassKernel_original (m : ℤ)
    (w : (HomotopyCategory.quotient C (.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj P)
    (hw : w = (retractEndProjector r).asHom +
      m • (𝟙 _ - (retractEndProjector r).asHom)) :
    letI := smallerClassCoefficients K P L n r ρ
    letI := largerClassCoefficients K P L n r ρ
    ∀ x : (restrictClassCoefficients K P L n r ρ).ker,
      (CohomologyClass.homAddEquiv P L n).symm
        (w ≫ CohomologyClass.homAddEquiv P L n x.val) = m • x.val := by
  letI := smallerClassCoefficients K P L n r ρ
  letI := largerClassCoefficients K P L n r ρ
  intro x
  apply (CohomologyClass.homAddEquiv P L n).injective
  rw [AddEquiv.apply_symm_apply, map_zsmul]
  exact weightedSourceClassKernel_chart K P L n r ρ m w hw x

variable (K' : CochainComplex C ℤ)
  {u : (HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj K'}
  {v : (HomotopyCategory.quotient C (.up ℤ)).obj P ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj P}
  (h : RetractArrow u v)
  {B : Type uB} [Ring B]
  (ρ' : A →+* Subring.centralizer ({retractEndProjector h.left} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P))))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P))))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ' a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)
  (m : ℤ)
  (hw : v = (retractEndProjector h.right).asHom +
    m • (𝟙 _ - (retractEndProjector h.right).asHom))

/-- **The actual weighted class kernel comparison has its original integer reader.**
For the supplied weighted source diagram, the underlying original class
of the native kernel image is exactly \(m\xi\), in every integer degree.

Source: derived here.
-/
theorem weightedClassKernelComparison_val :
    letI := smallerClassCoefficients K P L n h.left ρ'
    letI := largerClassCoefficients K P L n h.left ρ'
    letI := smallerClassCoefficients K' P L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P L n h.right (σ.comp χ)
    ∀ x : (restrictClassCoefficients K' P L n h.right (σ.comp χ)).ker,
      (classKernelComparison K P L n K' P h ρ' σ χ hv x).val = m • x.val := by
  letI := smallerClassCoefficients K P L n h.left ρ'
  letI := largerClassCoefficients K P L n h.left ρ'
  letI := smallerClassCoefficients K' P L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P L n h.right (σ.comp χ)
  intro x
  apply (CohomologyClass.homAddEquiv P L n).injective
  change CohomologyClass.homAddEquiv P L n
    (largerClassComparison K P K' P L n h ρ' σ χ hv x.val) = _
  rw [largerClassComparison_chart, map_zsmul]
  exact weightedSourceClassKernel_chart K' P L n h.right (σ.comp χ) m v hw x

end CochainComplex.HomComplex
