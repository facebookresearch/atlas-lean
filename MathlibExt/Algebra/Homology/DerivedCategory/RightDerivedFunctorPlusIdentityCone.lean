/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusConservative
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExactConeModels

/-!
# The original identity cone and its exact derived image

The native contracting homotopy of an identity cone makes its ordinary homology
zero. Its original zero map to the zero complex is a quasi-isomorphism. The exact
right-derived functor retains that actual map as an isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD wC wD

namespace CochainComplex.Plus

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- **Original bounded identity cone.**

For an original \(A\in\mathrm{Ch}^+(C)\), put
\(I(A)=\operatorname{Cone}(1_A)\), with the native lower-bound witness.

Source: derived here.
-/
def identityCone (A : CochainComplex.Plus C) : CochainComplex.Plus C :=
  (CochainComplex.mappingConePlusArrowFunctor C).obj (Arrow.mk (𝟙 A))

/-- **Underlying original identity cone.**

The original complex is
\(\operatorname{underlying}(I(A))=\operatorname{Cone}(1_{\operatorname{underlying}A})\).

Source: derived here.
-/
@[simp]
theorem identityCone_obj (A : CochainComplex.Plus C) :
    (identityCone A).obj = CochainComplex.mappingCone (𝟙 A.obj) :=
  rfl

/-- **Ordinary homology of the identity cone.**

For abelian \(C\) and every \(n\in\mathbb Z\),
\(H^n(I(A))=0\). The witness is the native contracting homotopy of the original cone.

Source: derived here.
-/
theorem identityCone_homology_isZero (A : CochainComplex.Plus C) (n : ℤ) :
    IsZero ((identityCone A).obj.homology n) := by
  rw [IsZero.iff_id_eq_zero]
  have h := (CochainComplex.mappingCone.homotopyToZeroOfId A.obj).homologyMap_eq n
  simpa only [identityCone_obj, homologyMap_id, homologyMap_zero] using h

/-- **The actual zero map from an identity cone is a quasi-isomorphism.**

For the original map \(z:I(A)\to0\), every homology map is an isomorphism,
so \(z\in\mathrm{QI}\).

Source: derived here.
-/
theorem identityCone_zero_quasiIso (A : CochainComplex.Plus C) :
    QuasiIso (0 : (identityCone A).obj ⟶ (0 : CochainComplex.Plus C).obj) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (identityCone_homology_isZero A n).isIso
    (Functor.map_isZero (homologyFunctor C (ComplexShape.up ℤ) n)
      (Functor.map_isZero (CochainComplex.Plus.ι C)
        (isZero_zero (CochainComplex.Plus C)))) _

end CochainComplex.Plus

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- **The original identity-cone map is inverted by the exact derived functor.**

For additive homology-preserving \(F:C\to D\), with enough injectives in \(C\)
and fixed derived categories,
\(R^+F(Q_C(z))\in\mathrm{Iso}\) for the actual zero map \(z:I(A)\to0\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_identityCone_zero_isIso
    (A : CochainComplex.Plus C) :
    IsIso (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
      (0 : CochainComplex.Plus.identityCone A ⟶ (0 : CochainComplex.Plus C)))) := by
  haveI : QuasiIso (0 : (CochainComplex.Plus.identityCone A).obj ⟶
      (0 : CochainComplex.Plus C).obj) :=
    CochainComplex.Plus.identityCone_zero_quasiIso A
  haveI : IsIso (DerivedCategory.Plus.Q.map
      (0 : CochainComplex.Plus.identityCone A ⟶ (0 : CochainComplex.Plus C))) := by
    rw [DerivedCategory.Plus.isIso_Q_map_iff_quasiIso]
    infer_instance
  infer_instance

/-- **The actual identity cone has a zero exact derived image.**

For additive homology-preserving \(F:C\to D\), the original identity cone satisfies
\(R^+F(Q_CI(A))=0\) as a derived object.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_identityCone_isZero
    (A : CochainComplex.Plus C) :
    IsZero (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
      (CochainComplex.Plus.identityCone A))) := by
  haveI := rightDerivedFunctorPlusExact_identityCone_zero_isIso F A
  exact (Functor.map_isZero F.rightDerivedFunctorPlus
    (Functor.map_isZero DerivedCategory.Plus.Q
      (isZero_zero (CochainComplex.Plus C)))).of_iso
      (asIso (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (0 : CochainComplex.Plus.identityCone A ⟶ (0 : CochainComplex.Plus C)))))

end CategoryTheory.Functor
