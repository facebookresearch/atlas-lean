/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequenceTwoOutOfThree
public import MathlibExt.Algebra.Homology.UnboundedExactFunctorDetection

/-!
# Faithful coefficient detection in an original long exact sequence

Only the supplied ordinary sequence and its original three maps occur. A faithful
additive homology-preserving functor detects quasi-isomorphisms before the
first-middle long-exact-sequence criteria are applied. Thus the resulting
conclusion concerns the original map, not an assumed comparison with a model.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.HomologySequence

universe uC vC uD vD uI

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    {I : Type uI} {c : ComplexShape I}
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.Faithful]
    {S T : ShortComplex (HomologicalComplex C c)} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact)

/-- **Original first quasi-isomorphism detected on coefficient middle and last maps.**

Faithful additive homology-preserving \(F\) and
\(\operatorname{QI}(F_cφ_2),\operatorname{QI}(F_cφ_3)\)
imply \(\operatorname{QI}(φ_1)\) for the actual original sequence.

Source: derived here.
-/
theorem quasiIso_first_of_coefficient_middle_last
    (h₂ : QuasiIso ((F.mapHomologicalComplex c).map φ.τ₂))
    (h₃ : QuasiIso ((F.mapHomologicalComplex c).map φ.τ₃)) :
    QuasiIso φ.τ₁ :=
  quasiIso_first φ hS hT
    ((quasiIso_map_iff_of_faithful_preservesHomology F φ.τ₂).1 h₂)
    ((quasiIso_map_iff_of_faithful_preservesHomology F φ.τ₃).1 h₃)

/-- **Original middle quasi-isomorphism detected on coefficient outer maps.**

For the same \(F\),
\(\operatorname{QI}(F_cφ_1),\operatorname{QI}(F_cφ_3)\)
imply \(\operatorname{QI}(φ_2)\) without a bound on the original complex.

Source: derived here.
-/
theorem quasiIso_middle_of_coefficient_outer
    (h₁ : QuasiIso ((F.mapHomologicalComplex c).map φ.τ₁))
    (h₃ : QuasiIso ((F.mapHomologicalComplex c).map φ.τ₃)) :
    QuasiIso φ.τ₂ :=
  quasiIso_middle φ hS hT
    ((quasiIso_map_iff_of_faithful_preservesHomology F φ.τ₁).1 h₁)
    ((quasiIso_map_iff_of_faithful_preservesHomology F φ.τ₃).1 h₃)

/-- **Original last quasi-isomorphism detected on coefficient first and middle maps.**

For the same \(F\),
\(\operatorname{QI}(F_cφ_1),\operatorname{QI}(F_cφ_2)\)
imply \(\operatorname{QI}(φ_3)\) by the native third-term criterion.

Source: derived here.
-/
theorem quasiIso_last_of_coefficient_first_middle
    (h₁ : QuasiIso ((F.mapHomologicalComplex c).map φ.τ₁))
    (h₂ : QuasiIso ((F.mapHomologicalComplex c).map φ.τ₂)) :
    QuasiIso φ.τ₃ :=
  quasiIso_τ₃ φ hS hT
    ((quasiIso_map_iff_of_faithful_preservesHomology F φ.τ₁).1 h₁)
    ((quasiIso_map_iff_of_faithful_preservesHomology F φ.τ₂).1 h₂)

/-- **Coefficient first-middle equivalence with the original last map detected.**

If \(F_cφ_3\) is a quasi-isomorphism, then
\(\operatorname{QI}(F_cφ_1)\iff\operatorname{QI}(F_cφ_2)\).

Source: derived here.
-/
theorem coefficient_quasiIso_first_iff_middle
    (h₃ : QuasiIso ((F.mapHomologicalComplex c).map φ.τ₃)) :
    QuasiIso ((F.mapHomologicalComplex c).map φ.τ₁) ↔
      QuasiIso ((F.mapHomologicalComplex c).map φ.τ₂) := by
  rw [quasiIso_map_iff_of_faithful_preservesHomology F φ.τ₁,
    quasiIso_map_iff_of_faithful_preservesHomology F φ.τ₂]
  exact quasiIso_first_iff_middle φ hS hT
    ((quasiIso_map_iff_of_faithful_preservesHomology F φ.τ₃).1 h₃)

/-- **Original first-middle equivalence with the last map detected by coefficients.**

If \(F_cφ_3\) is a quasi-isomorphism, then
\(\operatorname{QI}(φ_1)\iff\operatorname{QI}(φ_2)\).

Source: derived here.
-/
theorem original_quasiIso_first_iff_middle_of_coefficient_last
    (h₃ : QuasiIso ((F.mapHomologicalComplex c).map φ.τ₃)) :
    QuasiIso φ.τ₁ ↔ QuasiIso φ.τ₂ :=
  quasiIso_first_iff_middle φ hS hT
    ((quasiIso_map_iff_of_faithful_preservesHomology F φ.τ₃).1 h₃)

end HomologicalComplex.HomologySequence
