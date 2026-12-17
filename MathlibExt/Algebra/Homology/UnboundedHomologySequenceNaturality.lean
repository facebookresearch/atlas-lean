/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.UnboundedExactFunctorHomologySequence

/-!
# Actual morphisms of ordinary unbounded homology sequences

The original native long exact sequence is natural for every actual morphism
of short exact sequences. Native five-lemma arguments detect the original
quotient quasi-isomorphism. Faithful exact coefficient functors can supply
the same hypotheses through the ordinary degreewise comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {I : Type uI} {c : ComplexShape I}
    {S₁ S₂ : ShortComplex (HomologicalComplex C c)}
    (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)

/-- **Naturality of the actual unbounded connecting morphism.**

For a morphism \(\phi:S_1\to S_2\) of ordinary short exact sequences and \(c(i,j)\),
\(H_j(\phi_1)\circ\delta_1=\delta_2\circ H_i(\phi_3)\).

Source: derived here.
-/
@[reassoc]
theorem shortExact_delta_naturality (i j : I) (hij : c.Rel i j) :
    hS₁.δ i j hij ≫ homologyMap φ.τ₁ j =
      homologyMap φ.τ₃ i ≫ hS₂.δ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality φ hS₁ hS₂ i j hij

/-- **The actual quotient homology isomorphism from original component maps.**

If \(\phi_1,\phi_2\) are ordinary quasi-isomorphisms, the native long exact
sequence makes \(H_i(\phi_3)\) invertible in every degree \(i\).

Source: derived here.
-/
theorem shortExact_isIso_homologyMap_τ₃_of_quasiIso
    [QuasiIso φ.τ₁] [QuasiIso φ.τ₂] (i : I) :
    IsIso (homologyMap φ.τ₃ i) := by
  haveI : IsIso (homologyMap φ.τ₁ i) :=
    (quasiIsoAt_iff_isIso_homologyMap φ.τ₁ i).1 inferInstance
  haveI : IsIso (homologyMap φ.τ₂ i) :=
    (quasiIsoAt_iff_isIso_homologyMap φ.τ₂ i).1 inferInstance
  exact HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃ φ hS₁ hS₂ i
    inferInstance inferInstance
    (fun j _ => (quasiIsoAt_iff_isIso_homologyMap φ.τ₁ j).1 inferInstance)
    (fun j _ => by
      haveI : IsIso (homologyMap φ.τ₂ j) :=
        (quasiIsoAt_iff_isIso_homologyMap φ.τ₂ j).1 inferInstance
      infer_instance)

/-- **Actual quotient quasi-isomorphism in an ordinary short exact diagram.**

If the original \(\phi_1,\phi_2\) are quasi-isomorphisms, then the original
\(\phi_3\) is a quasi-isomorphism; all complexes may be unbounded.

Source: derived here.
-/
theorem shortExact_quasiIso_τ₃_of_quasiIso
    [QuasiIso φ.τ₁] [QuasiIso φ.τ₂] : QuasiIso φ.τ₃ := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact shortExact_isIso_homologyMap_τ₃_of_quasiIso φ hS₁ hS₂ i

variable {D : Type uD} [Category.{vD} D] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.Faithful]

/-- **The actual quotient map is detected from mapped original components.**

For faithful exact \(F:C\to D\), if \(F_c(\phi_1)\) and \(F_c(\phi_2)\) are
quasi-isomorphisms, the original \(\phi_3\) is a quasi-isomorphism.

Source: derived here.
-/
theorem shortExact_quasiIso_τ₃_of_mapped_components
    (h₁ : QuasiIso ((F.mapHomologicalComplex c).map φ.τ₁))
    (h₂ : QuasiIso ((F.mapHomologicalComplex c).map φ.τ₂)) :
    QuasiIso φ.τ₃ := by
  letI : QuasiIso φ.τ₁ :=
    (quasiIso_map_iff_of_faithful_preservesHomology F φ.τ₁).1 h₁
  letI : QuasiIso φ.τ₂ :=
    (quasiIso_map_iff_of_faithful_preservesHomology F φ.τ₂).1 h₂
  exact shortExact_quasiIso_τ₃_of_quasiIso φ hS₁ hS₂

/-- **Mapped original quotient map retains the detected quasi-isomorphism.**

Under the same hypotheses, \(F_c(\phi_3)\) is also an ordinary quasi-isomorphism,
using the actual original quotient map.

Source: derived here.
-/
theorem shortExact_mapped_quasiIso_τ₃_of_mapped_components
    (h₁ : QuasiIso ((F.mapHomologicalComplex c).map φ.τ₁))
    (h₂ : QuasiIso ((F.mapHomologicalComplex c).map φ.τ₂)) :
    QuasiIso ((F.mapHomologicalComplex c).map φ.τ₃) :=
  (quasiIso_map_iff_of_faithful_preservesHomology F φ.τ₃).2
    (shortExact_quasiIso_τ₃_of_mapped_components φ hS₁ hS₂ F h₁ h₂)

end HomologicalComplex
