/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyScalarPresentation

/-!
# Composable original scalar changes on coefficient homology presentations

The actual cycle and boundary quotient charts compose with the native scalar
restriction chart. Their earned homology comparisons satisfy the same law,
proved in the original presentation coordinates. No expected composition law,
flatness, or coefficient-ring isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA uB uD

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} {B : Type uB} {D : Type uD} [Ring A] [Ring B] [Ring D]
  {X Y : C} (r : Retract X Y) (χ : A →+* B) (ψ : B →+* D)
  (S : ShortComplex (CoefficientObstructionDiagram C D)) (m : ℕ)

/-- **Actual original cycle scalar changes compose with native restriction.**
For original `χ:A→B`, `ψ:B→D`, `S,r,m`, the direct cycle chart over `ψχ` equals
the successive original charts followed by the native inverse restriction-composition chart.

Source: identity on actual cycle vectors and native scalar-restriction composition.
-/
theorem scalarCoefficientCyclesIso_comp :
    (scalarCoefficientCyclesIso r (ψ.comp χ) S m).hom =
      (scalarCoefficientCyclesIso r χ (S.map (restrictFunctor ψ)) m).hom ≫
        (ModuleCat.restrictScalars χ).map (scalarCoefficientCyclesIso r ψ S m).hom ≫
        (ModuleCat.restrictScalarsComp χ ψ).inv.app
          (ModuleCat.of D (coefficientCycles r S m)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

/-- **Actual original cycle/boundary scalar changes compose in the native quotient chart.**
For original `χ,ψ,S,r,m`, the direct map
\(P_A(Res_{\psi\chi}S)\to Res_{\psi\chi}P_D(S)\) equals the two original scalar
presentation maps with the native inverse composition chart.

Source: identity on actual native quotient classes and restriction-composition coordinates.
-/
theorem scalarCoefficientPresentationIso_comp :
    (scalarCoefficientPresentationIso r (ψ.comp χ) S m).hom =
      (scalarCoefficientPresentationIso r χ (S.map (restrictFunctor ψ)) m).hom ≫
        (ModuleCat.restrictScalars χ).map (scalarCoefficientPresentationIso r ψ S m).hom ≫
        (ModuleCat.restrictScalarsComp χ ψ).inv.app (coefficientPresentationModule r S m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

/-- **The earned actual scalar homology comparisons compose over the original ring maps.**
For original `χ,ψ,S,r,m`, the direct comparison over `ψχ` is the two original
homology comparisons followed by the inverse native restriction-composition chart.
Its proof uses actual cycle/boundary coordinates, not an assumed outcome isomorphism.

Source: earned native homology presentation charts and original scalar quotient composition.
-/
theorem scalarCoefficientHomologyPresentationIso_comp :
    (scalarCoefficientHomologyPresentationIso r (ψ.comp χ) S m).hom =
      (scalarCoefficientHomologyPresentationIso r χ (S.map (restrictFunctor ψ)) m).hom ≫
        (ModuleCat.restrictScalars χ).map (scalarCoefficientHomologyPresentationIso r ψ S m).hom ≫
        (ModuleCat.restrictScalarsComp χ ψ).inv.app ((coefficientHomologyFunctor r m).obj S) := by
  apply (cancel_mono ((ModuleCat.restrictScalars (ψ.comp χ)).map
    (coefficientHomologyPresentationIso r S m).hom)).1
  calc
    _ = (coefficientHomologyPresentationIso r (S.map (restrictFunctor (ψ.comp χ))) m).hom ≫
        (scalarCoefficientPresentationIso r (ψ.comp χ) S m).hom :=
      scalarCoefficientHomologyPresentationIso_coordinate r (ψ.comp χ) S m
    _ = (coefficientHomologyPresentationIso r (S.map (restrictFunctor (ψ.comp χ))) m).hom ≫
        ((scalarCoefficientPresentationIso r χ (S.map (restrictFunctor ψ)) m).hom ≫
          (ModuleCat.restrictScalars χ).map (scalarCoefficientPresentationIso r ψ S m).hom ≫
          (ModuleCat.restrictScalarsComp χ ψ).inv.app (coefficientPresentationModule r S m)) := by
      rw [scalarCoefficientPresentationIso_comp]
    _ = ((scalarCoefficientHomologyPresentationIso r χ (S.map (restrictFunctor ψ)) m).hom ≫
          (ModuleCat.restrictScalars χ).map
            (coefficientHomologyPresentationIso r (S.map (restrictFunctor ψ)) m).hom) ≫
        (ModuleCat.restrictScalars χ).map (scalarCoefficientPresentationIso r ψ S m).hom ≫
        (ModuleCat.restrictScalarsComp χ ψ).inv.app (coefficientPresentationModule r S m) := by
      rw [scalarCoefficientHomologyPresentationIso_coordinate, Category.assoc]
    _ = (scalarCoefficientHomologyPresentationIso r χ (S.map (restrictFunctor ψ)) m).hom ≫
        (ModuleCat.restrictScalars χ).map
          ((coefficientHomologyPresentationIso r (S.map (restrictFunctor ψ)) m).hom ≫
            (scalarCoefficientPresentationIso r ψ S m).hom) ≫
        (ModuleCat.restrictScalarsComp χ ψ).inv.app (coefficientPresentationModule r S m) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (scalarCoefficientHomologyPresentationIso r χ (S.map (restrictFunctor ψ)) m).hom ≫
        (ModuleCat.restrictScalars χ).map
          ((scalarCoefficientHomologyPresentationIso r ψ S m).hom ≫
            (ModuleCat.restrictScalars ψ).map (coefficientHomologyPresentationIso r S m).hom) ≫
        (ModuleCat.restrictScalarsComp χ ψ).inv.app (coefficientPresentationModule r S m) := by
      rw [scalarCoefficientHomologyPresentationIso_coordinate]
    _ = (scalarCoefficientHomologyPresentationIso r χ (S.map (restrictFunctor ψ)) m).hom ≫
        (ModuleCat.restrictScalars χ).map (scalarCoefficientHomologyPresentationIso r ψ S m).hom ≫
        ((ModuleCat.restrictScalars χ).map
            ((ModuleCat.restrictScalars ψ).map (coefficientHomologyPresentationIso r S m).hom) ≫
          (ModuleCat.restrictScalarsComp χ ψ).inv.app (coefficientPresentationModule r S m)) := by
      rw [Functor.map_comp, Category.assoc, Category.assoc]
    _ = (scalarCoefficientHomologyPresentationIso r χ (S.map (restrictFunctor ψ)) m).hom ≫
        (ModuleCat.restrictScalars χ).map (scalarCoefficientHomologyPresentationIso r ψ S m).hom ≫
        ((ModuleCat.restrictScalarsComp χ ψ).inv.app ((coefficientHomologyFunctor r m).obj S) ≫
          (ModuleCat.restrictScalars (ψ.comp χ)).map
            (coefficientHomologyPresentationIso r S m).hom) := by
      rw [(ModuleCat.restrictScalarsComp χ ψ).inv.naturality
        (coefficientHomologyPresentationIso r S m).hom]
    _ = _ := by rw [Category.assoc, Category.assoc]

/-- **The original scalar presentation identity retains the native identity restriction chart.**
For a ring `A` and original `T` over `A`, the actual presentation chart over the
identity ring map agrees with the inverse native `restrictScalarsId` component.

Source: identity on the original native presentation quotient group.
-/
theorem scalarCoefficientPresentationIso_id
    (T : ShortComplex (CoefficientObstructionDiagram C A)) :
    (scalarCoefficientPresentationIso r (RingHom.id A) T m).hom =
      (ModuleCat.restrictScalarsId A).inv.app (coefficientPresentationModule r T m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
