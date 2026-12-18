/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyPresentationMaps
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyZeroCriterion

/-!
# Earned scalar restriction of actual coefficient homology presentations

The actual cycle and boundary predicates are unchanged by scalar restriction.
Their native quotient modules therefore have the identity-group scalar chart.
The two earned homology presentation charts give an actual comparison with the
restricted original homology module. Naturality is proved on original cycle
maps before quotienting, with no flatness or expected homology isomorphism input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA uB

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} {B : Type uB} [Ring A] [Ring B] {X Y : C} (r : Retract X Y)
  (χ : A →+* B) (S : ShortComplex (CoefficientObstructionDiagram C B)) (m : ℕ)

/-- **Original scalar restriction retains the actual cycle module with its restricted action.**
For `χ:A→B`, original complex `S` over `B`, source `r`, and degree `m`,
\(Z_A^m(Res_\chi S)\cong Res_\chi Z_B^m(S)\) is identity on the original cycle vectors.

Source: unchanged original coefficient maps and native scalar restriction of modules.
-/
def scalarCoefficientCyclesIso :
    ModuleCat.of A (coefficientCycles r (S.map (restrictFunctor χ)) m) ≅
      (ModuleCat.restrictScalars χ).obj (ModuleCat.of B (coefficientCycles r S m)) :=
  LinearEquiv.toModuleIso { AddEquiv.refl _ with map_smul' := fun a z => rfl }

/-- **Original scalar restriction retains the actual cycle/boundary quotient module.**
For original `χ,S,r,m`,
\(P_A^m(Res_\chi S)\cong Res_\chi P_B^m(S)\) is identity on the same native quotient
group, with the actual restricted coefficient action.

Source: unchanged original cycle/boundary predicates and native module quotient action.
-/
def scalarCoefficientPresentationIso :
    coefficientPresentationModule r (S.map (restrictFunctor χ)) m ≅
      (ModuleCat.restrictScalars χ).obj (coefficientPresentationModule r S m) :=
  LinearEquiv.toModuleIso { AddEquiv.refl _ with map_smul' := fun a z => rfl }

/-- **The actual scalar presentation chart retains every original quotient representative.**
For original `χ,S,r,m` and `z∈Z_A^m(Res_χ S)`, the chart sends `[z]` to that same
quotient class in the restricted original `B`-module presentation.

Source: identity of the actual native quotient-group chart.
-/
theorem scalarCoefficientPresentationIso_mk
    (z : coefficientCycles r (S.map (restrictFunctor χ)) m) :
    (scalarCoefficientPresentationIso r χ S m).hom.hom (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk z := rfl

/-- **The scalar presentation chart commutes with every original complex-map quotient.**
For original `b:S→T` over `B`,
\(Res_\chi P_B(b)\,e_S=e_TP_A(Res_\chi b)\), proved on the actual cycle representatives.

Source: original middle-map cycle coordinates and actual native quotient mapping.
-/
theorem scalarCoefficientPresentationIso_naturality
    {T : ShortComplex (CoefficientObstructionDiagram C B)} (b : S ⟶ T) :
    coefficientPresentationMap r ((restrictFunctor χ).mapShortComplex.map b) m ≫
        (scalarCoefficientPresentationIso r χ T m).hom =
      (scalarCoefficientPresentationIso r χ S m).hom ≫
        (ModuleCat.restrictScalars χ).map (coefficientPresentationMap r b m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  refine Quotient.inductionOn' z ?_
  intro x
  change Submodule.Quotient.mk
      ((coefficientCycleMap r ((restrictFunctor χ).mapShortComplex.map b) m).hom x) =
    Submodule.Quotient.mk ((coefficientCycleMap r b m).hom x)
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  rw [coefficientCycleMap_apply_val, coefficientCycleMap_apply_val] <;> rfl

/-- **Original scalar restriction gives an earned comparison with restricted native homology.**
For original `χ,S,r,m`,
\(H(Q_A^m(Res_\chi S))\cong Res_\chi H(Q_B^m(S))\) is built from the actual two
native homology presentation charts and the original identity quotient chart.

Source: earned native cycle/boundary presentations and actual scalar restriction.
-/
def scalarCoefficientHomologyPresentationIso :
    (coefficientHomologyFunctor r m).obj (S.map (restrictFunctor χ)) ≅
      (ModuleCat.restrictScalars χ).obj ((coefficientHomologyFunctor r m).obj S) :=
  coefficientHomologyPresentationIso r (S.map (restrictFunctor χ)) m ≪≫
    scalarCoefficientPresentationIso r χ S m ≪≫
    ((ModuleCat.restrictScalars χ).mapIso (coefficientHomologyPresentationIso r S m)).symm

/-- **The actual scalar homology comparison retains its original presentation coordinate.**
For original `χ,S,r,m`, composing its hom map with the restricted original
presentation chart gives the actual restricted-cycle presentation chart.

Source: the two earned homology isomorphisms and native functorial inverse identities.
-/
theorem scalarCoefficientHomologyPresentationIso_coordinate :
    (scalarCoefficientHomologyPresentationIso r χ S m).hom ≫
        (ModuleCat.restrictScalars χ).map (coefficientHomologyPresentationIso r S m).hom =
      (coefficientHomologyPresentationIso r (S.map (restrictFunctor χ)) m).hom ≫
        (scalarCoefficientPresentationIso r χ S m).hom := by
  simp [scalarCoefficientHomologyPresentationIso, Category.assoc, ← Functor.map_comp]

/-- **The earned scalar homology comparison is natural for actual original complex maps.**
For original `b:S→T` over `B`,
\(Res_\chi H_B(b)\,c_S=c_TH_A(Res_\chi b)\), without an expected comparison or flatness input.

Source: actual presentation naturality, scalar quotient naturality, and native iso identities.
-/
theorem scalarCoefficientHomologyPresentationIso_naturality
    {T : ShortComplex (CoefficientObstructionDiagram C B)} (b : S ⟶ T) :
    (coefficientHomologyFunctor r m).map ((restrictFunctor χ).mapShortComplex.map b) ≫
        (scalarCoefficientHomologyPresentationIso r χ T m).hom =
      (scalarCoefficientHomologyPresentationIso r χ S m).hom ≫
        (ModuleCat.restrictScalars χ).map ((coefficientHomologyFunctor r m).map b) := by
  apply (cancel_mono ((ModuleCat.restrictScalars χ).map
    (coefficientHomologyPresentationIso r T m).hom)).1
  calc
    _ = (coefficientHomologyFunctor r m).map ((restrictFunctor χ).mapShortComplex.map b) ≫
        ((coefficientHomologyPresentationIso r (T.map (restrictFunctor χ)) m).hom ≫
          (scalarCoefficientPresentationIso r χ T m).hom) := by
      rw [Category.assoc, scalarCoefficientHomologyPresentationIso_coordinate]
    _ = ((coefficientHomologyPresentationIso r (S.map (restrictFunctor χ)) m).hom ≫
          coefficientPresentationMap r ((restrictFunctor χ).mapShortComplex.map b) m) ≫
        (scalarCoefficientPresentationIso r χ T m).hom := by
      rw [← Category.assoc, coefficientHomologyPresentation_naturality]
    _ = (coefficientHomologyPresentationIso r (S.map (restrictFunctor χ)) m).hom ≫
        ((scalarCoefficientPresentationIso r χ S m).hom ≫
          (ModuleCat.restrictScalars χ).map (coefficientPresentationMap r b m)) := by
      rw [Category.assoc, scalarCoefficientPresentationIso_naturality]
    _ = ((scalarCoefficientHomologyPresentationIso r χ S m).hom ≫
          (ModuleCat.restrictScalars χ).map (coefficientHomologyPresentationIso r S m).hom) ≫
        (ModuleCat.restrictScalars χ).map (coefficientPresentationMap r b m) := by
      rw [← Category.assoc, scalarCoefficientHomologyPresentationIso_coordinate]
    _ = (scalarCoefficientHomologyPresentationIso r χ S m).hom ≫
        (ModuleCat.restrictScalars χ).map
          ((coefficientHomologyPresentationIso r S m).hom ≫ coefficientPresentationMap r b m) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (scalarCoefficientHomologyPresentationIso r χ S m).hom ≫
        (ModuleCat.restrictScalars χ).map
          ((coefficientHomologyFunctor r m).map b ≫
            (coefficientHomologyPresentationIso r T m).hom) := by
      rw [coefficientHomologyPresentation_naturality]
    _ = _ := by rw [Functor.map_comp, Category.assoc]

/-- **The earned scalar comparisons form a module-valued natural homology isomorphism.**
For original `χ,r,m`,
\(ResDiagram_\chi\,H_A^m\cong H_B^m\,ResModule_\chi\) uses the actual native presentation
comparison at every original coefficient complex.

Source: the proved original-complex scalar homology naturality.
-/
def scalarCoefficientHomologyPresentationNatIso :
    (restrictFunctor (C := C) χ).mapShortComplex ⋙ coefficientHomologyFunctor (A := A) r m ≅
      coefficientHomologyFunctor (A := B) r m ⋙ ModuleCat.restrictScalars χ :=
  NatIso.ofComponents (fun S => scalarCoefficientHomologyPresentationIso r χ S m)
    (fun b => scalarCoefficientHomologyPresentationIso_naturality r χ _ m b)

/-- **Actual scalar change reflects and preserves zero coefficient homology.**
For original `χ,S,r,m`,
\(H(Q_A^m(Res_\chi S))=0\iff H(Q_B^m(S))=0\). The original cycle-lift functions are
unchanged by restriction, so no flatness or exact-functor hypothesis is needed.

Source: the actual native cycle-lifting criterion and unchanged original quotient maps.
-/
theorem coefficientHomology_scalar_zero_iff :
    IsZero ((coefficientHomologyFunctor r m).obj (S.map (restrictFunctor χ))) ↔
      IsZero ((coefficientHomologyFunctor r m).obj S) := by
  rw [coefficientHomology_zero_iff_lift, coefficientHomology_zero_iff_lift] <;> rfl

/-- **Actual scalar change retains nonzero coefficient homology as an object.**
For original `χ,S,r,m`, nonzero homology is reflected and preserved by the same
original scalar-restricted coefficient complex.

Source: the earned scalar zero-homology equivalence, without an expected nonzero output.
-/
theorem coefficientHomology_scalar_nonzero_iff :
    (¬ IsZero ((coefficientHomologyFunctor r m).obj (S.map (restrictFunctor χ)))) ↔
      ¬ IsZero ((coefficientHomologyFunctor r m).obj S) :=
  (coefficientHomology_scalar_zero_iff r χ S m).not

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
