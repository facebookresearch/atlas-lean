/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionScalarKernelCokernel

/-!
# Original arrow naturality of the actual scalar kernel and cokernel comparisons

The two native comparisons are natural on the original coefficient-arrow
squares. The proof retains their original inclusion and projection coordinates,
and uses only the actual quotient-module restriction chart. Invertibility of
the comparisons, flatness, and preservation of exactness are not premises.

The coefficient module and comparison interfaces are the actual published
thirteen-file source boundary on Atlas #58531.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA uB

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} {B : Type uB} [Ring A] [Ring B] {X Y : C} (r : Retract X Y)
  (χ : A →+* B) (m : ℕ)

/-- **Original arrow squares commute with the actual scalar kernel comparison.**
For `χ:A→B`, original arrows `a,b` over `B`, and an actual square `d:a→b`,
\(K_A(Res\,d)K_{\chi,a}=K_{\chi,b}Res(K_B(d))\).

Source: native kernel inclusion coordinates and the original scalar restriction chart.
-/
theorem scalarKernelMap_naturality
    {a b : Arrow (CoefficientObstructionDiagram C B)} (d : a ⟶ b) :
    (ModuleCat.restrictScalars χ).map ((coefficientKernelFunctor r m).map d) ≫
        scalarKernelMap r χ b.hom m =
      scalarKernelMap r χ a.hom m ≫
        (coefficientKernelFunctor r m).map ((restrictFunctor χ).mapArrow.map d) := by
  apply (cancel_mono
    (kernel.ι (coefficientMap r ((restrictFunctor χ).map b.hom) m))).1
  calc
    _ = (ModuleCat.restrictScalars χ).map ((coefficientKernelFunctor r m).map d) ≫
        ((ModuleCat.restrictScalars χ).map (kernel.ι (coefficientMap r b.hom m)) ≫
          (restrictModuleIso r χ b.left m).inv) := by
      rw [Category.assoc, scalarKernelMap_inclusion]
    _ = (ModuleCat.restrictScalars χ).map
        ((coefficientKernelFunctor r m).map d ≫ kernel.ι (coefficientMap r b.hom m)) ≫
          (restrictModuleIso r χ b.left m).inv := by
      rw [Functor.map_comp, Category.assoc]
    _ = (ModuleCat.restrictScalars χ).map
        (kernel.ι (coefficientMap r a.hom m) ≫ coefficientMap r d.left m) ≫
          (restrictModuleIso r χ b.left m).inv := by
      rw [coefficientKernelFunctor_inclusion]
    _ = (ModuleCat.restrictScalars χ).map (kernel.ι (coefficientMap r a.hom m)) ≫
        ((ModuleCat.restrictScalars χ).map (coefficientMap r d.left m) ≫
          (restrictModuleIso r χ b.left m).inv) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (ModuleCat.restrictScalars χ).map (kernel.ι (coefficientMap r a.hom m)) ≫
        ((restrictModuleIso r χ a.left m).inv ≫
          coefficientMap r ((restrictFunctor χ).map d.left) m) := by
      rw [(restrictQuotientIso r χ m).inv.naturality d.left]
    _ = ((ModuleCat.restrictScalars χ).map (kernel.ι (coefficientMap r a.hom m)) ≫
          (restrictModuleIso r χ a.left m).inv) ≫
        coefficientMap r ((restrictFunctor χ).map d.left) m :=
      (Category.assoc _ _ _).symm
    _ = (scalarKernelMap r χ a.hom m ≫
          kernel.ι (coefficientMap r ((restrictFunctor χ).map a.hom) m)) ≫
        coefficientMap r ((restrictFunctor χ).map d.left) m := by
      rw [scalarKernelMap_inclusion]
    _ = scalarKernelMap r χ a.hom m ≫
        ((coefficientKernelFunctor r m).map ((restrictFunctor χ).mapArrow.map d) ≫
          kernel.ι (coefficientMap r ((restrictFunctor χ).map b.hom) m)) := by
      rw [coefficientKernelFunctor_inclusion, Category.assoc]
    _ = _ := (Category.assoc _ _ _).symm

/-- **Original arrow squares commute with the actual scalar cokernel comparison.**
For `χ:A→B` and original `d:a→b`,
\(Res(C_B(d))C_{\chi,a}=C_{\chi,b}C_A(Res\,d)\).

Source: native cokernel projection coordinates and the original scalar restriction chart.
-/
theorem scalarCokernelMap_naturality
    {a b : Arrow (CoefficientObstructionDiagram C B)} (d : a ⟶ b) :
    (coefficientCokernelFunctor r m).map ((restrictFunctor χ).mapArrow.map d) ≫
        scalarCokernelMap r χ b.hom m =
      scalarCokernelMap r χ a.hom m ≫
        (ModuleCat.restrictScalars χ).map ((coefficientCokernelFunctor r m).map d) := by
  apply (cancel_epi
    (cokernel.π (coefficientMap r ((restrictFunctor χ).map a.hom) m))).1
  calc
    _ = coefficientMap r ((restrictFunctor χ).map d.right) m ≫
        (cokernel.π (coefficientMap r ((restrictFunctor χ).map b.hom) m) ≫
          scalarCokernelMap r χ b.hom m) := by
      rw [← Category.assoc, coefficientCokernelFunctor_projection, Category.assoc]
    _ = coefficientMap r ((restrictFunctor χ).map d.right) m ≫
        ((restrictModuleIso r χ b.right m).hom ≫
          (ModuleCat.restrictScalars χ).map (cokernel.π (coefficientMap r b.hom m))) := by
      rw [scalarCokernelMap_projection]
    _ = (coefficientMap r ((restrictFunctor χ).map d.right) m ≫
          (restrictModuleIso r χ b.right m).hom) ≫
        (ModuleCat.restrictScalars χ).map (cokernel.π (coefficientMap r b.hom m)) :=
      (Category.assoc _ _ _).symm
    _ = ((restrictModuleIso r χ a.right m).hom ≫
          (ModuleCat.restrictScalars χ).map (coefficientMap r d.right m)) ≫
        (ModuleCat.restrictScalars χ).map (cokernel.π (coefficientMap r b.hom m)) := by
      rw [restrictModuleIso_naturality]
    _ = (restrictModuleIso r χ a.right m).hom ≫
        (ModuleCat.restrictScalars χ).map
          (coefficientMap r d.right m ≫ cokernel.π (coefficientMap r b.hom m)) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (restrictModuleIso r χ a.right m).hom ≫
        (ModuleCat.restrictScalars χ).map
          (cokernel.π (coefficientMap r a.hom m) ≫ (coefficientCokernelFunctor r m).map d) := by
      rw [coefficientCokernelFunctor_projection]
    _ = ((restrictModuleIso r χ a.right m).hom ≫
          (ModuleCat.restrictScalars χ).map (cokernel.π (coefficientMap r a.hom m))) ≫
        (ModuleCat.restrictScalars χ).map ((coefficientCokernelFunctor r m).map d) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (cokernel.π (coefficientMap r ((restrictFunctor χ).map a.hom) m) ≫
          scalarCokernelMap r χ a.hom m) ≫
        (ModuleCat.restrictScalars χ).map ((coefficientCokernelFunctor r m).map d) := by
      rw [scalarCokernelMap_projection]
    _ = _ := Category.assoc _ _ _

/-- **The actual scalar kernel comparisons form a native module-valued transformation.**
For original `χ,r,m`, its components are the native maps
\(Res_{\chi}\ker Q_B(a)\to\ker Q_A(Res_{\chi}a)\).

Source: the actual scalar kernel comparisons and original-arrow naturality.
-/
def scalarCoefficientKernelTransformation :
    coefficientKernelFunctor r m ⋙ ModuleCat.restrictScalars χ ⟶
      (restrictFunctor χ).mapArrow ⋙ coefficientKernelFunctor r m where
  app a := scalarKernelMap r χ a.hom m
  naturality d := scalarKernelMap_naturality r χ m d

/-- **The actual scalar cokernel comparisons form a native module-valued transformation.**
For original `χ,r,m`, its components are the native maps
\(coker Q_A(Res_{\chi}a)\to Res_{\chi}\operatorname{coker}Q_B(a)\).

Source: the actual scalar cokernel comparisons and original-arrow naturality.
-/
def scalarCoefficientCokernelTransformation :
    (restrictFunctor χ).mapArrow ⋙ coefficientCokernelFunctor r m ⟶
      coefficientCokernelFunctor r m ⋙ ModuleCat.restrictScalars χ where
  app a := scalarCokernelMap r χ a.hom m
  naturality d := scalarCokernelMap_naturality r χ m d

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
