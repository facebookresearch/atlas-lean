/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionKernelCokernel

/-!
# Unconditional scalar maps on actual coefficient kernels and cokernels

For any original ring homomorphism, the scalar-restriction chart gives actual
maps from restricted native kernels and to restricted native cokernels. The
maps are constructed by native lift and descent, using the original coefficient
arrow square. No flatness, exactness preservation, or target isomorphism is
assumed. Their native coordinate equations characterize them uniquely.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA uB

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} {B : Type uB} [Ring A] [Ring B] {X Y : C} (r : Retract X Y)
  (χ : A →+* B) {S T : CoefficientObstructionDiagram C B} (f : S ⟶ T) (m : ℕ)

private theorem restriction_inverse_square :
    (restrictModuleIso r χ S m).inv ≫
        coefficientMap r ((restrictFunctor χ).map f) m =
      (ModuleCat.restrictScalars χ).map (coefficientMap r f m) ≫
        (restrictModuleIso r χ T m).inv := by
  apply (cancel_mono (restrictModuleIso r χ T m).hom).1
  calc
    _ = (restrictModuleIso r χ S m).inv ≫
        (coefficientMap r ((restrictFunctor χ).map f) m ≫
          (restrictModuleIso r χ T m).hom) := Category.assoc _ _ _
    _ = (restrictModuleIso r χ S m).inv ≫
        ((restrictModuleIso r χ S m).hom ≫
          (ModuleCat.restrictScalars χ).map (coefficientMap r f m)) := by
      rw [restrictModuleIso_naturality]
    _ = (ModuleCat.restrictScalars χ).map (coefficientMap r f m) := by
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    _ = _ := by simp

/-- **Original scalar restriction gives an actual map from the restricted native kernel.**
For `χ:A→B`, original `f:S→T` over `B`, and degree `m`, the map is
\(\operatorname{Res}_{\chi}\ker Q_B(f)\to\ker Q_A(\operatorname{Res}_{\chi}f)\).
Its lift uses the actual original kernel inclusion and the inverse scalar chart.

Source: the original scalar arrow square and native kernel universal property.
-/
def scalarKernelMap :
    (ModuleCat.restrictScalars χ).obj (kernel (coefficientMap r f m)) ⟶
      kernel (coefficientMap r ((restrictFunctor χ).map f) m) :=
  kernel.lift _
    ((ModuleCat.restrictScalars χ).map (kernel.ι (coefficientMap r f m)) ≫
      (restrictModuleIso r χ S m).inv) (by
        rw [Category.assoc, restriction_inverse_square, ← Category.assoc,
          ← Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp])

/-- **Original scalar restriction gives an actual map to the restricted native cokernel.**
For `χ:A→B`, original `f:S→T`, and degree `m`, the map is
\(\operatorname{coker}Q_A(\operatorname{Res}_{\chi}f)
\to\operatorname{Res}_{\chi}\operatorname{coker}Q_B(f)\).
Its descent uses the actual original projection and scalar chart.

Source: the original scalar arrow square and native cokernel universal property.
-/
def scalarCokernelMap :
    cokernel (coefficientMap r ((restrictFunctor χ).map f) m) ⟶
      (ModuleCat.restrictScalars χ).obj (cokernel (coefficientMap r f m)) :=
  cokernel.desc _
    ((restrictModuleIso r χ T m).hom ≫
      (ModuleCat.restrictScalars χ).map (cokernel.π (coefficientMap r f m))) (by
        rw [← Category.assoc, restrictModuleIso_naturality, Category.assoc,
          ← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero])

/-- **The actual scalar kernel map retains its original inclusion coordinate.**
For the original `χ,f,m`,
\(\iota_A K_{\chi}=e_S^{-1}\operatorname{Res}_{\chi}(\iota_B)\).
No invertibility of this kernel comparison is asserted or assumed.

Source: the actual native kernel lift equation.
-/
theorem scalarKernelMap_inclusion :
    scalarKernelMap r χ f m ≫ kernel.ι (coefficientMap r ((restrictFunctor χ).map f) m) =
      (ModuleCat.restrictScalars χ).map (kernel.ι (coefficientMap r f m)) ≫
        (restrictModuleIso r χ S m).inv := by
  simp [scalarKernelMap]

/-- **The actual scalar cokernel map retains its original projection coordinate.**
For the original `χ,f,m`,
\(C_{\chi}\pi_A=\operatorname{Res}_{\chi}(\pi_B)e_T\).
No invertibility of this cokernel comparison is asserted or assumed.

Source: the actual native cokernel descent equation.
-/
theorem scalarCokernelMap_projection :
    cokernel.π (coefficientMap r ((restrictFunctor χ).map f) m) ≫
        scalarCokernelMap r χ f m =
      (restrictModuleIso r χ T m).hom ≫
        (ModuleCat.restrictScalars χ).map (cokernel.π (coefficientMap r f m)) := by
  simp [scalarCokernelMap]

/-- **The original scalar kernel coordinate determines its native comparison uniquely.**
For original `χ,f,m`, any native map with the same actual kernel-inclusion
coordinate equals \(K_{\chi}\).

Source: monomorphism of the actual native kernel inclusion.
-/
theorem scalarKernelMap_unique
    (k : (ModuleCat.restrictScalars χ).obj (kernel (coefficientMap r f m)) ⟶
      kernel (coefficientMap r ((restrictFunctor χ).map f) m))
    (hk : k ≫ kernel.ι (coefficientMap r ((restrictFunctor χ).map f) m) =
      (ModuleCat.restrictScalars χ).map (kernel.ι (coefficientMap r f m)) ≫
        (restrictModuleIso r χ S m).inv) : k = scalarKernelMap r χ f m := by
  apply (cancel_mono (kernel.ι (coefficientMap r ((restrictFunctor χ).map f) m))).1
  exact hk.trans (scalarKernelMap_inclusion r χ f m).symm

/-- **The original scalar cokernel coordinate determines its native comparison uniquely.**
For original `χ,f,m`, any native map with the same actual cokernel-projection
coordinate equals \(C_{\chi}\).

Source: epimorphism of the actual native cokernel projection.
-/
theorem scalarCokernelMap_unique
    (k : cokernel (coefficientMap r ((restrictFunctor χ).map f) m) ⟶
      (ModuleCat.restrictScalars χ).obj (cokernel (coefficientMap r f m)))
    (hk : cokernel.π (coefficientMap r ((restrictFunctor χ).map f) m) ≫ k =
      (restrictModuleIso r χ T m).hom ≫
        (ModuleCat.restrictScalars χ).map (cokernel.π (coefficientMap r f m))) :
    k = scalarCokernelMap r χ f m := by
  apply (cancel_epi (cokernel.π (coefficientMap r ((restrictFunctor χ).map f) m))).1
  exact hk.trans (scalarCokernelMap_projection r χ f m).symm

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
