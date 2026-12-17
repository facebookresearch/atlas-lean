/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelFunctorChoices

/-!
# Original operator intertwiners after weighted kernel coefficient transport

Fix an additive coefficient functor $F:C\to D$ between preadditive categories with
kernels and finite biproducts. Two original weighted factorizations may lie on different
objects and use independent cofactors and weights. A morphism intertwining their products
and their primary operators induces native kernel maps. If $F$ preserves only these actual
kernels, the transported finite decompositions and their original inverse sums are natural
in that morphism. No compatibility condition is imposed on the chosen weights.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasKernels D]
variable [HasFiniteBiproducts C] [HasFiniteBiproducts D]
variable (F : C ⥤ D) [F.Additive]
variable {X Y : C} {n : ℕ}
variable (P : End X) (A T W : Fin n → End X)
variable (Q : End Y) (B Z V : Fin n → End Y)
variable (hAT : ∀ i, A i * T i = P) (hTA : ∀ i, T i * A i = P)
variable (hAW : ∀ i, Commute (A i) (W i))
variable (hdiv : ∀ i j, i ≠ j → ∃ d : End X, T j = d * A i)
variable (htotal : ∑ i, W i * T i = 1)
variable (hBZ : ∀ i, B i * Z i = Q) (hZB : ∀ i, Z i * B i = Q)
variable (hBV : ∀ i, Commute (B i) (V i))
variable (hdiv' : ∀ i j, i ≠ j → ∃ d : End Y, Z j = d * B i)
variable (htotal' : ∑ i, V i * Z i = 1)
variable (f : X ⟶ Y) (hP : P.asHom ≫ f = f ≫ Q.asHom)
variable (hA : ∀ i, (A i).asHom ≫ f = f ≫ (B i).asHom)
variable [PreservesLimit (parallelPair P.asHom 0) F]
variable [PreservesLimit (parallelPair Q.asHom 0) F]
variable [∀ i, PreservesLimit (parallelPair (A i).asHom 0) F]
variable [∀ i, PreservesLimit (parallelPair (B i).asHom 0) F]

/-- **An original operator intertwiner preserves the transported primary decomposition.**
For additive $F:C\to D$ preserving the actual kernels of two weighted factorizations,
$f:X\to Y$ satisfying $Pf=fQ$ and $A_if=fB_i$ induces native mapped product and
primary-kernel maps. The product map followed by the target decomposition equals the source
decomposition followed by the biproduct of primary maps, without any cofactor-square premise.

Source: derived here.
-/
@[reassoc] theorem mapFamilyIso_morphism :
    kernel.map (F.map P.asHom) (F.map Q.asHom) (F.map f) (F.map f)
        (by rw [← F.map_comp, hP, F.map_comp]) ≫
        (mapFamilyIso F Q B Z V hBZ hZB hBV hdiv' htotal').hom =
      (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom ≫
        biproduct.map (fun i => kernel.map (F.map (A i).asHom) (F.map (B i).asHom)
          (F.map f) (F.map f) (by rw [← F.map_comp, hA i, F.map_comp])) := by
  apply biproduct.hom_ext
  intro i
  simp only [Category.assoc, biproduct.map_π, mapFamilyIso_hom_π, mapFamilyIso_hom_π_assoc,
    kernel_map_comp_preserves_kernel_iso_inv_assoc, PreservesKernel.iso_hom,
    kernelComparison_comp_kernel_map, kernelComparison_comp_kernel_map_assoc]
  have h := congrArg (fun m => m ≫ biproduct.π (fun k => kernel (B k).asHom) i)
    (familyIso_hom_naturality P A T W Q B Z V hAT hTA hAW hdiv htotal
      hBZ hZB hBV hdiv' htotal' f hP hA)
  have hc : kernel.map P.asHom Q.asHom f f hP ≫
      factorProjection Q B Z V hBZ hBV i =
    factorProjection P A T W hAT hAW i ≫
      kernel.map (A i).asHom (B i).asHom f f (hA i) := by
    simpa only [Category.assoc, familyIso_hom_π, familyIso_hom_π_assoc,
      biproduct.map_π] using h
  have hm := congrArg (fun m => F.map m) hc
  simp only [F.map_comp] at hm
  simpa only [Category.assoc] using
    congrArg (fun m => (PreservesKernel.iso F P.asHom).inv ≫ m ≫
      kernelComparison (B i).asHom F) hm

/-- **The actual inverse sums are natural in the mapped original intertwiner.**
For additive $F:C\to D$ between preadditive categories with kernels and finite biproducts,
let two original weighted factorizations be intertwined by $Pf=fQ$ and $A_if=fB_i$.
If $F$ preserves only their actual product and factor kernels, the biproduct of primary
maps followed by the
target inverse equals the source inverse followed by the mapped native product-kernel map.
The inverse maps remain sums of original factor inclusions.

Source: derived here.
-/
@[reassoc] theorem mapFamilyIso_inv_morphism :
    biproduct.map (fun i => kernel.map (F.map (A i).asHom) (F.map (B i).asHom)
        (F.map f) (F.map f) (by rw [← F.map_comp, hA i, F.map_comp])) ≫
        (mapFamilyIso F Q B Z V hBZ hZB hBV hdiv' htotal').inv =
      (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).inv ≫
        kernel.map (F.map P.asHom) (F.map Q.asHom) (F.map f) (F.map f)
          (by rw [← F.map_comp, hP, F.map_comp]) := by
  apply (cancel_epi (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom).mp
  rw [← Category.assoc,
    ← mapFamilyIso_morphism F P A T W Q B Z V hAT hTA hAW hdiv htotal
      hBZ hZB hBV hdiv' htotal' f hP hA]
  simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]

/-- **Actual mapped primary projectors are natural in the original intertwiner.**
For additive $F:C\to D$ between preadditive categories with kernels and finite biproducts,
let $f:X\to Y$ intertwine the products and factors of two actual weighted factorizations.
If $F$ preserves only these kernels, the native product-kernel
map associated to $f$ intertwines each source and target projector obtained from the actual
transported weighted decompositions. This follows from the earned decomposition squares and
the native biproduct inclusion-projection equations.

Source: derived here.
-/
@[reassoc] theorem mapFamilyIso_projector_morphism (i : Fin n) :
    kernel.map (F.map P.asHom) (F.map Q.asHom) (F.map f) (F.map f)
        (by rw [← F.map_comp, hP, F.map_comp]) ≫
        (mapFamilyIso F Q B Z V hBZ hZB hBV hdiv' htotal').hom ≫
        biproduct.π (fun k => kernel (F.map (B k).asHom)) i ≫
        biproduct.ι (fun k => kernel (F.map (B k).asHom)) i ≫
        (mapFamilyIso F Q B Z V hBZ hZB hBV hdiv' htotal').inv =
      (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom ≫
        biproduct.π (fun k => kernel (F.map (A k).asHom)) i ≫
        biproduct.ι (fun k => kernel (F.map (A k).asHom)) i ≫
        (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).inv ≫
        kernel.map (F.map P.asHom) (F.map Q.asHom) (F.map f) (F.map f)
          (by rw [← F.map_comp, hP, F.map_comp]) := by
  let eX := mapFamilyIso F P A T W hAT hTA hAW hdiv htotal
  let eY := mapFamilyIso F Q B Z V hBZ hZB hBV hdiv' htotal'
  let kP := kernel.map (F.map P.asHom) (F.map Q.asHom) (F.map f) (F.map f)
    (by rw [← F.map_comp, hP, F.map_comp])
  let kA := fun i => kernel.map (F.map (A i).asHom) (F.map (B i).asHom)
    (F.map f) (F.map f) (by rw [← F.map_comp, hA i, F.map_comp])
  have hh : kP ≫ eY.hom = eX.hom ≫ biproduct.map kA :=
    mapFamilyIso_morphism F P A T W Q B Z V hAT hTA hAW hdiv htotal
      hBZ hZB hBV hdiv' htotal' f hP hA
  have hi : biproduct.map kA ≫ eY.inv = eX.inv ≫ kP :=
    mapFamilyIso_inv_morphism F P A T W Q B Z V hAT hTA hAW hdiv htotal
      hBZ hZB hBV hdiv' htotal' f hP hA
  have hk : biproduct.map kA ≫
      biproduct.π (fun k => kernel (F.map (B k).asHom)) i ≫
      biproduct.ι (fun k => kernel (F.map (B k).asHom)) i =
    biproduct.π (fun k => kernel (F.map (A k).asHom)) i ≫
      biproduct.ι (fun k => kernel (F.map (A k).asHom)) i ≫ biproduct.map kA := by
    simp only [Category.assoc, biproduct.map_π_assoc, biproduct.ι_map]
  calc
    kP ≫ eY.hom ≫ biproduct.π _ i ≫ biproduct.ι _ i ≫ eY.inv =
        eX.hom ≫ biproduct.map kA ≫ biproduct.π _ i ≫ biproduct.ι _ i ≫ eY.inv := by
      simpa only [Category.assoc] using
        congrArg (fun m => m ≫ biproduct.π _ i ≫ biproduct.ι _ i ≫ eY.inv) hh
    _ = eX.hom ≫ biproduct.π _ i ≫ biproduct.ι _ i ≫ biproduct.map kA ≫ eY.inv := by
      simpa only [Category.assoc] using congrArg (fun m => eX.hom ≫ m ≫ eY.inv) hk
    _ = eX.hom ≫ biproduct.π _ i ≫ biproduct.ι _ i ≫ eX.inv ≫ kP := by
      simpa only [Category.assoc] using
        congrArg (fun m => eX.hom ≫ biproduct.π _ i ≫ biproduct.ι _ i ≫ m) hi

end CategoryTheory.Limits.WeightedKernel
