/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelFunctorIso

/-!
# Natural transformations on actual preserved weighted kernel decompositions

Let $F,G:C\to D$ be additive functors between preadditive categories with kernels and
finite biproducts. Suppose both preserve the product and factor kernels of one original
weighted factorization. Every $\tau:F\Rightarrow G$ then gives native kernel maps on
the product and the factors. The transported decompositions intertwine those maps, as do
their inverses and their finite primary projectors. The needed squares come from naturality
of $\tau$ on the original inclusions and projections, not from supplied outcome equations.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasKernels D]
variable [HasFiniteBiproducts C] [HasFiniteBiproducts D]
variable (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G)
variable {X : C} {n : ℕ} (P : End X) (A T W : Fin n → End X)
variable (hAT : ∀ i, A i * T i = P) (hTA : ∀ i, T i * A i = P)
variable (hAW : ∀ i, Commute (A i) (W i))
variable (hdiv : ∀ i j, i ≠ j → ∃ d : End X, T j = d * A i)
variable (htotal : ∑ i, W i * T i = 1)
variable [PreservesLimit (parallelPair P.asHom 0) F]
variable [PreservesLimit (parallelPair P.asHom 0) G]
variable [∀ i, PreservesLimit (parallelPair (A i).asHom 0) F]
variable [∀ i, PreservesLimit (parallelPair (A i).asHom 0) G]

/-- **A coefficient natural transformation intertwines the finite weighted decomposition.**
For additive $F,G:C\to D$ preserving the actual product and factor kernels of a weighted
factorization and $\tau:F\Rightarrow G$, the native map on $\ker F(P)$ followed by
the $G$-decomposition equals the $F$-decomposition followed by the biproduct of native maps
on $\ker F(A_i)$. Each square is earned from the original coefficient naturality law.

Source: derived here.
-/
@[reassoc] theorem mapFamilyIso_natTrans :
    kernel.map (F.map P.asHom) (G.map P.asHom) (τ.app X) (τ.app X)
        (τ.naturality P.asHom) ≫
        (mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).hom =
      (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom ≫
        biproduct.map (fun i => kernel.map (F.map (A i).asHom) (G.map (A i).asHom)
          (τ.app X) (τ.app X) (τ.naturality (A i).asHom)) := by
  apply biproduct.hom_ext
  intro i
  simp only [Category.assoc, biproduct.map_π, mapFamilyIso_hom_π, mapFamilyIso_hom_π_assoc,
    preservesKernel_inv_natTrans_assoc, PreservesKernel.iso_hom,
    kernelComparison_natTrans, kernelComparison_natTrans_assoc]
  have h := congrArg
    (fun m => (PreservesKernel.iso F P.asHom).inv ≫ m ≫
      kernelComparison (A i).asHom G)
    (τ.naturality (factorProjection P A T W hAT hAW i))
  simpa only [Category.assoc] using h.symm

/-- **The original inverse sum is natural in the coefficient functor.**
For additive $F,G:C\to D$ preserving the actual kernels in a structural weighted
factorization and $\tau:F\Rightarrow G$, the biproduct of native primary-kernel maps
followed by the $G$-inverse equals the $F$-inverse followed by the native product-kernel map.
The inverses remain the transported sums of the original factor inclusions.

Source: derived here.
-/
@[reassoc] theorem mapFamilyIso_inv_natTrans :
    biproduct.map (fun i => kernel.map (F.map (A i).asHom) (G.map (A i).asHom)
        (τ.app X) (τ.app X) (τ.naturality (A i).asHom)) ≫
        (mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).inv =
      (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).inv ≫
        kernel.map (F.map P.asHom) (G.map P.asHom) (τ.app X) (τ.app X)
          (τ.naturality P.asHom) := by
  apply (cancel_epi (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom).mp
  rw [← Category.assoc, ← mapFamilyIso_natTrans F G τ P A T W hAT hTA hAW hdiv htotal]
  simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]

/-- **Transported primary projectors commute with the actual coefficient kernel map.**
For additive $F,G:C\to D$ preserving only the product and factor kernels of a weighted
factorization, every $\tau:F\Rightarrow G$ intertwines their primary projectors.
These are the projectors defined by the actual transported kernel decompositions; the
coefficient kernel map is the native lift of the component $\tau_X$.

Source: derived here.
-/
@[reassoc] theorem mapFamilyIso_projector_natTrans (i : Fin n) :
    kernel.map (F.map P.asHom) (G.map P.asHom) (τ.app X) (τ.app X)
        (τ.naturality P.asHom) ≫
        (mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).hom ≫
        biproduct.π (fun k => kernel (G.map (A k).asHom)) i ≫
        biproduct.ι (fun k => kernel (G.map (A k).asHom)) i ≫
        (mapFamilyIso G P A T W hAT hTA hAW hdiv htotal).inv =
      (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).hom ≫
        biproduct.π (fun k => kernel (F.map (A k).asHom)) i ≫
        biproduct.ι (fun k => kernel (F.map (A k).asHom)) i ≫
        (mapFamilyIso F P A T W hAT hTA hAW hdiv htotal).inv ≫
        kernel.map (F.map P.asHom) (G.map P.asHom) (τ.app X) (τ.app X)
          (τ.naturality P.asHom) := by
  let eF := mapFamilyIso F P A T W hAT hTA hAW hdiv htotal
  let eG := mapFamilyIso G P A T W hAT hTA hAW hdiv htotal
  let kP := kernel.map (F.map P.asHom) (G.map P.asHom) (τ.app X) (τ.app X)
    (τ.naturality P.asHom)
  let kA := fun k => kernel.map (F.map (A k).asHom) (G.map (A k).asHom)
    (τ.app X) (τ.app X) (τ.naturality (A k).asHom)
  have hh : kP ≫ eG.hom = eF.hom ≫ biproduct.map kA :=
    mapFamilyIso_natTrans F G τ P A T W hAT hTA hAW hdiv htotal
  have hi : biproduct.map kA ≫ eG.inv = eF.inv ≫ kP :=
    mapFamilyIso_inv_natTrans F G τ P A T W hAT hTA hAW hdiv htotal
  have hk : biproduct.map kA ≫
      biproduct.π (fun k => kernel (G.map (A k).asHom)) i ≫
      biproduct.ι (fun k => kernel (G.map (A k).asHom)) i =
    biproduct.π (fun k => kernel (F.map (A k).asHom)) i ≫
      biproduct.ι (fun k => kernel (F.map (A k).asHom)) i ≫ biproduct.map kA := by
    simp only [Category.assoc, biproduct.map_π_assoc, biproduct.ι_map]
  calc
    kP ≫ eG.hom ≫ biproduct.π _ i ≫ biproduct.ι _ i ≫ eG.inv =
        eF.hom ≫ biproduct.map kA ≫ biproduct.π _ i ≫ biproduct.ι _ i ≫ eG.inv := by
      simpa only [Category.assoc] using
        congrArg (fun m => m ≫ biproduct.π _ i ≫ biproduct.ι _ i ≫ eG.inv) hh
    _ = eF.hom ≫ biproduct.π _ i ≫ biproduct.ι _ i ≫ biproduct.map kA ≫ eG.inv := by
      simpa only [Category.assoc] using congrArg (fun m => eF.hom ≫ m ≫ eG.inv) hk
    _ = eF.hom ≫ biproduct.π _ i ≫ biproduct.ι _ i ≫ eF.inv ≫ kP := by
      simpa only [Category.assoc] using
        congrArg (fun m => eF.hom ≫ biproduct.π _ i ≫ biproduct.ι _ i ≫ m) hi

end CategoryTheory.Limits.WeightedKernel
