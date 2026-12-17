/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelFunctorMorphisms
public import MathlibExt.CategoryTheory.Preadditive.WeightedBiproductFunctorCoherence

/-!
# Interchange of original operator maps and coefficient transformations

An original operator intertwiner $f:X\to Y$ and a coefficient natural transformation
$\tau:F\Rightarrow G$ give two ordered routes between the corresponding native kernel
objects. Both routes restrict the same actual ambient map because
$Ff\,\tau_Y=\tau_X\,Gf$. Their kernel maps and finite biproduct maps are therefore equal.
No kernel preservation is needed for the raw interchange law; preservation of only the
actual product and factor kernels permits applying the weighted decomposition charts.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
variable (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
variable (τ : F ⟶ G) {X Y : C}

/-- **Source intertwiners and coefficient transformations commute on actual kernel maps.**
For zero-preserving $F,G:C\to D$, $\tau:F\Rightarrow G$, and an original
intertwiner $pf=fq$, the route through the mapped $Ff$ then $\tau_Y$ equals the route
through $\tau_X$ then mapped $Gf$ on the indicated kernels. The square is earned from
native naturality of $\tau$ and the original kernel inclusion.

Source: derived here.
-/
@[reassoc] theorem kernel_coefficient_interchange
    (p : X ⟶ X) (q : Y ⟶ Y) (f : X ⟶ Y) (h : p ≫ f = f ≫ q)
    [HasKernel (F.map p)] [HasKernel (F.map q)]
    [HasKernel (G.map p)] [HasKernel (G.map q)] :
    kernel.map (F.map p) (F.map q) (F.map f) (F.map f)
        (by rw [← F.map_comp, h, F.map_comp]) ≫
        kernel.map (F.map q) (G.map q) (τ.app Y) (τ.app Y) (τ.naturality q) =
      kernel.map (F.map p) (G.map p) (τ.app X) (τ.app X) (τ.naturality p) ≫
        kernel.map (G.map p) (G.map q) (G.map f) (G.map f)
          (by rw [← G.map_comp, h, G.map_comp]) := by
  apply (cancel_mono (kernel.ι (G.map q))).mp
  simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]
  exact congrArg (fun m => kernel.ι (F.map p) ≫ m) (τ.naturality f)

/-- **Finite primary-kernel biproduct maps retain the same source-coefficient interchange.**
For zero-preserving $F,G:C\to D$, $\tau:F\Rightarrow G$, and a finite family of
original intertwiners $p_if=fq_i$, the two biproduct routes of native kernel maps agree.
The proof applies the earned ambient naturality equation componentwise; no expected
biproduct comparison or preservation of unrelated kernels is assumed.

Source: derived here.
-/
@[reassoc] theorem finite_kernel_coefficient_interchange
    {n : ℕ} (p : Fin n → (X ⟶ X)) (q : Fin n → (Y ⟶ Y))
    (f : X ⟶ Y) (h : ∀ i, p i ≫ f = f ≫ q i)
    [∀ i, HasKernel (F.map (p i))] [∀ i, HasKernel (F.map (q i))]
    [∀ i, HasKernel (G.map (p i))] [∀ i, HasKernel (G.map (q i))]
    [HasBiproduct (fun i => kernel (F.map (p i)))]
    [HasBiproduct (fun i => kernel (F.map (q i)))]
    [HasBiproduct (fun i => kernel (G.map (p i)))]
    [HasBiproduct (fun i => kernel (G.map (q i)))] :
    biproduct.map (fun i => kernel.map (F.map (p i)) (F.map (q i))
        (F.map f) (F.map f) (by rw [← F.map_comp, h i, F.map_comp])) ≫
        biproduct.map (fun i => kernel.map (F.map (q i)) (G.map (q i))
          (τ.app Y) (τ.app Y) (τ.naturality (q i))) =
      biproduct.map (fun i => kernel.map (F.map (p i)) (G.map (p i))
          (τ.app X) (τ.app X) (τ.naturality (p i))) ≫
        biproduct.map (fun i => kernel.map (G.map (p i)) (G.map (q i))
          (G.map f) (G.map f) (by rw [← G.map_comp, h i, G.map_comp])) := by
  apply biproduct.hom_ext
  intro i
  simp only [Category.assoc, biproduct.map_π, biproduct.map_π_assoc]
  simpa only [Category.assoc] using
    congrArg (fun m => biproduct.π (fun j => kernel (F.map (p j))) i ≫ m)
      (kernel_coefficient_interchange F G τ (p i) (q i) f (h i))

end CategoryTheory.Limits.WeightedKernel
