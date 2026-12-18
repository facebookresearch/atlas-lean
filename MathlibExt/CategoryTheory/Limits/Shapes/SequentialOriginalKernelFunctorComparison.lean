/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceKernelComparison

/-!
# Actual functor comparison on original sequential-difference kernels

The native kernelComparison has the correct forward direction for an
arbitrary zero-preserving functor. Composing it with the actual raw
mapped-difference kernel map gives a comparison from the image of the
original kernel to the kernel of the mapped tower. Its inclusion and
coefficient laws assume no kernel or product preservation and do not
identify the source with mapped-complex homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]

/-- **Actual comparison from the image of the original difference kernel.**
Local data: $C,D$ are preadditive with countable products and independent universes,
$F:C\to D$ is additive, and $A,B:\mathbb N^{op}\to C$ are the named inverse sequences.
Write $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$, $AF=F\circ A$ and
$\Phi_{F,A}:F(P_A)\to P_{AF}$ for the actual product comparison.
The raw kernel map is $\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$.
The source of $c^0_{F,A}$ is $F(\operatorname{ker}D_A)$; its native kernelComparison is used
without identifying it with homology of the mapped complex or assuming kernel preservation.

Fix additive $F:C\to D$ between preadditive categories with countable products,
inverse $A$, and $D_A=1-\mathrm{shift}_A$. Assume the original, mapped original,
and mapped-tower difference kernels exist. The actual native maps give
$c^0_{F,A}:F(\operatorname{ker}D_A)\to\operatorname{ker}D_{AF}$
by native kernelComparison followed by the raw mapped-difference comparison.
No preservation of kernels or products is assumed.

Source: derived here.
-/
def originalKernelFunctorComparison (A : ℕᵒᵖ ⥤ C)
    [HasKernel (sequentialDifference A)]
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (sequentialDifference (A ⋙ F))] :
    F.obj (kernel (sequentialDifference A)) ⟶ kernel (sequentialDifference (A ⋙ F)) :=
  kernelComparison (sequentialDifference A) F ≫ mappedDifferenceKernelComparison F A

/-- **The actual original-kernel comparison retains its image inclusion.**
Local data: $C,D$ are preadditive with countable products and independent universes,
$F:C\to D$ is additive, and $A,B:\mathbb N^{op}\to C$ are the named inverse sequences.
Write $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$, $AF=F\circ A$ and
$\Phi_{F,A}:F(P_A)\to P_{AF}$ for the actual product comparison.
The raw kernel map is $\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$.
The source of $c^0_{F,A}$ is $F(\operatorname{ker}D_A)$; its native kernelComparison is used
without identifying it with homology of the mapped complex or assuming kernel preservation.

Fix $C,D,F,A,D_A$ and the three actual kernels as above.
With $\Phi_{F,A}:F(P_A)\to P_{AF}$, the native map satisfies
$c^0_{F,A};\iota_{D_{AF}}=F(\iota_{D_A});\Phi_{F,A}$.

Source: derived here.
-/
@[reassoc]
theorem originalKernelFunctorComparison_inclusion (A : ℕᵒᵖ ⥤ C)
    [HasKernel (sequentialDifference A)]
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (sequentialDifference (A ⋙ F))] :
    originalKernelFunctorComparison F A ≫ kernel.ι (sequentialDifference (A ⋙ F)) =
      F.map (kernel.ι (sequentialDifference A)) ≫ SequentialRoos.productComparison F A := by
  rw [originalKernelFunctorComparison, Category.assoc,
    mappedDifferenceKernelComparison_inclusion, ← Category.assoc, kernelComparison_comp_ι]

/-- **The actual original-kernel comparison is natural in original coefficients.**
Local data: $C,D$ are preadditive with countable products and independent universes,
$F:C\to D$ is additive, and $A,B:\mathbb N^{op}\to C$ are the named inverse sequences.
Write $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$, $AF=F\circ A$ and
$\Phi_{F,A}:F(P_A)\to P_{AF}$ for the actual product comparison.
The raw kernel map is $\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$.
The source of $c^0_{F,A}$ is $F(\operatorname{ker}D_A)$; its native kernelComparison is used
without identifying it with homology of the mapped complex or assuming kernel preservation.

Fix $C,D,F$ as above and $f:A\to B$, with the six actual original/mapped difference kernels.
The original native kernel map under $F$ followed by $c^0_{F,B}$ equals
$c^0_{F,A}$ followed by the original native kernel map of the actual coefficient $Ff$.
No coefficient or kernel-comparison Iso is assumed.

Source: derived here.
-/
theorem originalKernelFunctorComparison_naturality {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    [HasKernel (sequentialDifference A)] [HasKernel (sequentialDifference B)]
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (F.map (sequentialDifference B))]
    [HasKernel (sequentialDifference (A ⋙ F))]
    [HasKernel (sequentialDifference (B ⋙ F))] :
    F.map (kernel.map (sequentialDifference A) (sequentialDifference B)
        (sequentialProductMap f) (sequentialProductMap f)
        (sequentialDifference_naturality f).symm) ≫ originalKernelFunctorComparison F B =
      originalKernelFunctorComparison F A ≫
        kernel.map (sequentialDifference (A ⋙ F)) (sequentialDifference (B ⋙ F))
          (sequentialProductMap (Functor.whiskerRight f F))
          (sequentialProductMap (Functor.whiskerRight f F))
          (sequentialDifference_naturality (Functor.whiskerRight f F)).symm := by
  apply (cancel_mono (kernel.ι (sequentialDifference (B ⋙ F)))).1
  simp only [Category.assoc, originalKernelFunctorComparison_inclusion, kernel.map,
    kernel.lift_ι, kernel.lift_ι_assoc, ← F.map_comp_assoc, ← F.map_comp]
  have h := congrArg (fun q => F.map (kernel.ι (sequentialDifference A)) ≫ q)
    (SequentialRoos.productComparison_naturality F f)
  simpa only [F.map_comp, Category.assoc] using h

end CategoryTheory.Limits
