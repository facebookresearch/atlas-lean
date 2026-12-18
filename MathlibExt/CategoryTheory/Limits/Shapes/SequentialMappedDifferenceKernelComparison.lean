/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosProductComparison

/-!
# Actual native kernel comparison of the mapped original difference

The actual product comparison induces a native map from the kernel of
the mapped original difference to the original kernel of the mapped
tower. Its characteristic inclusion and coefficient naturality use
the original difference square. No preservation of products, kernels
or exact sequences is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]

/-- **Actual native comparison of original mapped-difference kernels.**
Local data: $C,D$ are preadditive with countable products and independent universes,
$F:C\to D$ is additive, and $A,B:\mathbb N^{op}\to C$ are the named inverse sequences.
Write $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$, $AF=F\circ A$ and
$\Phi_{F,A}:F(P_A)\to P_{AF}$ for the actual product comparison.
The raw kernel map is $\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$.

Fix additive $F:C\to D$ between preadditive categories with countable products and
independent universes, inverse $A$, and write $D_A=1-\mathrm{shift}_A$,
$\Phi_{F,A}:F(P_A)\to P_{AF}$. Assume only the two displayed kernels exist.
The native original square gives
$\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$.

Source: derived here.
-/
def mappedDifferenceKernelComparison (A : ℕᵒᵖ ⥤ C)
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (sequentialDifference (A ⋙ F))] :
    kernel (F.map (sequentialDifference A)) ⟶ kernel (sequentialDifference (A ⋙ F)) :=
  kernel.map (F.map (sequentialDifference A)) (sequentialDifference (A ⋙ F))
    (SequentialRoos.productComparison F A) (SequentialRoos.productComparison F A)
    (SequentialRoos.productComparison_difference F A)

/-- **The actual mapped-difference kernel comparison retains the original inclusion.**
Local data: $C,D$ are preadditive with countable products and independent universes,
$F:C\to D$ is additive, and $A,B:\mathbb N^{op}\to C$ are the named inverse sequences.
Write $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$, $AF=F\circ A$ and
$\Phi_{F,A}:F(P_A)\to P_{AF}$ for the actual product comparison.
The raw kernel map is $\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$.

Fix $C,D,F,A,D_A,\Phi_{F,A}$ and the two kernels as above.
The actual native map satisfies
$\kappa_{F,A};\iota_{D_{AF}}=\iota_{F(D_A)};\Phi_{F,A}$.

Source: derived here.
-/
@[reassoc]
theorem mappedDifferenceKernelComparison_inclusion (A : ℕᵒᵖ ⥤ C)
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (sequentialDifference (A ⋙ F))] :
    mappedDifferenceKernelComparison F A ≫ kernel.ι (sequentialDifference (A ⋙ F)) =
      kernel.ι (F.map (sequentialDifference A)) ≫ SequentialRoos.productComparison F A := by
  simp only [mappedDifferenceKernelComparison, kernel.map, kernel.lift_ι]

/-- **The actual native mapped-difference kernel comparison is natural in original coefficients.**
Local data: $C,D$ are preadditive with countable products and independent universes,
$F:C\to D$ is additive, and $A,B:\mathbb N^{op}\to C$ are the named inverse sequences.
Write $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$, $AF=F\circ A$ and
$\Phi_{F,A}:F(P_A)\to P_{AF}$ for the actual product comparison.
The raw kernel map is $\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$.

Fix $C,D,F$ as above, original coefficient $f:A\to B$ and the four displayed kernels.
The native kernel map of $F(P(f))$ followed by $\kappa_{F,B}$ equals
$\kappa_{F,A}$ followed by the original kernel map for the actual coefficient $Ff$.
No kernel preservation or invertible coefficient premise is used.

Source: derived here.
-/
theorem mappedDifferenceKernelComparison_naturality {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (F.map (sequentialDifference B))]
    [HasKernel (sequentialDifference (A ⋙ F))]
    [HasKernel (sequentialDifference (B ⋙ F))] :
    kernel.map (F.map (sequentialDifference A)) (F.map (sequentialDifference B))
        (F.map (sequentialProductMap f)) (F.map (sequentialProductMap f))
        (by simpa only [← F.map_comp] using
          F.congr_map (sequentialDifference_naturality f).symm) ≫
      mappedDifferenceKernelComparison F B =
    mappedDifferenceKernelComparison F A ≫
      kernel.map (sequentialDifference (A ⋙ F)) (sequentialDifference (B ⋙ F))
        (sequentialProductMap (Functor.whiskerRight f F))
        (sequentialProductMap (Functor.whiskerRight f F))
        (sequentialDifference_naturality (Functor.whiskerRight f F)).symm := by
  apply (cancel_mono (kernel.ι (sequentialDifference (B ⋙ F)))).1
  simp only [Category.assoc, mappedDifferenceKernelComparison_inclusion,
    kernel.map, kernel.lift_ι_assoc, kernel.lift_ι]
  have h := congrArg (fun q => kernel.ι (F.map (sequentialDifference A)) ≫ q)
    (SequentialRoos.productComparison_naturality F f)
  simpa only [Category.assoc] using h

end CategoryTheory.Limits
