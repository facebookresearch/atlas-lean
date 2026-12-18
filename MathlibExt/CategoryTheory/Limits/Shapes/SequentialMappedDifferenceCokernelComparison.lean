/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosProductComparison

/-!
# Actual mapped-difference cokernel comparison for arbitrary additive functors

The actual product comparison induces a native map from the cokernel of
the mapped original difference to the original difference cokernel of the
mapped tower. This direction needs no cokernel or product preservation.
Its native projection characteristic, coefficient naturality and arbitrary
coefficient-functor transformations retain the original difference.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]

/-- **Actual cokernel comparison from the mapped original difference.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.

Fix inverse $A:\mathbb N^{op}\to C$ and additive $F:C\to D$ between preadditive
categories with countable products. Write $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$AF=F\circ A$ and $\Phi_{F,A}:F(P_A)\to P_{AF}$ for the actual native comparison.
Assume only the two displayed cokernels exist. The actual map
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$
is induced by $\Phi_{F,A}$ on both product terms.

Source: derived here.
-/
def mappedDifferenceCokernelComparison (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (sequentialDifference (A ⋙ F))] :
    cokernel (F.map (sequentialDifference A)) ⟶ cokernel (sequentialDifference (A ⋙ F)) :=
  cokernel.map (F.map (sequentialDifference A)) (sequentialDifference (A ⋙ F))
    (SequentialRoos.productComparison F A) (SequentialRoos.productComparison F A)
      (SequentialRoos.productComparison_difference F A)

/-- **The actual mapped-difference comparison retains the cokernel projection.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.

Fix $C,D,F,A,P_A,D_A,AF,\Phi_{F,A}$ and the two cokernels as above.
For $\chi_{F,A}$ the actual native map, its characteristic is
$\pi_{F(D_A)};\chi_{F,A}=\Phi_{F,A};\pi_{D_{AF}}$.
No inverse cokernel comparison is assumed or chosen.

Source: derived here.
-/
@[reassoc]
theorem mappedDifferenceCokernelComparison_projection (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (sequentialDifference (A ⋙ F))] :
    cokernel.π (F.map (sequentialDifference A)) ≫ mappedDifferenceCokernelComparison F A =
      SequentialRoos.productComparison F A ≫ cokernel.π (sequentialDifference (A ⋙ F)) := by
  simp only [mappedDifferenceCokernelComparison, cokernel.map, cokernel.π_desc]

/-- **The actual mapped-difference cokernel comparison is natural in original coefficients.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.

Fix additive $F:C\to D$ and an actual tower coefficient $f:A\to B$ as above.
Assume the mapped original differences and mapped-tower differences have cokernels.
The native map on $\operatorname{coker}(F(D))$, followed by $\chi_{F,B}$, equals
$\chi_{F,A}$ followed by the original difference-cokernel map for $Ff$.

Source: derived here.
-/
theorem mappedDifferenceCokernelComparison_naturality {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference B))]
    [HasCokernel (sequentialDifference (A ⋙ F))]
    [HasCokernel (sequentialDifference (B ⋙ F))] :
    cokernel.map (F.map (sequentialDifference A)) (F.map (sequentialDifference B))
        (F.map (sequentialProductMap f)) (F.map (sequentialProductMap f))
        (by
          simpa only [← F.map_comp] using
            F.congr_map (sequentialDifference_naturality f).symm) ≫
      mappedDifferenceCokernelComparison F B =
    mappedDifferenceCokernelComparison F A ≫
      cokernel.map (sequentialDifference (A ⋙ F)) (sequentialDifference (B ⋙ F))
        (sequentialProductMap (Functor.whiskerRight f F))
        (sequentialProductMap (Functor.whiskerRight f F))
          (sequentialDifference_naturality (Functor.whiskerRight f F)).symm := by
  apply (cancel_epi (cokernel.π (F.map (sequentialDifference A)))).1
  simp only [cokernel.map, cokernel.π_desc_assoc, Category.assoc,
    mappedDifferenceCokernelComparison_projection_assoc,
      mappedDifferenceCokernelComparison_projection, cokernel.π_desc]
  have h := congrArg (fun q => q ≫ cokernel.π (sequentialDifference (B ⋙ F)))
    (SequentialRoos.productComparison_naturality F f)
  simpa only [Category.assoc] using h

/-- **Arbitrary coefficient-functor transformations retain the actual difference-cokernel map.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.

Fix preadditive $C,D$ with countable products, additive $F,G:C\to D$ and arbitrary
$\theta:F\to G$. Let $A:\mathbb N^{op}\to C$ and assume the four displayed cokernels.
The actual native cokernel map induced by $\theta_{P_A}$ followed by $\chi_{G,A}$
equals $\chi_{F,A}$ followed by the original map of the actual coefficient $A\theta$.
Invertibility of $\theta$ and preservation of cokernels are not hypotheses.

Source: derived here.
-/
theorem mappedDifferenceCokernelComparison_transformation {G : C ⥤ D} [G.Additive]
    (θ : F ⟶ G) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (G.map (sequentialDifference A))]
    [HasCokernel (sequentialDifference (A ⋙ F))]
    [HasCokernel (sequentialDifference (A ⋙ G))] :
    cokernel.map (F.map (sequentialDifference A)) (G.map (sequentialDifference A))
        (θ.app (sequentialProduct A)) (θ.app (sequentialProduct A))
        (θ.naturality (sequentialDifference A)) ≫
      mappedDifferenceCokernelComparison G A =
    mappedDifferenceCokernelComparison F A ≫
      cokernel.map (sequentialDifference (A ⋙ F)) (sequentialDifference (A ⋙ G))
        (sequentialProductMap (Functor.whiskerLeft A θ))
        (sequentialProductMap (Functor.whiskerLeft A θ))
          (sequentialDifference_naturality (Functor.whiskerLeft A θ)).symm := by
  apply (cancel_epi (cokernel.π (F.map (sequentialDifference A)))).1
  simp only [cokernel.map, cokernel.π_desc_assoc, Category.assoc,
    mappedDifferenceCokernelComparison_projection_assoc,
      mappedDifferenceCokernelComparison_projection, cokernel.π_desc]
  have h := congrArg (fun q => q ≫ cokernel.π (sequentialDifference (A ⋙ G)))
    (SequentialRoos.productComparison_transformation θ A)
  simpa only [Category.assoc] using h

end CategoryTheory.Limits
