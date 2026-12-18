/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCokernelComparison

/-!
# Actual composition of additive-functor comparisons on mapped-difference cokernels

For two additive functors, the first original product comparison under
the second functor induces a native intermediate cokernel map. The
composite with the second comparison equals the actual comparison for
the composed functor. This uses the already public product composition
law and native cokernel projections, with explicit intermediate objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD uE vE

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [HasCountableProducts E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- **Actual intermediate cokernel map for two additive functor comparisons.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
Also fix preadditive $E$ with countable products and additive $G:D\to E$;
the intermediate raw cokernel map uses $G(\Phi_{F,A})$ on both terms.

Fix inverse $A:\mathbb N^{op}\to C$ and additive $F:C\to D$, $G:D\to E$
between preadditive categories with countable products and independent universes.
Write $D_A=1-\mathrm{shift}_A$ and $\Phi_{F,A}:F(P_A)\to P_{AF}$.
When the two displayed cokernels exist, $G(\Phi_{F,A})$ on both product terms induces
$\chi_{G\Phi}:\operatorname{coker}(GF(D_A))\to\operatorname{coker}(G(D_{AF}))$.

Source: derived here.
-/
def mappedDifferenceIntermediateCokernelMap (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (G.map (F.map (sequentialDifference A)))]
    [HasCokernel (G.map (sequentialDifference (A ⋙ F)))] :
    cokernel (G.map (F.map (sequentialDifference A))) ⟶
      cokernel (G.map (sequentialDifference (A ⋙ F))) :=
  cokernel.map (G.map (F.map (sequentialDifference A)))
    (G.map (sequentialDifference (A ⋙ F)))
    (G.map (SequentialRoos.productComparison F A))
    (G.map (SequentialRoos.productComparison F A))
    (by simpa only [← G.map_comp] using
      G.congr_map (SequentialRoos.productComparison_difference F A))

/-- **The actual intermediate comparison has its image-product quotient characteristic.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
Also fix preadditive $E$ with countable products and additive $G:D\to E$;
the intermediate raw cokernel map uses $G(\Phi_{F,A})$ on both terms.

Fix $C,D,E,F,G,A,D_A,\Phi_{F,A}$ and the two displayed cokernels as above.
Then $\pi_{GF(D_A)};\chi_{G\Phi}=G(\Phi_{F,A});\pi_{G(D_{AF})}$.
All objects are the actual native cokernels of their displayed morphisms.

Source: derived here.
-/
@[reassoc]
theorem mappedDifferenceIntermediateCokernelMap_projection (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (G.map (F.map (sequentialDifference A)))]
    [HasCokernel (G.map (sequentialDifference (A ⋙ F)))] :
    cokernel.π (G.map (F.map (sequentialDifference A))) ≫
        mappedDifferenceIntermediateCokernelMap F G A =
      G.map (SequentialRoos.productComparison F A) ≫
        cokernel.π (G.map (sequentialDifference (A ⋙ F))) := by
  simp only [mappedDifferenceIntermediateCokernelMap, cokernel.map, cokernel.π_desc]

/-- **Actual mapped-difference comparisons compose for arbitrary additive functors.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
Also fix preadditive $E$ with countable products and additive $G:D\to E$;
the intermediate raw cokernel map uses $G(\Phi_{F,A})$ on both terms.

Fix $C,D,E,F,G,A$ as above and assume the three displayed cokernels exist.
The actual intermediate comparison followed by $\chi_{G,AF}$ equals $\chi_{F;G,A}$.
The original product comparison composition, rather than preservation of products
or an expected Iso, gives this native cokernel equality.

Source: derived here.
-/
theorem mappedDifferenceCokernelComparison_functor_comp (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (G.map (F.map (sequentialDifference A)))]
    [HasCokernel (G.map (sequentialDifference (A ⋙ F)))]
    [HasCokernel (sequentialDifference (A ⋙ F ⋙ G))] :
    mappedDifferenceIntermediateCokernelMap F G A ≫
        mappedDifferenceCokernelComparison G (A ⋙ F) =
      mappedDifferenceCokernelComparison (F ⋙ G) A := by
  apply (cancel_epi (cokernel.π (G.map (F.map (sequentialDifference A))))).1
  simp only [Category.assoc, mappedDifferenceIntermediateCokernelMap_projection_assoc,
    mappedDifferenceIntermediateCokernelMap_projection,
    mappedDifferenceCokernelComparison_projection_assoc,
      mappedDifferenceCokernelComparison_projection]
  have h := congrArg (fun q => q ≫ cokernel.π (sequentialDifference (A ⋙ F ⋙ G)))
    (SequentialRoos.productComparison_comp (H := F) G A)
  simpa only [Category.assoc] using h.symm

/-- **The actual identity-functor mapped-difference cokernel comparison is identity.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
Also fix preadditive $E$ with countable products and additive $G:D\to E$;
the intermediate raw cokernel map uses $G(\Phi_{F,A})$ on both terms.

Fix inverse $A:\mathbb N^{op}\to C$ with a cokernel for its original difference.
The actual native map $\chi_{1,A}$ is the identity on $\operatorname{coker}(D_A)$,
using the existing product comparison identity and the cokernel projection.

Source: derived here.
-/
theorem mappedDifferenceCokernelComparison_functor_id (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (sequentialDifference A)] :
    mappedDifferenceCokernelComparison (𝟭 C) A = 𝟙 (cokernel (sequentialDifference A)) := by
  apply (cancel_epi (cokernel.π (sequentialDifference A))).1
  rw [mappedDifferenceCokernelComparison_projection, SequentialRoos.productComparison_id]
  simp only [Category.id_comp, Category.comp_id]

end CategoryTheory.Limits
