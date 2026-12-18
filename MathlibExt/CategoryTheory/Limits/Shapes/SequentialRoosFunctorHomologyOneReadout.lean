/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleCokernelHomologyNaturality
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedRoosHomologyOneCokernel
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCokernelComparison

/-!
# Actual first-homology readout of the original Roos additive-functor comparison

The existing native cochain comparison factors through the actual mapped
double. Both original-arrow readers of that intermediate map are the
native product comparison. Generic native double homology naturality
therefore identifies its first-homology map with the raw native
mapped-difference cokernel comparison. The source raw-cokernel supplier
is a separate immutable source prerequisite until properly published.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]

/-- **Actual degree-zero original-arrow reader of the mapped-difference comparison.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix preadditive $C$ with a zero object and countable products, abelian $D$ with countable products,
additive $F:C\to D$ and inverse $A$. Put $D_A=1-\mathrm{shift}_A$ and
$\Phi_{F,A}:F(P_A)\to P_{AF}$. For the actual intermediate native map
$\psi:\operatorname{double}(F(D_A))\to\operatorname{double}(D_{AF})$,
the native source-object reader is $\Phi_{F,A}$.

Source: derived here.
-/
theorem originalRoosMappedDifferenceComparison_read_zero (A : ℕᵒᵖ ⥤ C) :
    doubleReadZero (originalRoosMappedDifferenceComparison F A) =
      SequentialRoos.productComparison F A := by
  rw [doubleReadZero, originalRoosMappedDifferenceComparison_zero]
  simp only [originalRoosTermZero, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **Actual degree-one original-arrow reader of the mapped-difference comparison.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix $C,D,F,A,D_A,\Phi_{F,A},\psi$ as above. The actual target-object reader
of the intermediate native comparison is also $\Phi_{F,A}$, on the original product objects.

Source: derived here.
-/
theorem originalRoosMappedDifferenceComparison_read_one (A : ℕᵒᵖ ⥤ C) :
    doubleReadOne (originalRoosMappedDifferenceComparison F A) =
      SequentialRoos.productComparison F A := by
  rw [doubleReadOne, originalRoosMappedDifferenceComparison_one]
  simp only [originalRoosTermOne, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **Actual native intermediate comparison has the raw mapped-difference cokernel readout.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix $C,D,F,A,D_A,\Phi_{F,A},\psi$ as above.
The native cokernel reader of $\psi$ is exactly
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$,
the actual product-induced raw cokernel comparison.

Source: derived here.
-/
theorem originalRoosMappedDifferenceComparison_read_cokernel (A : ℕᵒᵖ ⥤ C) :
    doubleReadCokernel (originalRoosMappedDifferenceComparison F A) =
      mappedDifferenceCokernelComparison F A := by
  apply (cancel_epi (cokernel.π (F.map (sequentialDifference A)))).1
  rw [doubleReadCokernel_projection, mappedDifferenceCokernelComparison_projection,
    originalRoosMappedDifferenceComparison_read_one]

/-- **Actual native generic-double and original Roos first-homology charts agree.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix $C,D,F,A$ as above. The actual generic chart for $D_{AF}$ is the published
original Roos chart $H^1(\mathcal R_{AF})\cong\operatorname{coker}(D_{AF})$,
with the native double, short-complex reader and cokernel data unchanged.

Source: derived here.
-/
theorem doubleHomologyOneCokernel_originalRoos (A : ℕᵒᵖ ⥤ D) :
    doubleHomologyOneCokernel (sequentialDifference A) = originalRoosHomologyOneCokernel A := by
  apply Iso.ext
  simp only [doubleHomologyOneCokernel, originalRoosHomologyOneCokernel,
    doubleCokernelDiagramIso, originalRoosCokernelDiagramIso, originalRoosComplex,
    originalRoosTermZero, originalRoosTermOne, Iso.trans_hom]

/-- **Actual first-homology map of the original Roos functor comparison is the raw cokernel map.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix $C,D,F,A$ as above. Let
$\zeta_{F,A}:H^1(F_*\mathcal R_A)\cong\operatorname{coker}(F(D_A))$
be the actual mapped-double chart, and $\zeta_{AF}$ the actual original target chart.
Then $H^1(c_{F,A});\zeta_{AF}=\zeta_{F,A};\chi_{F,A}$.
This identifies homology of the mapped complex, not $F(H^1(\mathcal R_A))$.

Source: derived here.
-/
theorem originalRoosFunctorComparison_homology_one_readout (A : ℕᵒᵖ ⥤ C) :
    homologyMap (originalRoosFunctorComparison F A) 1 ≫
        (originalRoosHomologyOneCokernel (A ⋙ F)).hom =
      (mappedRoosHomologyOneCokernel F A).hom ≫ mappedDifferenceCokernelComparison F A := by
  have h := doubleHomologyOneCokernel_naturality (originalRoosMappedDifferenceComparison F A)
  rw [originalRoosMappedDifferenceComparison_read_cokernel,
    doubleHomologyOneCokernel_originalRoos] at h
  have hpost := congrArg
    (fun q => homologyMap (doubleAdditiveFunctorIso F (sequentialDifference A)).hom 1 ≫ q) h
  simpa only [originalRoosFunctorComparison, mappedRoosHomologyOneCokernel,
    homologyMap_comp, homologyMapIso_hom, Iso.trans_hom, Category.assoc] using hpost

end CategoryTheory.Limits
