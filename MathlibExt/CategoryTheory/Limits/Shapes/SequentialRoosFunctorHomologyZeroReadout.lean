/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceKernelComparison
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedRoosHomologyZeroKernel
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosFunctorHomologyOneReadout
public import MathlibExt.Algebra.Homology.DoubleKernelHomologyNaturality

/-!
# Actual native degree-zero readout of the original Roos functor comparison

The original native functor comparison factors through the actual mapped
double. The generic double kernel reader and constructed kernel homology
chart identify its degree-zero map with the raw native mapped-difference
kernel comparison. The source is homology of the mapped complex,
without asserting preservation of original homology by the functor.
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

/-- **The actual generic double-kernel chart agrees with the original Roos degree-zero chart.**
Local data: $C$ is preadditive with zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive, with independent universes. For inverse $A$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
Write $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$ and $\kappa_{F,A},\chi_{F,A}$
for the actual native cochain and raw kernel/cokernel comparisons.
Target countable products are assumed only where the target original Roos complex is named.

Fix abelian $D$ with countable products and inverse $B:\mathbb N^{op}\to D$.
For $D_B=1-\mathrm{shift}_B$, the constructed native chart
$H^0(\operatorname{double}(D_B))\cong\operatorname{ker}(D_B)$ equals
the actual original Roos chart, retaining the native short-complex data and terms.

Source: derived here.
-/
theorem doubleHomologyZeroKernel_originalRoos (B : ℕᵒᵖ ⥤ D) :
    doubleHomologyZeroKernel (sequentialDifference B) = originalRoosHomologyZeroKernel B := by
  apply Iso.ext
  simp only [doubleHomologyZeroKernel, originalRoosHomologyZeroKernel,
    doubleKernelDiagramIso, originalRoosKernelDiagramIso, originalRoosComplex,
    originalRoosTermZero, originalRoosTermOne, Iso.trans_hom]

/-- **The actual intermediate mapped-difference cochain comparison has the raw kernel reader.**
Local data: $C$ is preadditive with zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive, with independent universes. For inverse $A$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
Write $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$ and $\kappa_{F,A},\chi_{F,A}$
for the actual native cochain and raw kernel/cokernel comparisons.
Target countable products are assumed only where the target original Roos complex is named.

Fix preadditive $C$ with zero object and countable products, abelian $D$ with countable products,
additive $F:C\to D$, inverse $A$, and
$\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$ the actual raw map.
For the actual intermediate native double comparison $\psi$, its kernel reader is $\kappa_{F,A}$.

Source: derived here.
-/
theorem originalRoosMappedDifferenceComparison_read_kernel (A : ℕᵒᵖ ⥤ C) :
    doubleReadKernel (originalRoosMappedDifferenceComparison F A) =
      mappedDifferenceKernelComparison F A := by
  apply (cancel_mono (kernel.ι (sequentialDifference (A ⋙ F)))).1
  rw [doubleReadKernel_inclusion, mappedDifferenceKernelComparison_inclusion,
    originalRoosMappedDifferenceComparison_read_zero]

/-- **Actual degree-zero original Roos functor-comparison homology is the raw kernel map.**
Local data: $C$ is preadditive with zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive, with independent universes. For inverse $A$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
Write $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$ and $\kappa_{F,A},\chi_{F,A}$
for the actual native cochain and raw kernel/cokernel comparisons.
Target countable products are assumed only where the target original Roos complex is named.

Fix $C,D,F,A$ as above. Let
$\zeta^0_{F,A}:H^0(F_*\mathcal R_A)\cong\operatorname{ker}(F(D_A))$
and $\zeta^0_{AF}:H^0(\mathcal R_{AF})\cong\operatorname{ker}(D_{AF})$
be the actual native source and target charts. Then
$H^0(c_{F,A});\zeta^0_{AF}=\zeta^0_{F,A};\kappa_{F,A}$.
No identification with $F(H^0(\mathcal R_A))$ is asserted or assumed.

Source: derived here.
-/
theorem originalRoosFunctorComparison_homology_zero_readout (A : ℕᵒᵖ ⥤ C) :
    homologyMap (originalRoosFunctorComparison F A) 0 ≫
        (originalRoosHomologyZeroKernel (A ⋙ F)).hom =
      (mappedRoosHomologyZeroKernel F A).hom ≫ mappedDifferenceKernelComparison F A := by
  have h := doubleHomologyZeroKernel_naturality (originalRoosMappedDifferenceComparison F A)
  rw [originalRoosMappedDifferenceComparison_read_kernel,
    doubleHomologyZeroKernel_originalRoos] at h
  have hpost := congrArg
    (fun q => homologyMap (doubleAdditiveFunctorIso F (sequentialDifference A)).hom 0 ≫ q) h
  simpa only [originalRoosFunctorComparison, mappedRoosHomologyZeroKernel,
    homologyMap_comp, homologyMapIso_hom, Iso.trans_hom, Category.assoc] using hpost

/-- **Actual degree-zero original Roos comparison Iso criterion.**
Local data: $C$ is preadditive with zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive, with independent universes. For inverse $A$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
Write $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$ and $\kappa_{F,A},\chi_{F,A}$
for the actual native cochain and raw kernel/cokernel comparisons.
Target countable products are assumed only where the target original Roos complex is named.

Fix $C,D,F,A$ as above. The actual map $H^0(c_{F,A})$ is an Iso iff
$\kappa_{F,A}$ is one, through the actual native kernel charts.
The statement is an equivalence criterion, not a premise asserting either outcome.

Source: derived here.
-/
theorem originalRoosFunctorComparison_homology_zero_isIso_iff (A : ℕᵒᵖ ⥤ C) :
    IsIso (homologyMap (originalRoosFunctorComparison F A) 0) ↔
      IsIso (mappedDifferenceKernelComparison F A) := by
  let a := homologyMap (originalRoosFunctorComparison F A) 0
  let κ := mappedDifferenceKernelComparison F A
  let e := mappedRoosHomologyZeroKernel F A
  let e' := originalRoosHomologyZeroKernel (A ⋙ F)
  have h : a ≫ e'.hom = e.hom ≫ κ :=
    originalRoosFunctorComparison_homology_zero_readout F A
  constructor
  · intro ha
    letI : IsIso a := ha
    letI : IsIso (e.hom ≫ κ) := by rw [← h]; infer_instance
    exact IsIso.of_isIso_comp_left e.hom κ
  · intro hκ
    letI : IsIso κ := hκ
    letI : IsIso (a ≫ e'.hom) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_right a e'.hom

end CategoryTheory.Limits
