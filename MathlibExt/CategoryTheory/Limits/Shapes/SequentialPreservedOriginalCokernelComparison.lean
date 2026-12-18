/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCokernelComparison
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Actual original-cokernel functor comparison under its precise preservation hypothesis

An additive functor preserving the single original cokernel diagram has
the native Iso from its image cokernel object to the cokernel of the
mapped difference. Composing with the actual product-induced map gives
a comparison on the image of the original cokernel. Its projection and
coefficient naturality retain the exact source diagram, without assuming
preservation of the original product or an expected comparison Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]

/-- **Actual image-original-cokernel comparison under preservation of its single diagram.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
The only preservation hypothesis is the named original diagram
$\operatorname{parallelPair}(D_A,0)$ under $F$ (and its named selected version).
The resulting $c^1_{F,A}$ has source $F(\operatorname{coker}D_A)$.

Fix inverse $A:\mathbb N^{op}\to C$, additive $F:C\to D$ and countable products in
the two preadditive categories. Write $D_A=1-\mathrm{shift}_A$ and assume the
original and mapped-tower cokernels exist. Suppose $F$ preserves exactly
$\operatorname{parallelPair}(D_A,0)$. The native Iso and actual product comparison give
$c^1_{F,A}:F(\operatorname{coker}D_A)\to\operatorname{coker}D_{AF}$.
Product preservation and invertibility of $c^1_{F,A}$ are not premises.

Source: derived here.
-/
def preservedOriginalCokernelComparison (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (sequentialDifference A)]
    [HasCokernel (sequentialDifference (A ⋙ F))]
    [PreservesColimit (parallelPair (sequentialDifference A) 0) F] :
    F.obj (cokernel (sequentialDifference A)) ⟶ cokernel (sequentialDifference (A ⋙ F)) :=
  (PreservesCokernel.iso F (sequentialDifference A)).hom ≫
    mappedDifferenceCokernelComparison F A

/-- **The precise original-cokernel comparison retains the image quotient map.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
The only preservation hypothesis is the named original diagram
$\operatorname{parallelPair}(D_A,0)$ under $F$ (and its named selected version).
The resulting $c^1_{F,A}$ has source $F(\operatorname{coker}D_A)$.

Fix $C,D,F,A,D_A$ and the displayed preservation hypothesis as above.
With $\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c^1_{F,A}$ the actual comparison,
$F(\pi_{D_A});c^1_{F,A}=\Phi_{F,A};\pi_{D_{AF}}$.
The actual native cokernel Iso supplies the intermediate mapped quotient.

Source: derived here.
-/
@[reassoc]
theorem preservedOriginalCokernelComparison_projection (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (sequentialDifference A)]
    [HasCokernel (sequentialDifference (A ⋙ F))]
    [PreservesColimit (parallelPair (sequentialDifference A) 0) F] :
    F.map (cokernel.π (sequentialDifference A)) ≫ preservedOriginalCokernelComparison F A =
      SequentialRoos.productComparison F A ≫ cokernel.π (sequentialDifference (A ⋙ F)) := by
  rw [preservedOriginalCokernelComparison, ← Category.assoc,
    PreservesCokernel.π_iso_hom, mappedDifferenceCokernelComparison_projection]

/-- **The precise original-cokernel comparison is natural in arbitrary original coefficients.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
The only preservation hypothesis is the named original diagram
$\operatorname{parallelPair}(D_A,0)$ under $F$ (and its named selected version).
The resulting $c^1_{F,A}$ has source $F(\operatorname{coker}D_A)$.

Fix additive $F:C\to D$ and an actual tower coefficient $f:A\to B$.
Assume the four original/mapped-tower cokernels exist and $F$ preserves
exactly the two original cokernel diagrams of $D_A,D_B$. Their native
maps satisfy $F(\operatorname{coker}(f));c^1_{F,B}
=c^1_{F,A};\operatorname{coker}(Ff)$, with arbitrary noninvertible $f$.

Source: derived here.
-/
theorem preservedOriginalCokernelComparison_naturality {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    [HasCokernel (sequentialDifference A)] [HasCokernel (sequentialDifference B)]
    [HasCokernel (sequentialDifference (A ⋙ F))]
    [HasCokernel (sequentialDifference (B ⋙ F))]
    [PreservesColimit (parallelPair (sequentialDifference A) 0) F]
    [PreservesColimit (parallelPair (sequentialDifference B) 0) F] :
    F.map (cokernel.map (sequentialDifference A) (sequentialDifference B)
      (sequentialProductMap f) (sequentialProductMap f)
      (sequentialDifference_naturality f).symm) ≫ preservedOriginalCokernelComparison F B =
    preservedOriginalCokernelComparison F A ≫
      cokernel.map (sequentialDifference (A ⋙ F)) (sequentialDifference (B ⋙ F))
        (sequentialProductMap (Functor.whiskerRight f F))
        (sequentialProductMap (Functor.whiskerRight f F))
        (sequentialDifference_naturality (Functor.whiskerRight f F)).symm := by
  let e := PreservesCokernel.iso F (sequentialDifference A)
  have hπ : F.map (cokernel.π (sequentialDifference A)) =
      cokernel.π (F.map (sequentialDifference A)) ≫ e.inv := by
    have h := congrArg (fun q => q ≫ e.inv)
      (PreservesCokernel.π_iso_hom F (sequentialDifference A))
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h
  letI : Epi (F.map (cokernel.π (sequentialDifference A))) := by
    rw [hπ]
    infer_instance
  apply (cancel_epi (F.map (cokernel.π (sequentialDifference A)))).1
  simp only [Category.assoc, ← F.map_comp_assoc, ← F.map_comp, cokernel.map, cokernel.π_desc,
    cokernel.π_desc_assoc]
  simp only [F.map_comp, Category.assoc, preservedOriginalCokernelComparison_projection,
    preservedOriginalCokernelComparison_projection_assoc]
  have h := congrArg (fun q => q ≫ cokernel.π (sequentialDifference (B ⋙ F)))
    (SequentialRoos.productComparison_naturality F f)
  simpa only [Category.assoc] using h

end CategoryTheory.Limits
