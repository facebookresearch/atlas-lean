/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPreservedOriginalCokernelComparison
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCofinalExchange

/-!
# Actual cofinal exchange for images of the precisely preserved original cokernels

The native image-cokernel comparison under preservation of the original
single cokernel diagrams retains the actual finite-defect cofinal map.
The image of the source quotient is epic because the native cokernel
comparison is an Iso, not because additive functors preserve all epis.
This gives the actual square on the original image cokernel objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]

/-- **Actual image of the original quotient is epic under its single cokernel preservation.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
For monotone $s$, put $s^*A=A\circ s^{op}$; $R_s,Q_s:P_A\to P_{s^*A}$ are the
original product/finite-defect maps. Their images give $\lambda_{F,s}$ on raw mapped cokernels.
A monotone upper $t$ satisfies $n\le s(t(n))$ and gives the original back $\mu_{F,s,t}$.
Cofinality means $\forall n\,\exists k,\ n\le s(k)$; its least upper index is denoted by $t$.
The only preservation hypothesis is the named original diagram
$\operatorname{parallelPair}(D_A,0)$ under $F$ (and its named selected version).
The resulting $c^1_{F,A}$ has source $F(\operatorname{coker}D_A)$.

Fix additive $F:C\to D$ between preadditive categories with countable products and inverse $A$.
Assume the original cokernel of $D_A=1-\mathrm{shift}_A$ exists and $F$ preserves
$\operatorname{parallelPair}(D_A,0)$. Then $F(\pi_{D_A})$ is epic by its native
factorization as the mapped cokernel projection followed by the native cokernel comparison Iso.
No preservation of arbitrary epimorphisms is assumed.

Source: derived here.
-/
theorem preservedOriginalDifferenceQuotient_epi (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (sequentialDifference A)]
    [PreservesColimit (parallelPair (sequentialDifference A) 0) F] :
    Epi (F.map (cokernel.π (sequentialDifference A))) := by
  let e := PreservesCokernel.iso F (sequentialDifference A)
  have hπ : F.map (cokernel.π (sequentialDifference A)) =
      cokernel.π (F.map (sequentialDifference A)) ≫ e.inv := by
    have h := congrArg (fun q => q ≫ e.inv)
      (PreservesCokernel.π_iso_hom F (sequentialDifference A))
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h
  rw [hπ]
  infer_instance

/-- **Actual image-original-cokernel comparison retains the finite cofinal map.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
For monotone $s$, put $s^*A=A\circ s^{op}$; $R_s,Q_s:P_A\to P_{s^*A}$ are the
original product/finite-defect maps. Their images give $\lambda_{F,s}$ on raw mapped cokernels.
A monotone upper $t$ satisfies $n\le s(t(n))$ and gives the original back $\mu_{F,s,t}$.
Cofinality means $\forall n\,\exists k,\ n\le s(k)$; its least upper index is denoted by $t$.
The only preservation hypothesis is the named original diagram
$\operatorname{parallelPair}(D_A,0)$ under $F$ (and its named selected version).
The resulting $c^1_{F,A}$ has source $F(\operatorname{coker}D_A)$.

Fix $C,D,F,A$ as above and monotone $s$. Assume the original and mapped-tower
differences of $A,s^*A$ have cokernels and $F$ preserves the two original single cokernel diagrams.
Write $\lambda_s$ for the native raw cokernel map with original product/finite-defect components
$R_s,Q_s$, and $c^1_{F,A}:F(\operatorname{coker}D_A)\to\operatorname{coker}D_{AF}$.
Then $F(\lambda_s^A);c^1_{F,s^*A}=c^1_{F,A};\lambda_s^{AF}$.
The actual source is the image of the original cokernel, not an assumed identification.

Source: derived here.
-/
theorem preservedOriginalCokernelComparison_cofinal_exchange (s : ℕ → ℕ)
    (hs : Monotone s) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (sequentialDifference A)]
    [HasCokernel (sequentialDifference (hs.functor.op ⋙ A))]
    [HasCokernel (sequentialDifference (A ⋙ F))]
    [HasCokernel (sequentialDifference (hs.functor.op ⋙ A ⋙ F))]
    [PreservesColimit (parallelPair (sequentialDifference A) 0) F]
    [PreservesColimit (parallelPair (sequentialDifference (hs.functor.op ⋙ A)) 0) F] :
    F.map (cokernel.map (sequentialDifference A)
        (sequentialDifference (hs.functor.op ⋙ A))
        (productRestriction hs.functor.op A) (defectRestriction s hs A)
        (difference_defectRestriction s hs A)) ≫
      preservedOriginalCokernelComparison F (hs.functor.op ⋙ A) =
    preservedOriginalCokernelComparison F A ≫
      cokernel.map (sequentialDifference (A ⋙ F))
        (sequentialDifference (hs.functor.op ⋙ A ⋙ F))
        (productRestriction hs.functor.op (A ⋙ F)) (defectRestriction s hs (A ⋙ F))
        (difference_defectRestriction s hs (A ⋙ F)) := by
  letI := preservedOriginalDifferenceQuotient_epi F A
  apply (cancel_epi (F.map (cokernel.π (sequentialDifference A)))).1
  simp only [Category.assoc, ← F.map_comp_assoc, ← F.map_comp, cokernel.map, cokernel.π_desc,
    cokernel.π_desc_assoc]
  simp only [F.map_comp, Category.assoc, preservedOriginalCokernelComparison_projection,
    preservedOriginalCokernelComparison_projection_assoc]
  have h := congrArg
    (fun q => q ≫ cokernel.π (sequentialDifference (hs.functor.op ⋙ A ⋙ F)))
    (piComparison_defectRestriction F s hs A)
  simpa only [Category.assoc, SequentialRoos.productComparison] using h

end CategoryTheory.Limits
