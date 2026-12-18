/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCokernelComparison
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceAdditiveComparison

/-!
# Actual cofinal exchange on cokernels of mapped original differences

The original restriction and finite-defect maps induce a native map
between the cokernels of their images under an arbitrary additive functor.
The two original product-comparison maps then give an actual cokernel
exchange square. No original or mapped product preservation is needed.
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

/-- **Actual restriction on cokernels of the mapped original finite differences.**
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

Fix $A:\mathbb N^{op}\to C$ and additive $F:C\to D$ between preadditive categories
with countable products, and a monotone $s:\mathbb N\to\mathbb N$.
The original maps $R_s,Q_s:P_A\to P_{s^*A}$ satisfy $D_AQ_s=R_sD_{s^*A}$.
When the two mapped differences have cokernels, their images induce the actual
native map $\lambda_{F,s}:\operatorname{coker}(F(D_A))\to
\operatorname{coker}(F(D_{s^*A}))$.

Source: derived here.
-/
def mappedDifferenceCofinalCokernelMap (s : ℕ → ℕ) (hs : Monotone s)
    (A : ℕᵒᵖ ⥤ C) [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    cokernel (F.map (sequentialDifference A)) ⟶
      cokernel (F.map (sequentialDifference (hs.functor.op ⋙ A))) :=
  cokernel.map (F.map (sequentialDifference A))
    (F.map (sequentialDifference (hs.functor.op ⋙ A)))
    (F.map (productRestriction hs.functor.op A)) (F.map (defectRestriction s hs A))
      (by
        simpa only [← F.map_comp] using
          F.congr_map (difference_defectRestriction s hs A))

/-- **The actual mapped-difference restriction retains its native cokernel projection.**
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

Fix $C,D,F,A,s,R_s,Q_s$ and the two mapped cokernels as above.
Then $\pi_{F(D_A)};\lambda_{F,s}=F(Q_s);\pi_{F(D_{s^*A})}$,
with the original finite-defect rather than the raw product restriction in the readout.

Source: derived here.
-/
@[reassoc]
theorem mappedDifferenceCofinalCokernelMap_projection (s : ℕ → ℕ) (hs : Monotone s)
    (A : ℕᵒᵖ ⥤ C) [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    cokernel.π (F.map (sequentialDifference A)) ≫
        mappedDifferenceCofinalCokernelMap F s hs A =
      F.map (defectRestriction s hs A) ≫
        cokernel.π (F.map (sequentialDifference (hs.functor.op ⋙ A))) := by
  simp only [mappedDifferenceCofinalCokernelMap, cokernel.map, cokernel.π_desc]

/-- **Actual additive-functor cofinal exchange on mapped-difference cokernels.**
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

Fix $C,D,F,A,s$ as above and assume the original mapped differences and the
two mapped-tower differences have cokernels. Write $\chi_{F,A}$ for the native
product-induced comparison and $\lambda_s^{AF}$ for the original finite-defect
map on the raw cokernels of the mapped tower. Then
$\lambda_{F,s};\chi_{F,s^*A}=\chi_{F,A};\lambda_s^{AF}$.
The actual square requires only existence of its four displayed cokernels.

Source: derived here.
-/
theorem mappedDifferenceCofinalCokernel_exchange (s : ℕ → ℕ) (hs : Monotone s)
    (A : ℕᵒᵖ ⥤ C) [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))]
    [HasCokernel (sequentialDifference (A ⋙ F))]
    [HasCokernel (sequentialDifference (hs.functor.op ⋙ A ⋙ F))] :
    mappedDifferenceCofinalCokernelMap F s hs A ≫
        mappedDifferenceCokernelComparison F (hs.functor.op ⋙ A) =
      mappedDifferenceCokernelComparison F A ≫
        cokernel.map (sequentialDifference (A ⋙ F))
          (sequentialDifference (hs.functor.op ⋙ A ⋙ F))
          (productRestriction hs.functor.op (A ⋙ F)) (defectRestriction s hs (A ⋙ F))
          (difference_defectRestriction s hs (A ⋙ F)) := by
  apply (cancel_epi (cokernel.π (F.map (sequentialDifference A)))).1
  simp only [Category.assoc, mappedDifferenceCofinalCokernelMap_projection_assoc,
    mappedDifferenceCofinalCokernelMap_projection,
    mappedDifferenceCokernelComparison_projection_assoc,
      mappedDifferenceCokernelComparison_projection, cokernel.map, cokernel.π_desc]
  have h := congrArg
    (fun q => q ≫ cokernel.π (sequentialDifference (hs.functor.op ⋙ A ⋙ F)))
    (piComparison_defectRestriction F s hs A)
  simpa only [Category.assoc, SequentialRoos.productComparison] using h

end CategoryTheory.Limits
