/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCofinalReturns

/-!
# Actual cofinal criterion for mapped-difference cokernel comparison Isos

Both vertical maps in the actual finite-defect cokernel exchange square
are constructed cofinal Isos. Consequently invertibility of the horizontal
comparison is independent of the cofinal schedule. This is an equivalence
criterion, not an assertion that the arbitrary additive-functor comparison
is invertible. Its objects remain the raw native cokernels.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [HasZeroObject D] [HasCountableProducts D] (F : C ⥤ D) [F.Additive]

/-- **Actual raw-cokernel comparison Iso criterion under cofinal selection.**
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
A zero object in each source category is assumed exactly where needed for finite return data.

Fix additive $F:C\to D$ between preadditive categories with zero objects and countable products,
inverse $A:\mathbb N^{op}\to C$, and monotone cofinal $s$. Assume the four displayed cokernels.
The actual comparison $\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$
is an Iso iff $\chi_{F,s^*A}$ is one. The actual vertical maps are the two constructed
finite-return cofinal cokernel Isos, without any product-preservation premise.

Source: derived here.
-/
theorem mappedDifferenceCokernelComparison_isIso_cofinal_iff (s : ℕ → ℕ)
    (hs : Monotone s) (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))]
    [HasCokernel (sequentialDifference (A ⋙ F))]
    [HasCokernel (sequentialDifference (hs.functor.op ⋙ A ⋙ F))] :
    IsIso (mappedDifferenceCokernelComparison F A) ↔
      IsIso (mappedDifferenceCokernelComparison F (hs.functor.op ⋙ A)) := by
  let e := mappedDifferenceCofinalCokernelIso F s hs hc A
  let e' := mappedDifferenceCofinalCokernelIso (𝟭 D) s hs hc (A ⋙ F)
  let a := mappedDifferenceCokernelComparison F A
  let b := mappedDifferenceCokernelComparison F (hs.functor.op ⋙ A)
  have h : e.hom ≫ b = a ≫ e'.hom := by
    simpa only [e, e', a, b, mappedDifferenceCofinalCokernelIso,
      mappedDifferenceCofinalCokernelMap, Functor.id_map] using
        mappedDifferenceCofinalCokernel_exchange F s hs A
  constructor
  · intro ha
    letI : IsIso a := ha
    have hcomp : IsIso (e.hom ≫ b) := by
      rw [h]
      infer_instance
    letI : IsIso (e.hom ≫ b) := hcomp
    exact IsIso.of_isIso_comp_left e.hom b
  · intro hb
    letI : IsIso b := hb
    have hcomp : IsIso (a ≫ e'.hom) := by
      rw [← h]
      infer_instance
    letI : IsIso (a ≫ e'.hom) := hcomp
    exact IsIso.of_isIso_comp_right a e'.hom

/-- **Actual raw-cokernel comparison Iso criterion is independent of a cofinal schedule.**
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
A zero object in each source category is assumed exactly where needed for finite return data.

Fix $C,D,F,A$ as above and arbitrary monotone cofinal $r,s$. Assume the mapped original
difference and the two selected mapped differences have cokernels, and also the three
mapped-tower differences. Then $\chi_{F,r^*A}$ is an Iso iff $\chi_{F,s^*A}$ is one,
by comparison through the actual original map $\chi_{F,A}$.

Source: derived here.
-/
theorem mappedDifferenceCokernelComparison_isIso_schedule_iff (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference (hr.functor.op ⋙ A)))]
    [HasCokernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))]
    [HasCokernel (sequentialDifference (A ⋙ F))]
    [HasCokernel (sequentialDifference (hr.functor.op ⋙ A ⋙ F))]
    [HasCokernel (sequentialDifference (hs.functor.op ⋙ A ⋙ F))] :
    IsIso (mappedDifferenceCokernelComparison F (hr.functor.op ⋙ A)) ↔
      IsIso (mappedDifferenceCokernelComparison F (hs.functor.op ⋙ A)) :=
  (mappedDifferenceCokernelComparison_isIso_cofinal_iff F r hr hcr A).symm.trans
    (mappedDifferenceCokernelComparison_isIso_cofinal_iff F s hs hcs A)

end CategoryTheory.Limits
