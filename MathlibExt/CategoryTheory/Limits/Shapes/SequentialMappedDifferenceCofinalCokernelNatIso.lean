/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCokernelFunctor
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCofinalReturns

/-!
# Actual native cofinal natural Isos of mapped original difference cokernels

The pointwise finite-return Isos are natural in arbitrary original
tower coefficients. Their native components induce a natural Iso on the
actual mapped-difference cokernel functor. Its inverse is every monotone
upper back choice, while the original comparison maps give the actual
naturality rectangle with the mapped-tower cokernel functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]
  [∀ A : ℕᵒᵖ ⥤ C, HasCokernel (F.map (sequentialDifference A))]

/-- **Actual mapped-difference cofinal map is natural in every original coefficient.**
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
Each pointwise cokernel family is stated separately; unrelated $D$-tower cokernels are not assumed.

Fix $C,D,F$ as above with pointwise cokernels of $F(D_A)$, monotone $s$ and
an actual $f:A\to B$. Let $K_F(A)=\operatorname{coker}(F(D_A))$ and
$\lambda_{F,s}^A:K_F(A)\to K_F(s^*A)$ be the original finite-defect map under $F$.
Then $K_F(f);\lambda^B=\lambda^A;K_F(s^*f)$, by the actual product-defect coefficient square.

Source: derived here.
-/
theorem mappedDifferenceCofinalCokernel_naturality (s : ℕ → ℕ) (hs : Monotone s)
    {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    (mappedDifferenceCokernelFunctor F).map f ≫ mappedDifferenceCofinalCokernelMap F s hs B =
      mappedDifferenceCofinalCokernelMap F s hs A ≫
        (mappedDifferenceCokernelFunctor F).map (Functor.whiskerLeft hs.functor.op f) := by
  apply (cancel_epi (cokernel.π (F.map (sequentialDifference A)))).1
  simp only [Category.assoc, mappedDifferenceCokernelFunctor_projection_assoc,
    mappedDifferenceCokernelFunctor_projection,
    mappedDifferenceCofinalCokernelMap_projection_assoc,
      mappedDifferenceCofinalCokernelMap_projection]
  have h := congrArg
    (fun q => F.map q ≫ cokernel.π (F.map (sequentialDifference (hs.functor.op ⋙ B))))
    (defectRestriction_naturality s hs f)
  simpa only [F.map_comp, Category.assoc] using h

/-- **Actual cofinal natural Iso of the mapped original difference-cokernel functor.**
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
Each pointwise cokernel family is stated separately; unrelated $D$-tower cokernels are not assumed.

Fix $C,D,F$ with pointwise cokernels as above, monotone cofinal $s$ and its least upper index.
The actual finite-return maps give
$K_F\cong K_F\circ s^*$, with forward component the original mapped finite-defect restriction.
The native inverse component is the original least-upper back and retains actual objects.

Source: derived here.
-/
def mappedDifferenceCofinalCokernelNatIso (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) :
    mappedDifferenceCokernelFunctor F ≅
      ((Functor.whiskeringLeft ℕᵒᵖ ℕᵒᵖ C).obj hs.functor.op) ⋙
        mappedDifferenceCokernelFunctor F :=
  NatIso.ofComponents (fun A => mappedDifferenceCofinalCokernelIso F s hs hc A)
    (by
      intro A B f
      exact mappedDifferenceCofinalCokernel_naturality F s hs f)

/-- **Every monotone upper choice is the actual inverse natural-Iso component.**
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
Each pointwise cokernel family is stated separately; unrelated $D$-tower cokernels are not assumed.

Fix $C,D,F,s$ as above and monotone $u$ with $n\le s(u(n))$.
For every original inverse sequence $A$, the actual inverse component of
$K_F\cong K_F\circ s^*$ is $\mu_{F,s,u}^A$, by the proved finite choice homotopy.
The original product backs themselves need not be equal.

Source: derived here.
-/
theorem mappedDifferenceCofinalCokernelNatIso_inv_any (s u : ℕ → ℕ)
    (hs : Monotone s) (hu : Monotone u) (hc : ∀ n, ∃ k, n ≤ s k)
    (hU : ∀ n, n ≤ s (u n)) (A : ℕᵒᵖ ⥤ C) :
    (mappedDifferenceCofinalCokernelNatIso F s hs hc).inv.app A =
      mappedDifferenceBackCokernelMap F s u hs hu hU A := by
  exact mappedDifferenceCofinalCokernelIso_inv_any F s u hs hu hc hU A

end CategoryTheory.Limits
