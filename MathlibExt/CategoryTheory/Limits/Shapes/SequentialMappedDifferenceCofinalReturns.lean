/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceBackChoiceCokernels
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalProductReturns

/-!
# Actual two-sided cofinal returns on cokernels of mapped original differences

The two signed finite original product returns imply exact native
cokernel inverse identities after every additive functor. The proof
uses the actual target cokernel projections to kill the mapped
homotopy derivatives. It requires neither preservation of products
nor of cokernels and makes no comparison Iso an input.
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

/-- **Actual source return on the cokernel of the mapped original difference.**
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

Fix additive $F:C\to D$ between preadditive categories with countable products,
with a zero object in $C$, inverse $A$, and monotone cofinal $s$.
Let $t$ be its least upper index and suppose the two mapped differences have cokernels.
For their actual maps $\lambda_{F,s}$ and $\mu_{F,s,t}$,
$\lambda_{F,s};\mu_{F,s,t}=1_{\operatorname{coker}(F(D_A))}$.
The positive finite return derivative is killed by the native target quotient.

Source: derived here.
-/
theorem mappedDifferenceCofinalCokernel_source_return (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    mappedDifferenceCofinalCokernelMap F s hs A ≫
        mappedDifferenceBackCokernelMap F s (leastCofinalIndex s hc) hs
          (leastCofinalIndex_monotone s hc) (leastCofinalIndex_spec s hc) A =
      𝟙 (cokernel (F.map (sequentialDifference A))) := by
  apply (cancel_epi (cokernel.π (F.map (sequentialDifference A)))).1
  simp only [Category.assoc, mappedDifferenceCofinalCokernelMap_projection_assoc,
    mappedDifferenceCofinalCokernelMap_projection,
    mappedDifferenceBackCokernelMap_projection_assoc, mappedDifferenceBackCokernelMap_projection,
      Category.comp_id]
  have hreturn := nativeCofinalSourceReturn_right s hs hc A
  have hpair :
      defectRestriction s hs A ≫ cofinalDefectBack s (leastCofinalIndex s hc) hs
        (leastCofinalIndex_monotone s hc) (leastCofinalIndex_spec s hc) A =
      𝟙 (sequentialProduct A) +
        nativeCofinalSourceReturnHomotopy s hs hc A ≫ sequentialDifference A := by
    rw [hreturn]
    abel
  rw [← Category.assoc, ← F.map_comp, hpair, F.map_add, F.map_id,
    Preadditive.add_comp, Category.id_comp, F.map_comp, Category.assoc,
    cokernel.condition, comp_zero, add_zero]

/-- **Actual selected return on the cokernel of the mapped cofinal difference.**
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

Fix $C,D,F,A,s,t$ and the two mapped cokernels as above.
Then $\mu_{F,s,t};\lambda_{F,s}=1_{\operatorname{coker}(F(D_{s^*A}))}$.
The actual negative selected finite return, including its inverse bonding coefficient,
has a derivative killed by the native selected target quotient.

Source: derived here.
-/
theorem mappedDifferenceCofinalCokernel_selected_return (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    mappedDifferenceBackCokernelMap F s (leastCofinalIndex s hc) hs
        (leastCofinalIndex_monotone s hc) (leastCofinalIndex_spec s hc) A ≫
      mappedDifferenceCofinalCokernelMap F s hs A =
    𝟙 (cokernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))) := by
  apply (cancel_epi (cokernel.π
    (F.map (sequentialDifference (hs.functor.op ⋙ A))))).1
  simp only [Category.assoc, mappedDifferenceBackCokernelMap_projection_assoc,
    mappedDifferenceBackCokernelMap_projection,
    mappedDifferenceCofinalCokernelMap_projection_assoc,
      mappedDifferenceCofinalCokernelMap_projection, Category.comp_id]
  have hreturn := nativeCofinalSelectedReturn_right s hs hc A
  have hpair :
      cofinalDefectBack s (leastCofinalIndex s hc) hs
          (leastCofinalIndex_monotone s hc) (leastCofinalIndex_spec s hc) A ≫
        defectRestriction s hs A =
      𝟙 (sequentialProduct (hs.functor.op ⋙ A)) +
        nativeCofinalSelectedReturnHomotopy s hs hc A ≫
          sequentialDifference (hs.functor.op ⋙ A) := by
    rw [hreturn]
    abel
  rw [← Category.assoc, ← F.map_comp, hpair, F.map_add, F.map_id,
    Preadditive.add_comp, Category.id_comp, F.map_comp, Category.assoc,
    cokernel.condition, comp_zero, add_zero]

/-- **Actual cofinal Iso on raw cokernels of mapped original differences.**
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

Fix $C,D,F,A,s,t$ and the two mapped cokernels as above.
The actual native maps give
$\operatorname{coker}(F(D_A))\cong\operatorname{coker}(F(D_{s^*A}))$.
Its forward map is the original finite-defect restriction under $F$, and its inverse
is the least-upper original back under $F$. Both identities were derived from finite returns.

Source: derived here.
-/
def mappedDifferenceCofinalCokernelIso (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    cokernel (F.map (sequentialDifference A)) ≅
      cokernel (F.map (sequentialDifference (hs.functor.op ⋙ A))) where
  hom := mappedDifferenceCofinalCokernelMap F s hs A
  inv := mappedDifferenceBackCokernelMap F s (leastCofinalIndex s hc) hs
    (leastCofinalIndex_monotone s hc) (leastCofinalIndex_spec s hc) A
  hom_inv_id := mappedDifferenceCofinalCokernel_source_return F s hs hc A
  inv_hom_id := mappedDifferenceCofinalCokernel_selected_return F s hs hc A

/-- **Every actual monotone upper choice is the inverse of the mapped cofinal cokernel Iso.**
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

Fix $C,D,F,A,s$ as above, a monotone $u$ with $n\le s(u(n))$ and the two mapped cokernels.
Then $\mu_{F,s,u}$ equals the actual inverse of the constructed cofinal Iso.
The proof uses the finite original choice homotopy rather than an assumed inverse square.

Source: derived here.
-/
theorem mappedDifferenceCofinalCokernelIso_inv_any (s u : ℕ → ℕ)
    (hs : Monotone s) (hu : Monotone u) (hc : ∀ n, ∃ k, n ≤ s k)
    (hU : ∀ n, n ≤ s (u n)) (A : ℕᵒᵖ ⥤ C)
    [HasCokernel (F.map (sequentialDifference A))]
    [HasCokernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    (mappedDifferenceCofinalCokernelIso F s hs hc A).inv =
      mappedDifferenceBackCokernelMap F s u hs hu hU A :=
  mappedDifferenceBackCokernelMap_choice F s (leastCofinalIndex s hc) u hs
    (leastCofinalIndex_monotone s hc) hu (leastCofinalIndex_spec s hc) hU A

end CategoryTheory.Limits
