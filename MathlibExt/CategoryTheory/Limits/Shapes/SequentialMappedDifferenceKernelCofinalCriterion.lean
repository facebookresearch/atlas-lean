/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCofinalKernelReturns
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceAdditiveComparison

/-!
# Actual cofinal exchange and Iso criterion for mapped-difference kernel comparisons

The original product-restriction comparison gives a native square on
the actual kernels of mapped differences. Both vertical maps are
constructed finite-return cofinal Isos, so invertibility of the raw
horizontal kernel comparison is invariant under cofinal selection.
Neither horizontal Iso is assumed or asserted without the criterion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [HasZeroObject D] [HasCountableProducts D] (F : C ⥤ D) [F.Additive]

/-- **Actual native cofinal exchange on mapped-difference kernels.**
Local data: $C,D$ are preadditive with countable products and independent universes,
$F:C\to D$ is additive, and $A,B:\mathbb N^{op}\to C$ are the named inverse sequences.
Write $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$, $AF=F\circ A$ and
$\Phi_{F,A}:F(P_A)\to P_{AF}$ for the actual product comparison.
The raw kernel map is $\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$.
For monotone $s$, let $s^*A=A\circ s^{op}$, with original product/defect maps $R_s,Q_s$.
Cofinality means $\forall n\,\exists k,\ n\le s(k)$ and $t$ denotes its least upper index.
Any other upper choice $u$ is monotone and satisfies $n\le s(u(n))$.
The actual kernel maps $\lambda^0_{F,s},\mu^0_{F,s,t}$ use $F(R_s)$ and $F(R_b)$.
Only the individual kernels displayed in the statement are assumed.

Fix $C,D,F,A$ as above, monotone $s$ and the four displayed kernels.
Let $\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$
be the actual comparison and $\lambda^0_{F,s}$ the original mapped product restriction.
Then $\lambda^0_{F,s};\kappa_{F,s^*A}=\kappa_{F,A};\lambda^0_{1,s}^{AF}$
by the actual native product-comparison restriction square.

Source: derived here.
-/
theorem mappedDifferenceKernel_cofinal_exchange (s : ℕ → ℕ) (hs : Monotone s)
    (A : ℕᵒᵖ ⥤ C) [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))]
    [HasKernel (sequentialDifference (A ⋙ F))]
    [HasKernel (sequentialDifference (hs.functor.op ⋙ A ⋙ F))] :
    mappedDifferenceCofinalKernelMap F s hs A ≫
        mappedDifferenceKernelComparison F (hs.functor.op ⋙ A) =
      mappedDifferenceKernelComparison F A ≫
        mappedDifferenceCofinalKernelMap (𝟭 D) s hs (A ⋙ F) := by
  apply (cancel_mono (kernel.ι (sequentialDifference (hs.functor.op ⋙ A ⋙ F)))).1
  simp only [Category.assoc, mappedDifferenceKernelComparison_inclusion,
    mappedDifferenceCofinalKernelMap_inclusion, Functor.id_map,
    mappedDifferenceCofinalKernelMap_inclusion_assoc]
  have h := congrArg (fun a => kernel.ι (F.map (sequentialDifference A)) ≫ a)
    (piComparison_productRestriction F hs.functor.op A)
  simpa only [Category.assoc, SequentialRoos.productComparison] using h

/-- **The actual raw mapped-difference kernel comparison has a cofinal Iso criterion.**
Local data: $C,D$ are preadditive with countable products and independent universes,
$F:C\to D$ is additive, and $A,B:\mathbb N^{op}\to C$ are the named inverse sequences.
Write $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$, $AF=F\circ A$ and
$\Phi_{F,A}:F(P_A)\to P_{AF}$ for the actual product comparison.
The raw kernel map is $\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$.
For monotone $s$, let $s^*A=A\circ s^{op}$, with original product/defect maps $R_s,Q_s$.
Cofinality means $\forall n\,\exists k,\ n\le s(k)$ and $t$ denotes its least upper index.
Any other upper choice $u$ is monotone and satisfies $n\le s(u(n))$.
The actual kernel maps $\lambda^0_{F,s},\mu^0_{F,s,t}$ use $F(R_s)$ and $F(R_b)$.
Only the individual kernels displayed in the statement are assumed.

Fix $C,D,F,A$ as above, monotone cofinal $s$ and the four displayed kernels.
Then $\kappa_{F,A}$ is an Iso iff $\kappa_{F,s^*A}$ is one, using the actual
finite-return vertical kernel Isos in the original comparison square.
No product preservation or expected horizontal comparison Iso is assumed.

Source: derived here.
-/
theorem mappedDifferenceKernelComparison_isIso_cofinal_iff (s : ℕ → ℕ)
    (hs : Monotone s) (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C)
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))]
    [HasKernel (sequentialDifference (A ⋙ F))]
    [HasKernel (sequentialDifference (hs.functor.op ⋙ A ⋙ F))] :
    IsIso (mappedDifferenceKernelComparison F A) ↔
      IsIso (mappedDifferenceKernelComparison F (hs.functor.op ⋙ A)) := by
  let e := mappedDifferenceCofinalKernelIso F s hs hc A
  let e' := mappedDifferenceCofinalKernelIso (𝟭 D) s hs hc (A ⋙ F)
  let a := mappedDifferenceKernelComparison F A
  let b := mappedDifferenceKernelComparison F (hs.functor.op ⋙ A)
  have h : e.hom ≫ b = a ≫ e'.hom := mappedDifferenceKernel_cofinal_exchange F s hs A
  constructor
  · intro ha
    letI : IsIso a := ha
    letI : IsIso (e.hom ≫ b) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_left e.hom b
  · intro hb
    letI : IsIso b := hb
    letI : IsIso (a ≫ e'.hom) := by rw [← h]; infer_instance
    exact IsIso.of_isIso_comp_right a e'.hom

end CategoryTheory.Limits
