/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceKernelComparison
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalProductReturns

/-!
# Actual finite cofinal and arbitrary-back maps on mapped-difference kernels

The original product and finite-defect square induces native maps on
kernels of mapped original differences. The two signed finite product
returns give inverse identities, and the source derivative of the
actual back-choice homotopy makes the inverse choice-independent.
No product, kernel or homology preservation is assumed.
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

/-- **Actual native cofinal map on kernels of mapped original differences.**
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

Fix additive $F:C\to D$ between preadditive categories with countable products,
a zero object in $C$, inverse $A$, monotone $s$, and kernels of $F(D_A),F(D_{s^*A})$.
The original pair $R_s,Q_s$ gives
$\lambda^0_{F,s}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(F(D_{s^*A}))$,
with the original product restriction as kernel component.

Source: derived here.
-/
def mappedDifferenceCofinalKernelMap (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C)
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    kernel (F.map (sequentialDifference A)) ⟶
      kernel (F.map (sequentialDifference (hs.functor.op ⋙ A))) :=
  kernel.map (F.map (sequentialDifference A))
    (F.map (sequentialDifference (hs.functor.op ⋙ A)))
    (F.map (productRestriction hs.functor.op A)) (F.map (defectRestriction s hs A))
    (by simpa only [← F.map_comp] using F.congr_map (difference_defectRestriction s hs A))

/-- **Actual cofinal mapped-kernel map retains the original product inclusion characteristic.**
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

Fix $C,D,F,A,s$ and the two kernels as above.
Then $\lambda^0_{F,s};\iota_{F(D_{s^*A})}=\iota_{F(D_A)};F(R_s)$.

Source: derived here.
-/
@[reassoc]
theorem mappedDifferenceCofinalKernelMap_inclusion (s : ℕ → ℕ) (hs : Monotone s)
    (A : ℕᵒᵖ ⥤ C) [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    mappedDifferenceCofinalKernelMap F s hs A ≫
        kernel.ι (F.map (sequentialDifference (hs.functor.op ⋙ A))) =
      kernel.ι (F.map (sequentialDifference A)) ≫ F.map (productRestriction hs.functor.op A) := by
  simp only [mappedDifferenceCofinalKernelMap, kernel.map, kernel.lift_ι]

/-- **Actual native upper back on kernels of mapped original differences.**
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

Fix $C,D,F,A,s$ as above and monotone $t$ with $n\le s(t(n))$.
The original upper product/finite-defect backs give
$\mu^0_{F,s,t}:\operatorname{ker}(F(D_{s^*A}))\to\operatorname{ker}(F(D_A))$.

Source: derived here.
-/
def mappedDifferenceBackKernelMap (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (hT : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C)
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    kernel (F.map (sequentialDifference (hs.functor.op ⋙ A))) ⟶
      kernel (F.map (sequentialDifference A)) :=
  kernel.map (F.map (sequentialDifference (hs.functor.op ⋙ A)))
    (F.map (sequentialDifference A))
    (F.map (cofinalProductBack s t hs ht hT A))
    (F.map (cofinalDefectBack s t hs ht hT A))
    (by simpa only [← F.map_comp] using
      F.congr_map (difference_cofinalDefectBack s t hs ht hT A))

/-- **The actual upper back mapped-kernel map retains its product inclusion characteristic.**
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

Fix $C,D,F,A,s,t,h_T$ and the two kernels as above.
Then $\mu^0_{F,s,t};\iota_{F(D_A)}=\iota_{F(D_{s^*A})};F(R_b)$.

Source: derived here.
-/
@[reassoc]
theorem mappedDifferenceBackKernelMap_inclusion (s t : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hT : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C)
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    mappedDifferenceBackKernelMap F s t hs ht hT A ≫ kernel.ι (F.map (sequentialDifference A)) =
      kernel.ι (F.map (sequentialDifference (hs.functor.op ⋙ A))) ≫
        F.map (cofinalProductBack s t hs ht hT A) := by
  simp only [mappedDifferenceBackKernelMap, kernel.map, kernel.lift_ι]

/-- **Every two actual upper choices give the same native mapped-kernel back.**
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

Fix $C,D,F,A,s$ as above and monotone upper choices $t,u$.
The original choice homotopy satisfies $D_{s^*A}H=R_{b,u}-R_{b,t}$.
Its mapped source derivative is killed by the actual source kernel inclusion,
so $\mu^0_{F,s,t}=\mu^0_{F,s,u}$ without equality of their product components.

Source: derived here.
-/
theorem mappedDifferenceBackKernelMap_choice (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (hT : ∀ n, n ≤ s (t n)) (hU : ∀ n, n ≤ s (u n)) (A : ℕᵒᵖ ⥤ C)
    [HasKernel (F.map (sequentialDifference A))]
    [HasKernel (F.map (sequentialDifference (hs.functor.op ⋙ A)))] :
    mappedDifferenceBackKernelMap F s t hs ht hT A =
      mappedDifferenceBackKernelMap F s u hs hu hU A := by
  apply (cancel_mono (kernel.ι (F.map (sequentialDifference A)))).1
  rw [mappedDifferenceBackKernelMap_inclusion, mappedDifferenceBackKernelMap_inclusion]
  have h := congrArg
    (fun q => kernel.ι (F.map (sequentialDifference (hs.functor.op ⋙ A))) ≫ F.map q)
    (cofinalBackChoiceHomotopy_left s t u hs ht hu hT hU A)
  have hz :
      kernel.ι (F.map (sequentialDifference (hs.functor.op ⋙ A))) ≫
          F.map (cofinalProductBack s u hs hu hU A) -
        kernel.ι (F.map (sequentialDifference (hs.functor.op ⋙ A))) ≫
          F.map (cofinalProductBack s t hs ht hT A) = 0 := by
    simpa only [F.map_comp, F.map_sub, Preadditive.comp_sub,
      ← Category.assoc, kernel.condition, zero_comp] using h.symm
  exact (sub_eq_zero.mp hz).symm

end CategoryTheory.Limits
