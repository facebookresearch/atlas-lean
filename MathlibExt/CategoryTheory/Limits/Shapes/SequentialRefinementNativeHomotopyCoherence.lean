/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRefinementCoefficientCoherence

/-!
# Original native homotopy fields retain the finite refinement triangle

The original native ShortComplex homotopies use the same signed finite map.
Its proved triangle identity is therefore the actual h2 or h1 field triangle
on the original limit-product and product-cokernel diagrams. No replacement
homotopy or equality of differently indexed endpoints is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Actual native limit-homotopy h2 fields satisfy the refinement triangle.**
For $A,r\le s\le t$ and the original chosen limits, the actual native fields satisfy
$h_2(H_{t,r})=h_2(H_{s,r})+h_2(H_{t,s});P\beta_{s,r}$.
All three fields belong to the original limit-product ShortComplex homotopies.

Source: derived here.
-/
theorem limitShortComplexRefinementHomotopy_h₂_triangle (A : ℕᵒᵖ ⥤ C)
    (r s t : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n)
    [HasLimit A] [HasLimit (hr.functor.op ⋙ A)]
    [HasLimit (hs.functor.op ⋙ A)] [HasLimit (ht.functor.op ⋙ A)] :
    (limitShortComplexRefinementHomotopy A r t hr ht (fun n => (hrs n).trans (hst n))).h₂ =
      (limitShortComplexRefinementHomotopy A r s hr hs hrs).h₂ +
        (limitShortComplexRefinementHomotopy A s t hs ht hst).h₂ ≫
          sequentialProductMap (towerRefinement A r s hr hs hrs) :=
  refinementHomotopy_triangle A r s t hr hs ht hrs hst

/-- **Actual native cokernel-homotopy h1 fields satisfy the refinement triangle.**
For $A,r\le s\le t$ and cokernels in $C$,
$h_1(H_{t,r})=h_1(H_{s,r})+h_1(H_{t,s});P\beta_{s,r}$.
The fields retain the original product-cokernel diagrams and finite signed maps.

Source: derived here.
-/
theorem cokernelShortComplexRefinementHomotopy_h₁_triangle (A : ℕᵒᵖ ⥤ C)
    (r s t : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n) [HasCokernels C] :
    (cokernelShortComplexRefinementHomotopy A r t hr ht (fun n => (hrs n).trans (hst n))).h₁ =
      (cokernelShortComplexRefinementHomotopy A r s hr hs hrs).h₁ +
        (cokernelShortComplexRefinementHomotopy A s t hs ht hst).h₁ ≫
          sequentialProductMap (towerRefinement A r s hr hs hrs) :=
  refinementHomotopy_triangle A r s t hr hs ht hrs hst

end CategoryTheory.Limits.SequentialSubsequence
