/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosSelectedCoefficients
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosProductComparison

/-!
# Actual functor transport of original cofinal upper and selected coefficients

Arbitrary functors carry the original upper and selected bonding coefficients
and their earned inverse Iso. For additive functors, the already public
original product comparison retains the corresponding actual product maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {D : Type uD} [Category.{vD} D] (F : C ⥤ D)

/-- **Arbitrary functors carry actual original refinement coefficients.**
Fix categories $C,D$ with independent universes, an arbitrary $F:C\to D$ and
$A:\mathbb N^{op}\to C$. For cofinal monotone $s$ let $t$ be its least upper index,
$u=s\circ t$, $v=t\circ s$ and $B=s^*A$. The actual coefficients are
$\beta:u^*A\to A$, $\gamma:v^*B\to B$ and $\delta:B\to v^*B$.

For monotone $r\le s$, right whiskering carries the actual coefficient
$\beta_{r,s}:s^*A\to r^*A$ to $\beta_{r,s}^{AF}$, component by component.

Source: derived here.
-/
theorem nativeTowerRefinement_functor (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    Functor.whiskerRight (SequentialSubsequence.towerRefinement A r s hr hs h) F =
      SequentialSubsequence.towerRefinement (A ⋙ F) r s hr hs h := by
  apply NatTrans.ext
  intro n
  rfl

/-- **Arbitrary functors carry the actual original upper cofinal coefficient.**
Fix categories $C,D$ with independent universes, an arbitrary $F:C\to D$ and
$A:\mathbb N^{op}\to C$. For cofinal monotone $s$ let $t$ be its least upper index,
$u=s\circ t$, $v=t\circ s$ and $B=s^*A$. The actual coefficients are
$\beta:u^*A\to A$, $\gamma:v^*B\to B$ and $\delta:B\to v^*B$.

Right whiskering sends $\beta_A:u^*A\to A$ to the actual $\beta_{AF}$.

Source: derived here.
-/
theorem nativeCofinalUpperCoefficient_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    Functor.whiskerRight (nativeCofinalUpperCoefficient s hs hc A) F =
      nativeCofinalUpperCoefficient s hs hc (A ⋙ F) := by
  apply NatTrans.ext
  intro n
  rfl

/-- **Arbitrary functors carry the actual original selected inverse coefficient.**
Fix categories $C,D$ with independent universes, an arbitrary $F:C\to D$ and
$A:\mathbb N^{op}\to C$. For cofinal monotone $s$ let $t$ be its least upper index,
$u=s\circ t$, $v=t\circ s$ and $B=s^*A$. The actual coefficients are
$\beta:u^*A\to A$, $\gamma:v^*B\to B$ and $\delta:B\to v^*B$.

Right whiskering sends $\gamma_A:v^*B\to B$ to the actual $\gamma_{AF}$.

Source: derived here.
-/
theorem nativeCofinalImageBackCoefficient_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    Functor.whiskerRight (nativeCofinalImageBackCoefficient s hs hc A) F =
      nativeCofinalImageBackCoefficient s hs hc (A ⋙ F) := by
  apply NatTrans.ext
  intro n
  rfl

/-- **Arbitrary functors carry the actual original selected forward coefficient.**
Fix categories $C,D$ with independent universes, an arbitrary $F:C\to D$ and
$A:\mathbb N^{op}\to C$. For cofinal monotone $s$ let $t$ be its least upper index,
$u=s\circ t$, $v=t\circ s$ and $B=s^*A$. The actual coefficients are
$\beta:u^*A\to A$, $\gamma:v^*B\to B$ and $\delta:B\to v^*B$.

Right whiskering sends $\delta_A:B\to v^*B$ to the actual $\delta_{AF}$.

Source: derived here.
-/
theorem nativeCofinalImageForwardCoefficient_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    Functor.whiskerRight (nativeCofinalImageForwardCoefficient s hs hc A) F =
      nativeCofinalImageForwardCoefficient s hs hc (A ⋙ F) := by
  apply NatTrans.ext
  intro n
  rfl

/-- **Arbitrary functors retain the earned original selected coefficient Iso.**
Fix categories $C,D$ with independent universes, an arbitrary $F:C\to D$ and
$A:\mathbb N^{op}\to C$. For cofinal monotone $s$ let $t$ be its least upper index,
$u=s\circ t$, $v=t\circ s$ and $B=s^*A$. The actual coefficients are
$\beta:u^*A\to A$, $\gamma:v^*B\to B$ and $\delta:B\to v^*B$.

Iso right whiskering carries the earned $\gamma_A,\delta_A$ Iso
$v^*B\cong B$ to the actual $\gamma_{AF},\delta_{AF}$ Iso.

Source: derived here.
-/
theorem nativeCofinalImageCoefficientIso_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    Functor.isoWhiskerRight (nativeCofinalImageCoefficientIso s hs hc A) F =
      nativeCofinalImageCoefficientIso s hs hc (A ⋙ F) := by
  apply Iso.ext
  apply NatTrans.ext
  intro n
  rfl

section Products

variable [Preadditive C] [HasCountableProducts C]
  [Preadditive D] [HasCountableProducts D] [F.Additive]

/-- **The actual original product comparison retains the upper cofinal coefficient.**
Fix categories $C,D$ with independent universes, an arbitrary $F:C\to D$ and
$A:\mathbb N^{op}\to C$. For cofinal monotone $s$ let $t$ be its least upper index,
$u=s\circ t$, $v=t\circ s$ and $B=s^*A$. The actual coefficients are
$\beta:u^*A\to A$, $\gamma:v^*B\to B$ and $\delta:B\to v^*B$.
For the product statement $C,D$ are preadditive with countable products and $F$ is additive;
$P(f)$ is the native product map and $\Phi_{F,A}:F(P_A)\to P_{AF}$ the native comparison.

Then $F(P(\beta_A));\Phi_{F,A}=\Phi_{F,u^*A};P(\beta_{AF})$.

Source: derived here.
-/
theorem nativeCofinalUpperProduct_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    F.map (sequentialProductMap (nativeCofinalUpperCoefficient s hs hc A)) ≫
        SequentialRoos.productComparison F A =
      SequentialRoos.productComparison F
        ((hs.comp (SequentialSubsequence.leastCofinalIndex_monotone s hc)).functor.op ⋙ A) ≫
        sequentialProductMap (nativeCofinalUpperCoefficient s hs hc (A ⋙ F)) := by
  have h := SequentialRoos.productComparison_naturality F (nativeCofinalUpperCoefficient s hs hc A)
  simpa only [nativeCofinalUpperCoefficient_functor] using h

/-- **The actual original product comparison retains the selected inverse coefficient.**
Fix categories $C,D$ with independent universes, an arbitrary $F:C\to D$ and
$A:\mathbb N^{op}\to C$. For cofinal monotone $s$ let $t$ be its least upper index,
$u=s\circ t$, $v=t\circ s$ and $B=s^*A$. The actual coefficients are
$\beta:u^*A\to A$, $\gamma:v^*B\to B$ and $\delta:B\to v^*B$.
For the product statement $C,D$ are preadditive with countable products and $F$ is additive;
$P(f)$ is the native product map and $\Phi_{F,A}:F(P_A)\to P_{AF}$ the native comparison.

Then $F(P(\gamma_A));\Phi_{F,B}=\Phi_{F,v^*B};P(\gamma_{AF})$.

Source: derived here.
-/
theorem nativeCofinalImageBackProduct_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    F.map (sequentialProductMap (nativeCofinalImageBackCoefficient s hs hc A)) ≫
        SequentialRoos.productComparison F (hs.functor.op ⋙ A) =
      SequentialRoos.productComparison F
        (((SequentialSubsequence.leastCofinalIndex_monotone s hc).comp hs).functor.op ⋙
          (hs.functor.op ⋙ A)) ≫
        sequentialProductMap (nativeCofinalImageBackCoefficient s hs hc (A ⋙ F)) := by
  have h := SequentialRoos.productComparison_naturality F
    (nativeCofinalImageBackCoefficient s hs hc A)
  simpa only [nativeCofinalImageBackCoefficient_functor] using h

/-- **The actual original product comparison retains the selected forward coefficient.**
Fix categories $C,D$ with independent universes, an arbitrary $F:C\to D$ and
$A:\mathbb N^{op}\to C$. For cofinal monotone $s$ let $t$ be its least upper index,
$u=s\circ t$, $v=t\circ s$ and $B=s^*A$. The actual coefficients are
$\beta:u^*A\to A$, $\gamma:v^*B\to B$ and $\delta:B\to v^*B$.
For the product statement $C,D$ are preadditive with countable products and $F$ is additive;
$P(f)$ is the native product map and $\Phi_{F,A}:F(P_A)\to P_{AF}$ the native comparison.

Then $F(P(\delta_A));\Phi_{F,v^*B}=\Phi_{F,B};P(\delta_{AF})$.

Source: derived here.
-/
theorem nativeCofinalImageForwardProduct_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    F.map (sequentialProductMap (nativeCofinalImageForwardCoefficient s hs hc A)) ≫
        SequentialRoos.productComparison F
          (((SequentialSubsequence.leastCofinalIndex_monotone s hc).comp hs).functor.op ⋙
            (hs.functor.op ⋙ A)) =
      SequentialRoos.productComparison F (hs.functor.op ⋙ A) ≫
        sequentialProductMap (nativeCofinalImageForwardCoefficient s hs hc (A ⋙ F)) := by
  have h := SequentialRoos.productComparison_naturality F
    (nativeCofinalImageForwardCoefficient s hs hc A)
  simpa only [nativeCofinalImageForwardCoefficient_functor] using h

end Products

end CategoryTheory.Limits
