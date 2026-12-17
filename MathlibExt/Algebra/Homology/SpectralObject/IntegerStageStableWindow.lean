/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.IntegerStagePageCore
public import MathlibExt.Algebra.Homology.SpectralObject.StableWindowInterval
import Mathlib.Tactic

/-!
# The original integer page is the stable interval of its actual window

For a spectral object $Y$ on a preorder $I$ and an order map $f:\mathbb Z\to I$,
the native page at $(p,q)$ uses the window
$$f(-p-r)\le f(-p-1)\le f(-p)\le f(-p+r-1)$$
in degree $n=p+q$. The native page component comparison preserves these original
objects and arrows. With bottom and top in $I$, actual vanishing of the two outer
interval homology objects identifies this window with its stable interval and
the cokernel of the original abutment-image step map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.SpectralObject

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I] (Y : SpectralObject C I) (f : ℤ →o I)

/-- **The actual integer page reads its original four-cut window.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder, $Y$ a spectral object on $I$ and $f:\mathbb Z\to_o I$.
Fix $p,q,r\in\mathbb Z$ with $r\ge1$ and total degree $n=p+q$.

For abelian $C$, a preorder $I$, $Y$, $f$, $p,q,r\in\mathbb Z$ and $r\ge1$,
put $n=p+q$ and $l=f(-p-r)$, $i=f(-p-1)$, $j=f(-p)$, $t=f(-p+r-1)$.
The component of the native sequence at $(p,q)$ is exactly the native
three-arrow interval object $E_Y^{n-1,n,n+1}(l\to i\to j\to t)$.

Source: derived here. -/
def integerStagePageWindowIso (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) :
    ((Y.spectralSequence (integerStagePageCore f)).page r hr).X (p, q) ≅
      Y.E (homOfLE (f.monotone (show -p - r ≤ -p - 1 by omega)))
        (homOfLE (f.monotone (show -p - 1 ≤ -p by omega)))
        (homOfLE (f.monotone (show -p ≤ -p + r - 1 by omega)))
        (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega) :=
  Y.spectralSequencePageXIso (integerStagePageCore f) r hr (p, q)
    (f (-p - r)) (f (-p - 1)) (f (-p)) (f (-p + r - 1))
    rfl rfl rfl rfl (p + q - 1) (p + q) (p + q + 1) rfl (by omega) (by omega)

section Endpoints

variable [OrderBot I] [OrderTop I]

/-- **Actual outer homology vanishing gives the stable original interval.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top, $Y$ a spectral object,
and $f:\mathbb Z\to_o I$. Fix $p,q,r\in\mathbb Z$, $r\ge1$ and $n=p+q$.
Let $h_L$ be $H_Y^{n+1}(\bot\to f(-p-r))=0$ and
$h_U$ be $H_Y^{n-1}(f(-p+r-1)\to\top)=0$.

For the same $C,I,Y,f,p,q,r$ with endpoints in $I$ and $r\ge1$, suppose
$$H_Y^{p+q+1}(\bot\to f(-p-r))=0,
  \qquad H_Y^{p+q-1}(f(-p+r-1)\to\top)=0.$$
Then the original native page component is isomorphic to the stable interval
on $f(-p-1)\le f(-p)$ in degree $p+q$.

Source: derived here. -/
def integerStagePageStableIntervalIso (r : ℤ) (hr : 1 ≤ r) (p q : ℤ)
    (hL : IsZero ((Y.H (p + q + 1)).obj
      (mk₁ (homOfLE (show (⊥ : I) ≤ f (-p - r) from bot_le)))))
    (hU : IsZero ((Y.H (p + q - 1)).obj
      (mk₁ (homOfLE (show f (-p + r - 1) ≤ (⊤ : I) from le_top))))) :
    ((Y.spectralSequence (integerStagePageCore f)).page r hr).X (p, q) ≅
      Y.stableIntervalObj (p + q) (f.monotone (show -p - 1 ≤ -p by omega)) :=
  integerStagePageWindowIso Y f r hr p q ≪≫
    Y.stableWindowIntervalIso (p + q)
      (f.monotone (show -p - r ≤ -p - 1 by omega))
      (f.monotone (show -p - 1 ≤ -p by omega))
      (f.monotone (show -p ≤ -p + r - 1 by omega)) hL hU

/-- **The original stable window is the actual image-step cokernel.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top, $Y$ a spectral object,
and $f:\mathbb Z\to_o I$. Fix $p,q,r\in\mathbb Z$, $r\ge1$ and $n=p+q$.
Let $h_L$ be $H_Y^{n+1}(\bot\to f(-p-r))=0$ and
$h_U$ be $H_Y^{n-1}(f(-p+r-1)\to\top)=0$.

For the same $C,I,Y,f,p,q,r$ and the same two outer vanishing conditions,
the actual native page component is the cokernel of the canonical map
$$\operatorname{im}(H_Y^{p+q}(\bot\to f(-p-1))\to H_Y^{p+q}(\bot\to\top))
  \longrightarrow
  \operatorname{im}(H_Y^{p+q}(\bot\to f(-p))\to H_Y^{p+q}(\bot\to\top)).$$
The displayed map is the native stable-interval image map on the original cuts.

Source: derived here. -/
def integerStagePageStableImageCokernelIso (r : ℤ) (hr : 1 ≤ r) (p q : ℤ)
    (hL : IsZero ((Y.H (p + q + 1)).obj
      (mk₁ (homOfLE (show (⊥ : I) ≤ f (-p - r) from bot_le)))))
    (hU : IsZero ((Y.H (p + q - 1)).obj
      (mk₁ (homOfLE (show f (-p + r - 1) ≤ (⊤ : I) from le_top))))) :
    ((Y.spectralSequence (integerStagePageCore f)).page r hr).X (p, q) ≅
      cokernel (Y.stableIntervalImageMap (p + q)
        (f.monotone (show -p - 1 ≤ -p by omega))) :=
  integerStagePageWindowIso Y f r hr p q ≪≫
    Y.stableWindowGradeIso (p + q)
      (f.monotone (show -p - r ≤ -p - 1 by omega))
      (f.monotone (show -p - 1 ≤ -p by omega))
      (f.monotone (show -p ≤ -p + r - 1 by omega)) hL hU

end Endpoints

end CategoryTheory.Abelian.SpectralObject
