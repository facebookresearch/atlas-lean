/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.ComplexHomologyImageFiltration
public import MathlibExt.Algebra.Homology.SpectralObject.IntegerStageStableWindow
import Mathlib.Tactic

/-!
# Stable original windows compute the literal ordinary image-filtration grade

Let $F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ be monomorphic with zero bottom
complex and actual top complex $F_{\top}$. At $l\le i\le j\le t$, vanishing of
$H^{n+1}(F_l)$ and an epic actual map $F_t\to F_{\top}$ earn the two outer
spectral interval vanishing conditions. The original window therefore identifies
with the cokernel of
$$\operatorname{im}(H^n(F_i)\to H^n(F_{\top}))\to
  \operatorname{im}(H^n(F_j)\to H^n(F_{\top})).$$
The reader starts at the actual image at $j$, uses the original stable interval
quotient, and returns through the earned window isomorphism. Its composition with
the grade comparison is the literal cokernel projection.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Abelian.SpectralObject

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I] [OrderBot I] [OrderTop I]
  (F : I ⥤ CochainComplex C ℤ)
  (hMono : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f))
  (hBottom : IsZero (F.obj (⊥ : I)))

local notation "Y" => ofMonicComplexDiagram F hMono

/-- **Actual high-cut homology vanishing gives the original left interval condition.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Fix $l\in I$ and the actual condition $h_{\mathrm{High}}:H^{n+1}(F_l)=0$.

For abelian $C$, endpoint preorder $I$, monic $F$ with $F_{\bot}=0$, $n\in\mathbb Z$
and $l\in I$, the actual condition $H^{n+1}(F_l)=0$ implies
$$H_Y^{n+1}(\bot\to l)=0.$$
The comparison is the canonical quotient-to-cut homology isomorphism.

Source: derived here. -/
theorem filteredComplexWindowLeft_isZero (n : ℤ) (l : I)
    (hHigh : IsZero ((F.obj l).homology (n + 1))) :
    IsZero ((Y.H (n + 1)).obj
      (mk₁ (homOfLE (show (⊥ : I) ≤ l from bot_le)))) := by
  change IsZero (Y.stableIntervalStep (n + 1) l)
  exact hHigh.of_iso (filteredComplexCutHomologyIso F hMono hBottom (n + 1) l)

/-- **An actual epic low-cut map to full gives the original right interval condition.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with top and
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have monomorphic actual maps.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$, $t\in I$.
Let $h_{\mathrm{Full}}$ be epimorphy of the actual complex map $F(t\to\top)$.

For the same $C,I,F$, $n\in\mathbb Z$ and $t\in I$, if the actual arrow
$F_t\to F_{\top}$ is epic, its cokernel complex is zero. Hence
$$H_Y^{n-1}(t\to\top)=0.$$
Only this outer map is required to be epic.

Source: derived here. -/
theorem filteredComplexWindowRight_isZero (n : ℤ) (t : I)
    (hFull : Epi (F.map (homOfLE (show t ≤ (⊤ : I) from le_top)))) :
    IsZero ((Y.H (n - 1)).obj
      (mk₁ (homOfLE (show t ≤ (⊤ : I) from le_top)))) := by
  let f := F.map (homOfLE (show t ≤ (⊤ : I) from le_top))
  letI : Epi f := hFull
  have h0 : IsZero (cokernel f) := isZero_cokernel_of_epi f
  change IsZero ((cokernel f).homology (n - 1))
  rw [IsZero.iff_id_eq_zero]
  have h := congrArg (fun g : cokernel f ⟶ cokernel f =>
    (homologyFunctor C (.up ℤ) (n - 1)).map g)
      ((IsZero.iff_id_eq_zero (cokernel f)).1 h0)
  simpa only [Functor.map_id, Functor.map_zero] using h

/-- **The actual stable window has the literal ordinary image-filtration grade.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Fix $n\in\mathbb Z$ and actual cuts $l\le i\le j\le t$ in $I$.
Let $h_{\mathrm{High}}$ be $H^{n+1}(F_l)=0$ and
$h_{\mathrm{Full}}$ be epimorphy of the actual complex map $F(t\to\top)$.

For the same $C,I,F,hMono,hBottom$, let $l\le i\le j\le t$ and $n\in\mathbb Z$.
Assume $H^{n+1}(F_l)=0$ and the actual map $F_t\to F_{\top}$ is epic. Then
$$E_Y^{n-1,n,n+1}(l\to i\to j\to t)\cong
  \operatorname{coker}\bigl(\operatorname{im}(H^n(F_i)\to H^n(F_{\top}))\to
    \operatorname{im}(H^n(F_j)\to H^n(F_{\top}))\bigr).$$
Both outer interval vanishings are derived from the displayed actual conditions.

Source: derived here. -/
def filteredComplexWindowActualImageGradeIso (n : ℤ) {l i j t : I}
    (hli : l ≤ i) (hij : i ≤ j) (hjt : j ≤ t)
    (hHigh : IsZero ((F.obj l).homology (n + 1)))
    (hFull : Epi (F.map (homOfLE (show t ≤ (⊤ : I) from le_top)))) :
    Y.E (homOfLE hli) (homOfLE hij) (homOfLE hjt)
        (n - 1) n (n + 1) (by omega) (by omega) ≅
      cokernel (ordinaryHomologyImageFiltrationStep F n hij) :=
  Y.stableWindowIntervalIso n hli hij hjt
      (filteredComplexWindowLeft_isZero F hMono hBottom n l hHigh)
      (filteredComplexWindowRight_isZero F hMono n t hFull) ≪≫
    filteredComplexStableActualImageGradeIso F hMono hBottom n hij

/-- **The actual upper image has its original window reader.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Fix $n\in\mathbb Z$ and actual cuts $l\le i\le j\le t$ in $I$.
Let $h_{\mathrm{High}}$ be $H^{n+1}(F_l)=0$ and
$h_{\mathrm{Full}}$ be epimorphy of the actual complex map $F(t\to\top)$.

Under the same $C,I,F,hMono,hBottom,n,l\le i\le j\le t,hHigh,hFull$, the reader
$$\operatorname{im}(H^n(F_j)\to H^n(F_{\top}))\to
  E_Y^{n-1,n,n+1}(l\to i\to j\to t)$$
is the actual stable-image reader followed by the inverse earned window comparison.

Source: derived here. -/
def filteredComplexWindowActualImageReader (n : ℤ) {l i j t : I}
    (hli : l ≤ i) (hij : i ≤ j) (hjt : j ≤ t)
    (hHigh : IsZero ((F.obj l).homology (n + 1)))
    (hFull : Epi (F.map (homOfLE (show t ≤ (⊤ : I) from le_top)))) :
    image (ordinaryHomologyToTop F n j) ⟶
      Y.E (homOfLE hli) (homOfLE hij) (homOfLE hjt)
        (n - 1) n (n + 1) (by omega) (by omega) :=
  filteredComplexActualImageToStable F hMono hBottom n hij ≫
    (Y.stableWindowIntervalIso n hli hij hjt
      (filteredComplexWindowLeft_isZero F hMono hBottom n l hHigh)
      (filteredComplexWindowRight_isZero F hMono n t hFull)).inv

/-- **The actual window reader recovers the literal ordinary cokernel projection.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Fix $n\in\mathbb Z$ and actual cuts $l\le i\le j\le t$ in $I$.
Let $h_{\mathrm{High}}$ be $H^{n+1}(F_l)=0$ and
$h_{\mathrm{Full}}$ be epimorphy of the actual complex map $F(t\to\top)$.

Under the same $C,I,F,hMono,hBottom,n,l,i,j,t,hHigh,hFull$, composing the actual
image reader with the earned window grade comparison is exactly the cokernel
projection of the original ordinary image-filtration step $i\to j$.

Source: derived here. -/
theorem filteredComplexWindowActualImageReader_grade (n : ℤ) {l i j t : I}
    (hli : l ≤ i) (hij : i ≤ j) (hjt : j ≤ t)
    (hHigh : IsZero ((F.obj l).homology (n + 1)))
    (hFull : Epi (F.map (homOfLE (show t ≤ (⊤ : I) from le_top)))) :
    filteredComplexWindowActualImageReader F hMono hBottom n hli hij hjt hHigh hFull ≫
        (filteredComplexWindowActualImageGradeIso F hMono hBottom n hli hij hjt
          hHigh hFull).hom = cokernel.π (ordinaryHomologyImageFiltrationStep F n hij) := by
  let e := Y.stableWindowIntervalIso n hli hij hjt
    (filteredComplexWindowLeft_isZero F hMono hBottom n l hHigh)
    (filteredComplexWindowRight_isZero F hMono n t hFull)
  let g := filteredComplexStableActualImageGradeIso F hMono hBottom n hij
  change (filteredComplexActualImageToStable F hMono hBottom n hij ≫ e.inv) ≫
      (e.hom ≫ g.hom) = _
  calc
    _ = filteredComplexActualImageToStable F hMono hBottom n hij ≫
        ((e.inv ≫ e.hom) ≫ g.hom) := by simp only [Category.assoc]
    _ = filteredComplexActualImageToStable F hMono hBottom n hij ≫ g.hom := by
      rw [Iso.inv_hom_id, Category.id_comp]
    _ = _ := filteredComplexActualImageToStable_grade F hMono hBottom n hij

/-- **The actual integer page has the original ordinary image-filtration grade.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Let $f:\mathbb Z\to_o I$, $p,q,r\in\mathbb Z$ and $r\ge1$, and set $n=p+q$.
Use the exact cuts $l=f(-p-r)$, $i=f(-p-1)$, $j=f(-p)$ and $t=f(-p+r-1)$.
Let $h_{\mathrm{High}}$ be $H^{n+1}(F_l)=0$ and
$h_{\mathrm{Full}}$ be epimorphy of the actual complex map $F(t\to\top)$.

For the same $C,I,F,hMono,hBottom$, let $f:\mathbb Z\to I$ be an order map and
$p,q,r\in\mathbb Z$ with $r\ge1$. Put $n=p+q$, $l=f(-p-r)$,
$i=f(-p-1)$, $j=f(-p)$ and $t=f(-p+r-1)$. If $H^{n+1}(F_l)=0$ and
$F_t\to F_{\top}$ is epic, the actual native page component at $(p,q)$ is the
cokernel of the literal ordinary image-filtration step $i\to j$.

Source: derived here. -/
def integerStagePageOrdinaryImageGradeIso (f : ℤ →o I) (r : ℤ) (hr : 1 ≤ r) (p q : ℤ)
    (hHigh : IsZero ((F.obj (f (-p - r))).homology (p + q + 1)))
    (hFull : Epi (F.map (homOfLE (show f (-p + r - 1) ≤ (⊤ : I) from le_top)))) :
    ((Y.spectralSequence (integerStagePageCore f)).page r hr).X (p, q) ≅
      cokernel (ordinaryHomologyImageFiltrationStep F (p + q)
        (f.monotone (show -p - 1 ≤ -p by omega))) :=
  integerStagePageWindowIso Y f r hr p q ≪≫
    filteredComplexWindowActualImageGradeIso F hMono hBottom (p + q)
      (f.monotone (show -p - r ≤ -p - 1 by omega))
      (f.monotone (show -p - 1 ≤ -p by omega))
      (f.monotone (show -p ≤ -p + r - 1 by omega)) hHigh hFull

/-- **The actual upper image reads the original integer page component.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Let $f:\mathbb Z\to_o I$, $p,q,r\in\mathbb Z$ and $r\ge1$, and set $n=p+q$.
Use the exact cuts $l=f(-p-r)$, $i=f(-p-1)$, $j=f(-p)$ and $t=f(-p+r-1)$.
Let $h_{\mathrm{High}}$ be $H^{n+1}(F_l)=0$ and
$h_{\mathrm{Full}}$ be epimorphy of the actual complex map $F(t\to\top)$.

Under the same $C,I,F,hMono,hBottom,f,p,q,r,hHigh,hFull$, the actual image at
$f(-p)$ maps to the page-$r$ component by the earned window reader and the inverse
native page-component comparison. Every index and interval arrow is original.

Source: derived here. -/
def integerStagePageOrdinaryImageReader (f : ℤ →o I) (r : ℤ) (hr : 1 ≤ r) (p q : ℤ)
    (hHigh : IsZero ((F.obj (f (-p - r))).homology (p + q + 1)))
    (hFull : Epi (F.map (homOfLE (show f (-p + r - 1) ≤ (⊤ : I) from le_top)))) :
    image (ordinaryHomologyToTop F (p + q) (f (-p))) ⟶
      ((Y.spectralSequence (integerStagePageCore f)).page r hr).X (p, q) :=
  filteredComplexWindowActualImageReader F hMono hBottom (p + q)
      (f.monotone (show -p - r ≤ -p - 1 by omega))
      (f.monotone (show -p - 1 ≤ -p by omega))
      (f.monotone (show -p ≤ -p + r - 1 by omega)) hHigh hFull ≫
    (integerStagePageWindowIso Y f r hr p q).inv

/-- **The integer page reader has the literal ordinary image cokernel characteristic.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Let $f:\mathbb Z\to_o I$, $p,q,r\in\mathbb Z$ and $r\ge1$, and set $n=p+q$.
Use the exact cuts $l=f(-p-r)$, $i=f(-p-1)$, $j=f(-p)$ and $t=f(-p+r-1)$.
Let $h_{\mathrm{High}}$ be $H^{n+1}(F_l)=0$ and
$h_{\mathrm{Full}}$ be epimorphy of the actual complex map $F(t\to\top)$.

Under the same $C,I,F,hMono,hBottom,f,p,q,r,hHigh,hFull$, composing the actual
upper-image reader with the page grade isomorphism recovers precisely the original
cokernel projection of the ordinary image-filtration step $f(-p-1)\to f(-p)$.

Source: derived here. -/
theorem integerStagePageOrdinaryImageReader_grade
    (f : ℤ →o I) (r : ℤ) (hr : 1 ≤ r) (p q : ℤ)
    (hHigh : IsZero ((F.obj (f (-p - r))).homology (p + q + 1)))
    (hFull : Epi (F.map (homOfLE (show f (-p + r - 1) ≤ (⊤ : I) from le_top)))) :
    integerStagePageOrdinaryImageReader F hMono hBottom f r hr p q hHigh hFull ≫
        (integerStagePageOrdinaryImageGradeIso F hMono hBottom f r hr p q
          hHigh hFull).hom =
      cokernel.π (ordinaryHomologyImageFiltrationStep F (p + q)
        (f.monotone (show -p - 1 ≤ -p by omega))) := by
  let e := integerStagePageWindowIso Y f r hr p q
  let g := filteredComplexWindowActualImageGradeIso F hMono hBottom (p + q)
    (f.monotone (show -p - r ≤ -p - 1 by omega))
    (f.monotone (show -p - 1 ≤ -p by omega))
    (f.monotone (show -p ≤ -p + r - 1 by omega)) hHigh hFull
  let b := filteredComplexWindowActualImageReader F hMono hBottom (p + q)
    (f.monotone (show -p - r ≤ -p - 1 by omega))
    (f.monotone (show -p - 1 ≤ -p by omega))
    (f.monotone (show -p ≤ -p + r - 1 by omega)) hHigh hFull
  change (b ≫ e.inv) ≫ (e.hom ≫ g.hom) = _
  calc
    _ = b ≫ ((e.inv ≫ e.hom) ≫ g.hom) := by simp only [Category.assoc]
    _ = b ≫ g.hom := by rw [Iso.inv_hom_id, Category.id_comp]
    _ = _ := filteredComplexWindowActualImageReader_grade F hMono hBottom (p + q)
      (f.monotone (show -p - r ≤ -p - 1 by omega))
      (f.monotone (show -p - 1 ≤ -p by omega))
      (f.monotone (show -p ≤ -p + r - 1 by omega)) hHigh hFull

end CategoryTheory.Abelian.SpectralObject
