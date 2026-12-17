/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.StableWindowOrdinaryImageGrade
public import MathlibExt.Algebra.Homology.SpectralSequence.IntegerFirstStartSupportedInfinity
import Mathlib.Tactic

/-!
# Genuine supported integer infinity is the literal ordinary image-filtration grade

Let $F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ be monomorphic with zero bottom,
let $f:\mathbb Z\to I$ be an order map, and form its existing integer spectral
sequence $S$. Assume its actual second page is supported in $p\ge0$ and $q\ge a$.
The genuine infinity comparison reads page $R=2+\max(p+q-a,0)$.

If the actual high cut $F_{f(-p-R)}$ has zero homology in degree $p+q+1$ and the
actual low cut maps epimorphically to $F_{\top}$, the original finite window is
stable. Composing the two earned comparisons identifies $S_\infty(p,q)$ with the
cokernel of the literal image-filtration step
$$\operatorname{im}(H^{p+q}(F_{f(-p-1)})\to H^{p+q}(F_{\top}))\to
  \operatorname{im}(H^{p+q}(F_{f(-p)})\to H^{p+q}(F_{\top})).$$
The upper-image reader uses the actual finite window reader followed by the inverse
genuine finite-page comparison. Its characteristic is the literal cokernel projection.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.SpectralSequence

namespace CategoryTheory.Abelian.SpectralObject

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {I : Type w} [Preorder I] [OrderBot I] [OrderTop I]
  (F : I ⥤ CochainComplex C ℤ)
  (hMono : ∀ {i j : I} (g : i ⟶ j), Mono (F.map g))
  (hBottom : IsZero (F.obj (⊥ : I))) (f : ℤ →o I) (a : ℤ)

local notation "Y" => ofMonicComplexDiagram F hMono
local notation "S" => Y.spectralSequence (integerStagePageCore f)

variable
  (hNeg : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((S.page 2 (by decide)).X pq))
  (hLow : ∀ pq : ℤ × ℤ, pq.2 < a → IsZero ((S.page 2 (by decide)).X pq))

/-- **The actual supported infinity is the literal ordinary image-step cokernel.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Assume $\mathrm{LocallySmall}_v(C)$, $\mathrm{WellPowered}_v(C)$,
$\mathrm{HasWidePullbacks}_v(C)$ and $\mathrm{HasCoproducts}_v(C)$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ be monomorphic with $F_{\bot}=0$.
For $f:\mathbb Z\to_o I$, put $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$
and $S=Y.\mathrm{spectralSequence}(\mathrm{integerStagePageCore}(f))$, starting at one.
Let $a,p,q\in\mathbb Z$ with $p\ge0$ and $q\ge a$.
Let $h_{\mathrm{Neg}}$ and $h_{\mathrm{Low}}$ mean actual page-two vanishing at
$p'<0$ and $q'<a$, respectively, and set
$R=2+\mathrm{Int.ofNat}(\mathrm{Int.toNat}(p+q-a))$.
Assume $h_{\mathrm{High}}:H^{p+q+1}(F_{f(-p-R)})=0$ and
$h_{\mathrm{Full}}:\mathrm{Epi}(F(f(-p+R-1)\to\top))$ for that actual complex map.

Let $C$ be abelian with the stated native infinity limit and colimit structures,
$I$ an endpoint preorder, $F$ monomorphic with $F_{\bot}=0$, $f:\mathbb Z\to I$
an order map, and $S$ its integer spectral sequence starting at one. Suppose the
actual page two is supported in $p\ge0$ and $q\ge a$. For such $p,q$, set
$n=p+q$ and $R=2+\max(n-a,0)$. If $H^{n+1}(F_{f(-p-R)})=0$ and the actual map
$F_{f(-p+R-1)}\to F_{\top}$ is epic, then
$$S_\infty(p,q)\cong
  \operatorname{coker}(\operatorname{im}(H^n(F_{f(-p-1)})\to H^n(F_{\top}))\to
    \operatorname{im}(H^n(F_{f(-p)})\to H^n(F_{\top}))).$$
Both the genuine finite-page comparison and the actual window grade are earned from
the displayed conditions and the original maps.

Source: derived here. -/
def integerSupportedOrdinaryInfinityGradeIso (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q)
    (hHigh : IsZero ((F.obj (f (-p - integerSupportedWindowPage a p q))).homology
      (p + q + 1)))
    (hFull : Epi (F.map (homOfLE
      (show f (-p + integerSupportedWindowPage a p q - 1) ≤ (⊤ : I) from le_top)))) :
    nativeInfinityPage S (p, q) ≅
      cokernel (ordinaryHomologyImageFiltrationStep F (p + q)
        (f.monotone (show -p - 1 ≤ -p by omega))) :=
  integerFirstStartSupportedInfinityIso S a hNeg hLow p q hp hq ≪≫
    integerStagePageOrdinaryImageGradeIso F hMono hBottom f
      (integerSupportedWindowPage a p q)
      (by have h := integerSupportedWindowPage_ge_two a p q; omega) p q hHigh hFull

/-- **The literal upper homology image reads the original genuine infinity.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Assume $\mathrm{LocallySmall}_v(C)$, $\mathrm{WellPowered}_v(C)$,
$\mathrm{HasWidePullbacks}_v(C)$ and $\mathrm{HasCoproducts}_v(C)$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ be monomorphic with $F_{\bot}=0$.
For $f:\mathbb Z\to_o I$, put $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$
and $S=Y.\mathrm{spectralSequence}(\mathrm{integerStagePageCore}(f))$, starting at one.
Let $a,p,q\in\mathbb Z$ with $p\ge0$ and $q\ge a$.
Let $h_{\mathrm{Neg}}$ and $h_{\mathrm{Low}}$ mean actual page-two vanishing at
$p'<0$ and $q'<a$, respectively, and set
$R=2+\mathrm{Int.ofNat}(\mathrm{Int.toNat}(p+q-a))$.
Assume $h_{\mathrm{High}}:H^{p+q+1}(F_{f(-p-R)})=0$ and
$h_{\mathrm{Full}}:\mathrm{Epi}(F(f(-p+R-1)\to\top))$ for that actual complex map.

Under the same $C,I,F,hMono,hBottom,f,a,hNeg,hLow,p,q,hHigh,hFull$, use the actual
finite-window image reader at $R=2+\max(p+q-a,0)$ followed by the inverse genuine
finite-page comparison. This gives a map
$$\operatorname{im}(H^{p+q}(F_{f(-p)})\to H^{p+q}(F_{\top}))\to S_\infty(p,q).$$

Source: derived here. -/
def integerSupportedOrdinaryInfinityImageReader (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q)
    (hHigh : IsZero ((F.obj (f (-p - integerSupportedWindowPage a p q))).homology
      (p + q + 1)))
    (hFull : Epi (F.map (homOfLE
      (show f (-p + integerSupportedWindowPage a p q - 1) ≤ (⊤ : I) from le_top)))) :
    image (ordinaryHomologyToTop F (p + q) (f (-p))) ⟶ nativeInfinityPage S (p, q) :=
  integerStagePageOrdinaryImageReader F hMono hBottom f
      (integerSupportedWindowPage a p q)
      (by have h := integerSupportedWindowPage_ge_two a p q; omega) p q hHigh hFull ≫
    (integerFirstStartSupportedInfinityIso S a hNeg hLow p q hp hq).inv

/-- **The original infinity reader has the literal image-step quotient characteristic.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Assume $\mathrm{LocallySmall}_v(C)$, $\mathrm{WellPowered}_v(C)$,
$\mathrm{HasWidePullbacks}_v(C)$ and $\mathrm{HasCoproducts}_v(C)$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ be monomorphic with $F_{\bot}=0$.
For $f:\mathbb Z\to_o I$, put $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$
and $S=Y.\mathrm{spectralSequence}(\mathrm{integerStagePageCore}(f))$, starting at one.
Let $a,p,q\in\mathbb Z$ with $p\ge0$ and $q\ge a$.
Let $h_{\mathrm{Neg}}$ and $h_{\mathrm{Low}}$ mean actual page-two vanishing at
$p'<0$ and $q'<a$, respectively, and set
$R=2+\mathrm{Int.ofNat}(\mathrm{Int.toNat}(p+q-a))$.
Assume $h_{\mathrm{High}}:H^{p+q+1}(F_{f(-p-R)})=0$ and
$h_{\mathrm{Full}}:\mathrm{Epi}(F(f(-p+R-1)\to\top))$ for that actual complex map.

Under the same $C,I,F,hMono,hBottom,f,a,hNeg,hLow,p,q,hHigh,hFull$, composing the
actual upper-image reader with the earned infinity grade isomorphism recovers
exactly the cokernel projection of the original ordinary image-filtration step.

Source: derived here. -/
theorem integerSupportedOrdinaryInfinityImageReader_grade
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q)
    (hHigh : IsZero ((F.obj (f (-p - integerSupportedWindowPage a p q))).homology
      (p + q + 1)))
    (hFull : Epi (F.map (homOfLE
      (show f (-p + integerSupportedWindowPage a p q - 1) ≤ (⊤ : I) from le_top)))) :
    integerSupportedOrdinaryInfinityImageReader F hMono hBottom f a hNeg hLow
        p q hp hq hHigh hFull ≫
      (integerSupportedOrdinaryInfinityGradeIso F hMono hBottom f a hNeg hLow
        p q hp hq hHigh hFull).hom =
      cokernel.π (ordinaryHomologyImageFiltrationStep F (p + q)
        (f.monotone (show -p - 1 ≤ -p by omega))) := by
  let e := integerFirstStartSupportedInfinityIso S a hNeg hLow p q hp hq
  let g := integerStagePageOrdinaryImageGradeIso F hMono hBottom f
    (integerSupportedWindowPage a p q)
    (by have h := integerSupportedWindowPage_ge_two a p q; omega) p q hHigh hFull
  let b := integerStagePageOrdinaryImageReader F hMono hBottom f
    (integerSupportedWindowPage a p q)
    (by have h := integerSupportedWindowPage_ge_two a p q; omega) p q hHigh hFull
  change (b ≫ e.inv) ≫ (e.hom ≫ g.hom) = _
  calc
    _ = b ≫ ((e.inv ≫ e.hom) ≫ g.hom) := by simp only [Category.assoc]
    _ = b ≫ g.hom := by rw [Iso.inv_hom_id, Category.id_comp]
    _ = _ := integerStagePageOrdinaryImageReader_grade F hMono hBottom f
      (integerSupportedWindowPage a p q)
      (by have h := integerSupportedWindowPage_ge_two a p q; omega) p q hHigh hFull

end CategoryTheory.Abelian.SpectralObject
