/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.FiniteFilteredComplexAbutment
public import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.Tactic

/-!
# The literal homology images of a complex diagram and their stable interval quotient

For a diagram $F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ with a top index, the
actual maps $H^n(F_i)\to H^n(F_{\top})$ form an image filtration on ordinary top
homology. Its transition maps are induced by the original diagram arrows.

If $F$ is monomorphic and $F_{\bot}=0$, the bottom-to-cut quotient is canonically
$F_i$. These quotient isomorphisms identify the spectral object's image terms with
the literal ordinary homology images. The comparison commutes with every transition
and every inclusion into $H^n(F_{\top})$. It then identifies the stable interval with
the cokernel of the actual ordinary image-filtration step.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Abelian.SpectralObject

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I]

section Bottom

variable [OrderBot I] (F : I ⥤ CochainComplex C ℤ)
  (hBottom : IsZero (F.obj (⊥ : I)))

/-- **The actual bottom-to-cut quotient is the original cut complex.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom, $F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$,
and let $h_{\bot}$ mean $F_{\bot}=0$.
Fix the original cut $i\in I$.

For abelian $C$, a preorder $I$ with bottom, a diagram $F$, $F_{\bot}=0$ and $i\in I$,
the canonical quotient satisfies $\operatorname{coker}(F_{\bot}\to F_i)\cong F_i$.
It is obtained from the actual zero source map and the zero-map cokernel comparison.

Source: derived here. -/
def complexBottomCutIso (i : I) :
    cokernel (F.map (homOfLE (show (⊥ : I) ≤ i from bot_le))) ≅ F.obj i :=
  cokernelIsoOfEq (hBottom.eq_zero_of_src _) ≪≫ cokernelZeroIsoTarget

/-- **The cut quotient comparison reads the original quotient projection as identity.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom, $F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$,
and let $h_{\bot}$ mean $F_{\bot}=0$.
Fix the original cut $i\in I$.

For the same $C,I,F,hBottom,i$, write $\mu_i$ for the comparison above and $\pi_i$
for the actual cokernel projection. Then $\pi_i\mu_i=1_{F_i}$.

Source: derived here. -/
theorem complexBottomCutIso_π (i : I) :
    cokernel.π (F.map (homOfLE (show (⊥ : I) ≤ i from bot_le))) ≫
        (complexBottomCutIso F hBottom i).hom = 𝟙 (F.obj i) := by
  change cokernel.π (F.map (homOfLE (show (⊥ : I) ≤ i from bot_le))) ≫
      (cokernelIsoOfEq (hBottom.eq_zero_of_src _)).hom ≫
        cokernelZeroIsoTarget.hom = _
  rw [← Category.assoc, π_comp_cokernelIsoOfEq_hom,
    ← cokernelZeroIsoTarget_inv, Iso.inv_hom_id]

/-- **The original cut quotient comparisons are natural in the diagram arrows.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom, $F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$,
and let $h_{\bot}$ mean $F_{\bot}=0$.
Fix the actual arrow $g:i\to j$ of the original diagram.

For the same $C,I,F,hBottom$ and $f:i\to j$, let $v_f$ be the quotient map induced
by identity on bottom and the actual arrow $f$. Then $v_f\mu_j=\mu_iF(f)$.

Source: derived here. -/
theorem complexBottomCutIso_naturality {i j : I} (f : i ⟶ j) :
    (intervalQuotientFunctor F).map
        (homMk₁ (𝟙 (⊥ : I)) f (by subsingleton) :
          mk₁ (homOfLE (show (⊥ : I) ≤ i from bot_le)) ⟶
            mk₁ (homOfLE (show (⊥ : I) ≤ j from bot_le))) ≫
        (complexBottomCutIso F hBottom j).hom =
      (complexBottomCutIso F hBottom i).hom ≫ F.map f := by
  let α : mk₁ (homOfLE (show (⊥ : I) ≤ i from bot_le)) ⟶
      mk₁ (homOfLE (show (⊥ : I) ≤ j from bot_le)) :=
    homMk₁ (𝟙 (⊥ : I)) f (by subsingleton)
  let v := (intervalQuotientFunctor F).map α
  have hπ : cokernel.π (F.map (homOfLE (show (⊥ : I) ≤ i from bot_le))) ≫ v =
      F.map f ≫ cokernel.π (F.map (homOfLE (show (⊥ : I) ≤ j from bot_le))) :=
    intervalQuotientFunctor_π_map F α
  apply (cancel_epi (cokernel.π
    (F.map (homOfLE (show (⊥ : I) ≤ i from bot_le))))).1
  have hL : cokernel.π (F.map (homOfLE (show (⊥ : I) ≤ i from bot_le))) ≫
      (v ≫ (complexBottomCutIso F hBottom j).hom) = F.map f := by
    calc
      _ = (cokernel.π (F.map (homOfLE (show (⊥ : I) ≤ i from bot_le))) ≫ v) ≫
          (complexBottomCutIso F hBottom j).hom := (Category.assoc _ _ _).symm
      _ = (F.map f ≫ cokernel.π
          (F.map (homOfLE (show (⊥ : I) ≤ j from bot_le)))) ≫
            (complexBottomCutIso F hBottom j).hom := by rw [hπ]
      _ = F.map f ≫ (cokernel.π
          (F.map (homOfLE (show (⊥ : I) ≤ j from bot_le))) ≫
            (complexBottomCutIso F hBottom j).hom) := Category.assoc _ _ _
      _ = F.map f := by rw [complexBottomCutIso_π, Category.comp_id]
  have hR : cokernel.π (F.map (homOfLE (show (⊥ : I) ≤ i from bot_le))) ≫
      ((complexBottomCutIso F hBottom i).hom ≫ F.map f) = F.map f := by
    rw [← Category.assoc, complexBottomCutIso_π, Category.id_comp]
  exact hL.trans hR.symm

end Bottom

section Images

variable [OrderTop I] (F : I ⥤ CochainComplex C ℤ)

/-- **The original map from a cut complex to top homology.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with top and
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ arbitrary; fix $n\in\mathbb Z$.
Fix the original cut $i\in I$.

For abelian $C$, a preorder $I$ with top, any complex diagram $F$, $n\in\mathbb Z$
and $i\in I$, use the actual homology map $a_i=H^n(F(i\to\top))$.

Source: derived here. -/
def ordinaryHomologyToTop (n : ℤ) (i : I) :
    (F.obj i).homology n ⟶ (F.obj (⊤ : I)).homology n :=
  homologyMap (F.map (homOfLE (show i ≤ (⊤ : I) from le_top))) n

/-- **The literal ordinary homology image step.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with top and
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ arbitrary; fix $n\in\mathbb Z$.
Fix the actual cuts $i\le j$.

For the same $C,I,F,n$ and $i\le j$, the original diagram arrow induces
$$\operatorname{im}(a_i)\longrightarrow\operatorname{im}(a_j).$$
The image square uses $H^n(F(i\to j))$ on the source and identity on $H^n(F_{\top})$.

Source: derived here. -/
def ordinaryHomologyImageFiltrationStep (n : ℤ) {i j : I} (h : i ≤ j) :
    image (ordinaryHomologyToTop F n i) ⟶ image (ordinaryHomologyToTop F n j) :=
  image.map (Arrow.homMk' (f := ordinaryHomologyToTop F n i)
    (g := ordinaryHomologyToTop F n j) (homologyMap (F.map (homOfLE h)) n) (𝟙 _) (by
      dsimp only [ordinaryHomologyToTop]
      rw [Category.comp_id, ← homologyMap_comp, ← F.map_comp]
      congr 1
      exact F.congr_map (Subsingleton.elim _ _)))

/-- **Every ordinary image step retains the original embedding into top homology.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with top and
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ arbitrary; fix $n\in\mathbb Z$.
Fix the actual cuts $i\le j$.

For the same $C,I,F,n,i\le j$, if $b_{i,j}$ is the actual image step, then
$$b_{i,j}\,\iota_{a_j}=\iota_{a_i}.$$

Source: derived here. -/
theorem ordinaryHomologyImageFiltrationStep_ι (n : ℤ) {i j : I} (h : i ≤ j) :
    ordinaryHomologyImageFiltrationStep F n h ≫ image.ι (ordinaryHomologyToTop F n j) =
      image.ι (ordinaryHomologyToTop F n i) := by
  dsimp only [ordinaryHomologyImageFiltrationStep]
  rw [image.map_homMk'_ι, Category.comp_id]

/-- **The actual homology images form a filtration of ordinary top homology.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with top and
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ arbitrary; fix $n\in\mathbb Z$.

For the same $C,I,F,n$, filter $H^n(F_{\top})$ at $i$ by the literal subobject
$\operatorname{im}(H^n(F_i)\to H^n(F_{\top}))$. Every transition is the actual
image step of the original diagram.

Source: derived here. -/
def ordinaryHomologyImageFilteredObject (n : ℤ) : FilteredObject C I where
  X := (F.obj (⊤ : I)).homology n
  filtration.toMonoOver :=
    { obj i := MonoOver.mk (image.ι (ordinaryHomologyToTop F n i))
      map f := MonoOver.homMk (ordinaryHomologyImageFiltrationStep F n (leOfHom f))
        (ordinaryHomologyImageFiltrationStep_ι F n (leOfHom f))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }

end Images

section Comparisons

variable [OrderBot I] [OrderTop I] (F : I ⥤ CochainComplex C ℤ)
  (hMono : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f))
  (hBottom : IsZero (F.obj (⊥ : I)))

local notation "Y" => ofMonicComplexDiagram F hMono

/-- **The original spectral cut object is the ordinary homology of the same cut.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Fix the original cut $i\in I$.

For the same abelian $C$, endpoint preorder $I$, monic diagram $F$, zero bottom,
$n\in\mathbb Z$ and $i\in I$, the actual quotient comparison gives
$$H_Y^n(\bot\to i)\cong H^n(F_i).$$

Source: derived here. -/
def filteredComplexCutHomologyIso (n : ℤ) (i : I) :
    Y.stableIntervalStep n i ≅ (F.obj i).homology n :=
  (homologyFunctor C (.up ℤ) n).mapIso (complexBottomCutIso F hBottom i)

/-- **The cut homology comparison commutes with the original map to top.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Fix the original cut $i\in I$.

For the same $C,I,F,hMono,hBottom,n,i$, let $\mu_i$ be the cut comparison and
$\mu_{\top}$ the full-interval comparison. The original maps satisfy
$$\mu_i\,H^n(F(i\to\top))
  =H_Y^n((\bot,i)\to(\bot,\top))\,\mu_{\top}.$$

Source: derived here. -/
theorem filteredComplexCutHomologyIso_to_top (n : ℤ) (i : I) :
    (filteredComplexCutHomologyIso F hMono hBottom n i).hom ≫
        ordinaryHomologyToTop F n i =
      Y.stableIntervalStepToAbutment n i ≫
        (filteredComplexAbutmentIso F hMono hBottom n).hom := by
  change homologyMap (complexBottomCutIso F hBottom i).hom n ≫
      homologyMap (F.map (stableIntervalRight i)) n =
    homologyMap ((intervalQuotientFunctor F).map
      (homMk₁ (𝟙 (⊥ : I)) (stableIntervalRight i) (by subsingleton))) n ≫
      homologyMap (complexBottomCutIso F hBottom (⊤ : I)).hom n
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (fun g => homologyMap g n)
    (complexBottomCutIso_naturality F hBottom (stableIntervalRight i)).symm

/-- **The original spectral image is canonically the literal ordinary homology image.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Fix the original cut $i\in I$.

For the same $C,I,F,hMono,hBottom,n,i$, the cut and full quotient comparisons induce
$$\operatorname{im}(H_Y^n(\bot\to i)\to H_Y^n(\bot\to\top))
  \cong\operatorname{im}(H^n(F_i)\to H^n(F_{\top})).$$
The isomorphism is the native image functor applied to the original commuting
square of quotient isomorphisms.

Source: derived here. -/
def filteredComplexActualImageTermIso (n : ℤ) (i : I) :
    image (Y.stableIntervalStepToAbutment n i) ≅ image (ordinaryHomologyToTop F n i) :=
  (im (C := C)).mapIso (Arrow.isoMk
    (filteredComplexCutHomologyIso F hMono hBottom n i)
    (filteredComplexAbutmentIso F hMono hBottom n)
    (filteredComplexCutHomologyIso_to_top F hMono hBottom n i))

/-- **The actual image comparison preserves its inclusion into ordinary top homology.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Fix the original cut $i\in I$.

For the same $C,I,F,hMono,hBottom,n,i$, if $e_i$ is the image comparison, then
$$e_i\,\iota_{H^n(F_i)\to H^n(F_{\top})}
  =\iota_{H_Y^n(\bot\to i)\to H_Y^n(\bot\to\top)}\,\mu_{\top}.$$

Source: derived here. -/
theorem filteredComplexActualImageTermIso_ι (n : ℤ) (i : I) :
    (filteredComplexActualImageTermIso F hMono hBottom n i).hom ≫
        image.ι (ordinaryHomologyToTop F n i) =
      image.ι (Y.stableIntervalStepToAbutment n i) ≫
        (filteredComplexAbutmentIso F hMono hBottom n).hom := by
  change image.map (Arrow.isoMk
      (filteredComplexCutHomologyIso F hMono hBottom n i)
      (filteredComplexAbutmentIso F hMono hBottom n)
      (filteredComplexCutHomologyIso_to_top F hMono hBottom n i)).hom ≫
      image.ι (ordinaryHomologyToTop F n i) = _
  exact image.map_ι _

/-- **The actual image comparisons commute with every original filtration step.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Fix the actual cuts $i\le j$.

For the same $C,I,F,hMono,hBottom,n$ and $i\le j$, write $b_{i,j}$ for the literal
ordinary image step. The original spectral image map satisfies
$$\operatorname{stableImageMap}_{i,j}\,e_j=e_i\,b_{i,j}.$$

Source: derived here. -/
theorem filteredComplexActualImageTermIso_naturality (n : ℤ) {i j : I} (h : i ≤ j) :
    Y.stableIntervalImageMap n h ≫
        (filteredComplexActualImageTermIso F hMono hBottom n j).hom =
      (filteredComplexActualImageTermIso F hMono hBottom n i).hom ≫
        ordinaryHomologyImageFiltrationStep F n h := by
  apply (cancel_mono (image.ι (ordinaryHomologyToTop F n j))).1
  calc
    _ = Y.stableIntervalImageMap n h ≫
        ((filteredComplexActualImageTermIso F hMono hBottom n j).hom ≫
          image.ι (ordinaryHomologyToTop F n j)) := Category.assoc _ _ _
    _ = Y.stableIntervalImageMap n h ≫
        (image.ι (Y.stableIntervalStepToAbutment n j) ≫
          (filteredComplexAbutmentIso F hMono hBottom n).hom) := by
      rw [filteredComplexActualImageTermIso_ι]
    _ = (Y.stableIntervalImageMap n h ≫ image.ι (Y.stableIntervalStepToAbutment n j)) ≫
        (filteredComplexAbutmentIso F hMono hBottom n).hom := (Category.assoc _ _ _).symm
    _ = image.ι (Y.stableIntervalStepToAbutment n i) ≫
        (filteredComplexAbutmentIso F hMono hBottom n).hom := by
      rw [Y.stableIntervalImageMap_comp_ι]
    _ = (filteredComplexActualImageTermIso F hMono hBottom n i).hom ≫
        image.ι (ordinaryHomologyToTop F n i) :=
      (filteredComplexActualImageTermIso_ι F hMono hBottom n i).symm
    _ = (filteredComplexActualImageTermIso F hMono hBottom n i).hom ≫
        (ordinaryHomologyImageFiltrationStep F n h ≫
          image.ι (ordinaryHomologyToTop F n j)) := by
      rw [ordinaryHomologyImageFiltrationStep_ι]
    _ = _ := (Category.assoc _ _ _).symm

/-- **The original ordinary filtration is the literal homology-image filtration.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.

For the same $C,I,F,hMono,hBottom,n$, the pointwise image comparisons give an
isomorphism of filtered objects on the actual $H^n(F_{\top})$. Its underlying map
is identity, and each component is the image comparison $e_i$ above.

Source: derived here. -/
def filteredComplexOrdinaryActualImageIso (n : ℤ) :
    filteredComplexOrdinaryHomology F hMono hBottom n ≅
      ordinaryHomologyImageFilteredObject F n :=
  FilteredObject.isoMk (Iso.refl _) (fun i =>
    filteredComplexActualImageTermIso F hMono hBottom n i) (fun i => by
      change (filteredComplexActualImageTermIso F hMono hBottom n i).hom ≫
          image.ι (ordinaryHomologyToTop F n i) =
        (image.ι (Y.stableIntervalStepToAbutment n i) ≫
          (filteredComplexAbutmentIso F hMono hBottom n).hom) ≫ 𝟙 _
      rw [Category.comp_id, filteredComplexActualImageTermIso_ι])

/-- **The stable interval is the cokernel of the actual ordinary image step.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Fix the actual cuts $i\le j$.

For the same $C,I,F,hMono,hBottom,n$ and $i\le j$, the original stable interval is
$$\operatorname{coker}\bigl(
  \operatorname{im}(H^n(F_i)\to H^n(F_{\top}))\to
  \operatorname{im}(H^n(F_j)\to H^n(F_{\top}))\bigr).$$
The comparison uses the original native stable image quotient and the two actual
image-term isomorphisms, with their original transition square.

Source: derived here. -/
def filteredComplexStableActualImageGradeIso (n : ℤ) {i j : I} (h : i ≤ j) :
    Y.stableIntervalObj n h ≅ cokernel (ordinaryHomologyImageFiltrationStep F n h) :=
  Y.stableIntervalImageCokernelIso n h ≪≫
    cokernel.mapIso (Y.stableIntervalImageMap n h)
      (ordinaryHomologyImageFiltrationStep F n h)
      (filteredComplexActualImageTermIso F hMono hBottom n i)
      (filteredComplexActualImageTermIso F hMono hBottom n j)
      (filteredComplexActualImageTermIso_naturality F hMono hBottom n h)

/-- **The actual image at the upper cut has its original stable interval reader.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Fix the actual cuts $i\le j$.

For the same $C,I,F,hMono,hBottom,n,i\le j$, use the actual inverse image comparison
followed by the original stable-image quotient map:
$$\operatorname{im}(H^n(F_j)\to H^n(F_{\top}))\longrightarrow E_Y^n(\bot,i,j,\top).$$

Source: derived here. -/
def filteredComplexActualImageToStable (n : ℤ) {i j : I} (h : i ≤ j) :
    image (ordinaryHomologyToTop F n j) ⟶ Y.stableIntervalObj n h :=
  (filteredComplexActualImageTermIso F hMono hBottom n j).inv ≫
    Y.stableIntervalImageToStable n h

/-- **The actual stable reader recovers the literal cokernel projection.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Let $I:\mathrm{Type}_w$ be a preorder with bottom and top. Let
$F:I\to\mathrm{CochainComplex}(C,\mathbb Z)$ have every $F(g)$ monic and $F_{\bot}=0$.
Set $Y=\mathrm{ofMonicComplexDiagram}(F,h_{\mathrm{Mono}})$ and fix $n\in\mathbb Z$.
Fix the actual cuts $i\le j$.

For the same $C,I,F,hMono,hBottom,n,i\le j$, compose the actual image-to-stable reader
with the earned grade isomorphism. The result is precisely the original cokernel
projection of the literal ordinary image-filtration step.

Source: derived here. -/
theorem filteredComplexActualImageToStable_grade (n : ℤ) {i j : I} (h : i ≤ j) :
    filteredComplexActualImageToStable F hMono hBottom n h ≫
        (filteredComplexStableActualImageGradeIso F hMono hBottom n h).hom =
      cokernel.π (ordinaryHomologyImageFiltrationStep F n h) := by
  let e := cokernel.mapIso (Y.stableIntervalImageMap n h)
    (ordinaryHomologyImageFiltrationStep F n h)
    (filteredComplexActualImageTermIso F hMono hBottom n i)
    (filteredComplexActualImageTermIso F hMono hBottom n j)
    (filteredComplexActualImageTermIso_naturality F hMono hBottom n h)
  have hπ : cokernel.π (Y.stableIntervalImageMap n h) ≫ e.hom =
      (filteredComplexActualImageTermIso F hMono hBottom n j).hom ≫
        cokernel.π (ordinaryHomologyImageFiltrationStep F n h) := by
    simp only [e, cokernel.mapIso_hom, cokernel.map, cokernel.π_desc]
  change ((filteredComplexActualImageTermIso F hMono hBottom n j).inv ≫
      Y.stableIntervalImageToStable n h) ≫
      ((Y.stableIntervalImageCokernelIso n h).hom ≫ e.hom) = _
  calc
    _ = (filteredComplexActualImageTermIso F hMono hBottom n j).inv ≫
        ((Y.stableIntervalImageToStable n h ≫
          (Y.stableIntervalImageCokernelIso n h).hom) ≫ e.hom) := by
      simp only [Category.assoc]
    _ = (filteredComplexActualImageTermIso F hMono hBottom n j).inv ≫
        (cokernel.π (Y.stableIntervalImageMap n h) ≫ e.hom) := by
      rw [Y.stableIntervalImageToStable_comp_iso_hom]
    _ = (filteredComplexActualImageTermIso F hMono hBottom n j).inv ≫
        ((filteredComplexActualImageTermIso F hMono hBottom n j).hom ≫
          cokernel.π (ordinaryHomologyImageFiltrationStep F n h)) := by rw [hπ]
    _ = ((filteredComplexActualImageTermIso F hMono hBottom n j).inv ≫
        (filteredComplexActualImageTermIso F hMono hBottom n j).hom) ≫
          cokernel.π (ordinaryHomologyImageFiltrationStep F n h) :=
      (Category.assoc _ _ _).symm
    _ = _ := by rw [Iso.inv_hom_id, Category.id_comp]

end Comparisons

end CategoryTheory.Abelian.SpectralObject
