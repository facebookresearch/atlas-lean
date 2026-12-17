/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.FiniteInfinityOrdinaryHomology
public import MathlibExt.Algebra.Homology.SpectralObject.ComplexHomologyImageFiltration
import Mathlib.Tactic

/-!
# Finite genuine infinity has the literal ordinary homology image grade

Let $G:\operatorname{Fin}(l+1)\to\mathrm{CochainComplex}(C,\mathbb Z)$ be
monomorphic with $G_0=0$. The existing finite infinity theorem identifies its
original native infinity with a grade of ordinary top homology. The canonical
image comparisons replace the quotient-interval image objects by the literal
images of $H^n(G_i)\to H^n(G_l)$.

The resulting comparison is the cokernel of the actual adjacent image step.
Its upper-image reader uses the same original finite infinity reader and recovers
the actual cokernel projection, in every integer total degree.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.SpectralSequence

namespace CategoryTheory.Abelian.SpectralObject

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {l : ℕ} (G : Fin (l + 1) ⥤ CochainComplex C ℤ)
  (hMono : ∀ {i j : Fin (l + 1)} (f : i ⟶ j), Mono (G.map f))
  (hBottom : IsZero (G.obj (⊥ : Fin (l + 1))))

local notation "Y" => ofMonicComplexDiagram G hMono
local notation "S" => Y.spectralSequence (SpectralObject.coreE₂CohomologicalFin l)

/-- **Finite genuine infinity is the literal adjacent homology-image cokernel.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Assume $\mathrm{LocallySmall}_v(C)$, $\mathrm{WellPowered}_v(C)$,
$\mathrm{HasWidePullbacks}_v(C)$ and $\mathrm{HasCoproducts}_v(C)$.
Let $l\in\mathbb N$, $G:\mathrm{Fin}(l+1)\to\mathrm{CochainComplex}(C,\mathbb Z)$
be monomorphic with $G_0=0$, $n\in\mathbb Z$ and $q:\mathrm{Fin}(l)$.
Put $Y=\mathrm{ofMonicComplexDiagram}(G,h_{\mathrm{Mono}})$ and
$S=Y.\mathrm{spectralSequence}(\mathrm{coreE}_2^{\mathrm{Fin}}(l))$.
The actual adjacent cuts are $q.\mathrm{castSucc}$ and $q.\mathrm{succ}$;
the infinity coordinate is $(n-\mathrm{Int.ofNat}(q.\mathrm{val}),q)$.

Let $C$ be abelian with the stated infinity limit and colimit structures,
$G:\operatorname{Fin}(l+1)\to\mathrm{CochainComplex}(C,\mathbb Z)$ monomorphic
with $G_0=0$, $n\in\mathbb Z$ and $q\in\operatorname{Fin}(l)$. Then
$$S_\infty(n-q,q)\cong
  \operatorname{coker}(\operatorname{im}(H^n(G_q)\to H^n(G_l))\to
    \operatorname{im}(H^n(G_{q+1})\to H^n(G_l))).$$
The finite native infinity and the actual original diagram are unchanged.

Source: derived here. -/
def finiteInfinityActualImageGradeIso (n : ℤ) (q : Fin l) :
    nativeInfinityPage S (n - q.val, q) ≅
      cokernel (ordinaryHomologyImageFiltrationStep G n (finitePage_adjacentCut q)) :=
  finiteFilteredComplexInfinityGradeIso G hMono hBottom n q ≪≫
    (FilteredObject.gradedPieceFunctor (homOfLE (finitePage_adjacentCut q))).mapIso
      (filteredComplexOrdinaryActualImageIso G hMono hBottom n)

/-- **The literal upper homology image reads the same finite native infinity.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Assume $\mathrm{LocallySmall}_v(C)$, $\mathrm{WellPowered}_v(C)$,
$\mathrm{HasWidePullbacks}_v(C)$ and $\mathrm{HasCoproducts}_v(C)$.
Let $l\in\mathbb N$, $G:\mathrm{Fin}(l+1)\to\mathrm{CochainComplex}(C,\mathbb Z)$
be monomorphic with $G_0=0$, $n\in\mathbb Z$ and $q:\mathrm{Fin}(l)$.
Put $Y=\mathrm{ofMonicComplexDiagram}(G,h_{\mathrm{Mono}})$ and
$S=Y.\mathrm{spectralSequence}(\mathrm{coreE}_2^{\mathrm{Fin}}(l))$.
The actual adjacent cuts are $q.\mathrm{castSucc}$ and $q.\mathrm{succ}$;
the infinity coordinate is $(n-\mathrm{Int.ofNat}(q.\mathrm{val}),q)$.

For the same $C,l,G,hMono,hBottom,n,q$, map the actual image of
$H^n(G_{q+1})\to H^n(G_l)$ through the inverse original image comparison,
then through the existing finite infinity reader at $(n-q,q)$.

Source: derived here. -/
def finiteInfinityActualImageReader (n : ℤ) (q : Fin l) :
    image (ordinaryHomologyToTop G n q.succ) ⟶ nativeInfinityPage S (n - q.val, q) :=
  (filteredComplexActualImageTermIso G hMono hBottom n q.succ).inv ≫
    finiteFilteredComplexInfinityReader G hMono hBottom n q

/-- **The actual finite infinity reader recovers the adjacent image quotient projection.**
Let $C:\mathrm{Type}_u$ be abelian, with morphisms in universe $v$.
Assume $\mathrm{LocallySmall}_v(C)$, $\mathrm{WellPowered}_v(C)$,
$\mathrm{HasWidePullbacks}_v(C)$ and $\mathrm{HasCoproducts}_v(C)$.
Let $l\in\mathbb N$, $G:\mathrm{Fin}(l+1)\to\mathrm{CochainComplex}(C,\mathbb Z)$
be monomorphic with $G_0=0$, $n\in\mathbb Z$ and $q:\mathrm{Fin}(l)$.
Put $Y=\mathrm{ofMonicComplexDiagram}(G,h_{\mathrm{Mono}})$ and
$S=Y.\mathrm{spectralSequence}(\mathrm{coreE}_2^{\mathrm{Fin}}(l))$.
The actual adjacent cuts are $q.\mathrm{castSucc}$ and $q.\mathrm{succ}$;
the infinity coordinate is $(n-\mathrm{Int.ofNat}(q.\mathrm{val}),q)$.

For the same $C,l,G,hMono,hBottom,n,q$, the actual upper-image reader followed by
the earned finite infinity grade isomorphism equals the literal cokernel projection
of the original adjacent ordinary homology-image step $q\to q+1$.

Source: derived here. -/
theorem finiteInfinityActualImageReader_grade (n : ℤ) (q : Fin l) :
    finiteInfinityActualImageReader G hMono hBottom n q ≫
        (finiteInfinityActualImageGradeIso G hMono hBottom n q).hom =
      cokernel.π (ordinaryHomologyImageFiltrationStep G n (finitePage_adjacentCut q)) := by
  let e := filteredComplexOrdinaryActualImageIso G hMono hBottom n
  let θ := (FilteredObject.gradedPieceFunctor
    (homOfLE (finitePage_adjacentCut q))).mapIso e
  let r := finiteFilteredComplexInfinityReader G hMono hBottom n q
  let s := finiteFilteredComplexInfinityGradeIso G hMono hBottom n q
  let j := filteredComplexActualImageTermIso G hMono hBottom n q.succ
  have hπ : cokernel.π ((filteredComplexOrdinaryHomology G hMono hBottom n).
      filtration.diagram.map (homOfLE (finitePage_adjacentCut q))) ≫ θ.hom =
    j.hom ≫ cokernel.π
      (ordinaryHomologyImageFiltrationStep G n (finitePage_adjacentCut q)) := by
    change cokernel.π ((filteredComplexOrdinaryHomology G hMono hBottom n).
        filtration.diagram.map (homOfLE (finitePage_adjacentCut q))) ≫
        FilteredObject.gradedPieceMap (homOfLE (finitePage_adjacentCut q)) e.hom =
      e.hom.natTrans.app q.succ ≫
        cokernel.π ((ordinaryHomologyImageFilteredObject G n).
          filtration.diagram.map (homOfLE (finitePage_adjacentCut q)))
    exact FilteredObject.gradedPieceMap_π (homOfLE (finitePage_adjacentCut q)) e.hom
  change (j.inv ≫ r) ≫ (s.hom ≫ θ.hom) = _
  calc
    _ = j.inv ≫ ((r ≫ s.hom) ≫ θ.hom) := by simp only [Category.assoc]
    _ = j.inv ≫ (cokernel.π ((filteredComplexOrdinaryHomology G hMono hBottom n).
        filtration.diagram.map (homOfLE (finitePage_adjacentCut q))) ≫ θ.hom) := by
      rw [finiteFilteredComplexInfinityReader_grade]
    _ = j.inv ≫ (j.hom ≫ cokernel.π
        (ordinaryHomologyImageFiltrationStep G n (finitePage_adjacentCut q))) := by rw [hπ]
    _ = (j.inv ≫ j.hom) ≫ cokernel.π
        (ordinaryHomologyImageFiltrationStep G n (finitePage_adjacentCut q)) :=
      (Category.assoc _ _ _).symm
    _ = _ := by rw [Iso.inv_hom_id, Category.id_comp]

end CategoryTheory.Abelian.SpectralObject
