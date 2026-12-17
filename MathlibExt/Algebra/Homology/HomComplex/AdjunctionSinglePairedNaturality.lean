/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.SingleCocycleKernelPairedMaps
public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionSingleCohomology

/-!
**Paired naturality of the actual single-target adjoint cocycle quotient.**

For an additive adjunction $F\dashv G$, a source-complex map $\phi:L\to K$
and a coefficient map $g:Y\to Y'$, the actual single-target cocycle and class
adjunctions intertwine precomposition by $F(\phi)$ and postcomposition by $g$
with precomposition by $\phi$ and postcomposition by $G(g)$.

The source and coefficient maps may be noninvertible. The proof uses their
actual incoming-kernel maps and the native Hom adjunction naturalities,
without an expected class isomorphism or global exactness hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
  (adj : F ⊣ G) {K L : CochainComplex C ℤ} {Y Y' : D}

/-- **Paired source and coefficient naturality on actual cocycles.**

For $p+n=q$, $p'+1=p$, $\phi:L\to K$, $g:Y\to Y'$ and a cocycle
$z:F(K)\to Y[q]$, taking its adjoint after both maps agrees with applying
$\phi$ and $G(g)$ to its adjoint cocycle. Every map acts on its original component.

Source: derived here.
-/
theorem adjunctionSingleTargetCocycleAddEquiv_paired
    (φ : L ⟶ K) (g : Y ⟶ Y') (p' p q n : ℤ)
    (h : p + n = q) (hp : p' + 1 = p)
    (z : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) ((singleFunctor D q).obj Y) n) :
    adjunctionSingleTargetCocycleAddEquiv adj L Y' p' p q n h hp
      ((z.precomp ((F.mapHomologicalComplex (.up ℤ)).map φ)).postcomp
        ((singleFunctor D q).map g)) =
      ((adjunctionSingleTargetCocycleAddEquiv adj K Y p' p q n h hp z).precomp φ).postcomp
        ((singleFunctor C q).map (G.map g)) := by
  apply (singleTargetCocycleKernelAddEquiv L (G.obj Y') p' p q n h hp).injective
  apply Subtype.ext
  rw [adjunctionSingleTargetCocycleAddEquiv_kernel,
    singleTargetCocycleKernelAddEquiv_paired, singleTargetCocycleKernelAddEquiv_paired]
  simp only [singleTargetCyclePairedMap_coe, adjunctionSingleTargetCocycleAddEquiv_kernel]
  change adj.homEquiv (L.X p) Y'
      ((F.map (φ.f p) ≫
        (singleTargetCocycleKernelAddEquiv ((F.mapHomologicalComplex (.up ℤ)).obj K)
          Y p' p q n h hp z).1) ≫ g) =
    (φ.f p ≫ adj.homEquiv (K.X p) Y
      (singleTargetCocycleKernelAddEquiv ((F.mapHomologicalComplex (.up ℤ)).obj K)
        Y p' p q n h hp z).1) ≫ G.map g
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left]

/-- **Paired naturality on the actual quotient of cocycles.**

For $p+n=q$, $p'+1=p$, $p+1=p''$, $\phi:L\to K$ and $g:Y\to Y'$,
the class adjunction commutes with the paired source-complex and coefficient maps.
Its statement uses the existing precomposition and postcomposition maps of cohomology classes.

Source: derived here.
-/
theorem adjunctionSingleTargetClassAddEquiv_paired
    (φ : L ⟶ K) (g : Y ⟶ Y') (p' p p'' q n : ℤ)
    (h : p + n = q) (hp : p' + 1 = p) (hp'' : p + 1 = p'')
    (e : CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((singleFunctor D q).obj Y) n) :
    adjunctionSingleTargetClassAddEquiv adj L Y' p' p p'' q n h hp hp''
      (CohomologyClass.postcompMap ((singleFunctor D q).map g)
        (CohomologyClass.precompMap ((F.mapHomologicalComplex (.up ℤ)).map φ) e)) =
      CohomologyClass.postcompMap ((singleFunctor C q).map (G.map g))
        (CohomologyClass.precompMap φ
          (adjunctionSingleTargetClassAddEquiv adj K Y p' p p'' q n h hp hp'' e)) := by
  obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective e
  change adjunctionSingleTargetClassMap adj L Y' p' p p'' q n h hp hp'' _ =
    CohomologyClass.postcompMap _ (CohomologyClass.precompMap φ
      (adjunctionSingleTargetClassMap adj K Y p' p p'' q n h hp hp'' _))
  rw [CohomologyClass.precompMap_mk, CohomologyClass.postcompMap_mk,
    adjunctionSingleTargetClassMap_mk, adjunctionSingleTargetClassMap_mk,
    CohomologyClass.precompMap_mk, CohomologyClass.postcompMap_mk,
    adjunctionSingleTargetCocycleAddEquiv_paired]

/-- **Canonical single-zero paired naturality in every integer degree.**

For $n\in\mathbb Z$, use the original single-zero indices $p=-n$,
$p'=-n-1$ and $p''=-n+1$. The corresponding class adjunction is natural
simultaneously in $\phi:L\to K$ and $g:Y\to Y'$.

Source: derived here.
-/
theorem adjunctionSingleZeroClassAddEquiv_paired
    (φ : L ⟶ K) (g : Y ⟶ Y') (n : ℤ)
    (e : CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((singleFunctor D 0).obj Y) n) :
    adjunctionSingleZeroClassAddEquiv adj L Y' n
      (CohomologyClass.postcompMap ((singleFunctor D 0).map g)
        (CohomologyClass.precompMap ((F.mapHomologicalComplex (.up ℤ)).map φ) e)) =
      CohomologyClass.postcompMap ((singleFunctor C 0).map (G.map g))
        (CohomologyClass.precompMap φ (adjunctionSingleZeroClassAddEquiv adj K Y n e)) :=
  adjunctionSingleTargetClassAddEquiv_paired adj φ g (-n - 1) (-n) (-n + 1) 0 n
    (by omega) (by omega) (by omega) e

end CochainComplex.HomComplex
