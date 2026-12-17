/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionSinglePairedNaturality

/-!
**Composition of distinct additive adjunctions on single-target cocycles and classes.**

Let $F_1\dashv G_1:C\rightleftarrows D$ and
$F_2\dashv G_2:D\rightleftarrows E$ be additive adjunctions.
The composite left adjoint is $F_2\circ F_1$ and the composite right adjoint
is $G_1\circ G_2$. On a single-target cocycle, its adjoint is obtained by
taking the $F_2\dashv G_2$ adjoint first and then the $F_1\dashv G_1$ adjoint.

The input is precomposed by the native comparison of the iterated and composite
mapped complexes. The actual kernel component is the composite Hom adjunction,
so the same identity holds on the native quotient by outgoing differential images.
Neither adjunction is assumed exact.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [HasZeroObject E]
  {F₁ : C ⥤ D} {G₁ : D ⥤ C} [F₁.Additive]
  {F₂ : D ⥤ E} {G₂ : E ⥤ D} [F₂.Additive]
  (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (K : CochainComplex C ℤ) (Y : E)

/-- **Composite adjunction on the actual single-target cocycle.**

For $p+n=q$ and $p'+1=p$, the adjoint cocycle under
$(F_2\circ F_1)\dashv(G_1\circ G_2)$ equals the iterated adjoint cocycle.
The source precomposition is the native mapped-complex comparison; its component is identity.

Source: derived here.
-/
theorem adjunctionSingleTargetCocycleAddEquiv_comp
    (p' p q n : ℤ) (h : p + n = q) (hp : p' + 1 = p)
    (z : Cocycle (((F₁ ⋙ F₂).mapHomologicalComplex (.up ℤ)).obj K)
      ((singleFunctor E q).obj Y) n) :
    let I := (Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).app K
    adjunctionSingleTargetCocycleAddEquiv (adj₁.comp adj₂) K Y p' p q n h hp z =
      adjunctionSingleTargetCocycleAddEquiv adj₁ K (G₂.obj Y) p' p q n h hp
        (adjunctionSingleTargetCocycleAddEquiv adj₂
          ((F₁.mapHomologicalComplex (.up ℤ)).obj K) Y p' p q n h hp (z.precomp I.hom)) := by
  dsimp only
  apply (singleTargetCocycleKernelAddEquiv K (G₁.obj (G₂.obj Y)) p' p q n h hp).injective
  apply Subtype.ext
  rw [adjunctionSingleTargetCocycleAddEquiv_kernel,
    adjunctionSingleTargetCocycleAddEquiv_kernel,
    adjunctionSingleTargetCocycleAddEquiv_kernel,
    singleTargetCocycleKernelAddEquiv_precomp]
  simp only [singleTargetCyclePairedMap_coe, Category.comp_id]
  have hI : ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).app K).hom.f p =
      𝟙 (F₂.obj (F₁.obj (K.X p))) := rfl
  rw [hI, Category.id_comp, Adjunction.comp_homEquiv]
  rfl

/-- **Composite adjunction on actual single-target cohomology classes.**

For $p+n=q$, $p'+1=p$ and $p+1=p''$, the composite class adjunction
is the iterated class adjunction after precomposition by the native mapped-complex comparison.
The quotient is the original quotient of cocycles by their outgoing differential image.

Source: derived here.
-/
theorem adjunctionSingleTargetClassAddEquiv_comp
    (p' p p'' q n : ℤ) (h : p + n = q) (hp : p' + 1 = p) (hp'' : p + 1 = p'')
    (e : CohomologyClass (((F₁ ⋙ F₂).mapHomologicalComplex (.up ℤ)).obj K)
      ((singleFunctor E q).obj Y) n) :
    let I := (Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).app K
    adjunctionSingleTargetClassAddEquiv (adj₁.comp adj₂) K Y p' p p'' q n h hp hp'' e =
      adjunctionSingleTargetClassAddEquiv adj₁ K (G₂.obj Y) p' p p'' q n h hp hp''
        (adjunctionSingleTargetClassAddEquiv adj₂
          ((F₁.mapHomologicalComplex (.up ℤ)).obj K) Y p' p p'' q n h hp hp''
            (CohomologyClass.precompMap I.hom e)) := by
  dsimp only
  obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective e
  change adjunctionSingleTargetClassMap (adj₁.comp adj₂) K Y p' p p'' q n h hp hp'' _ =
    adjunctionSingleTargetClassMap adj₁ K (G₂.obj Y) p' p p'' q n h hp hp''
      (adjunctionSingleTargetClassMap adj₂ ((F₁.mapHomologicalComplex (.up ℤ)).obj K)
        Y p' p p'' q n h hp hp'' _)
  rw [CohomologyClass.precompMap_mk,
    adjunctionSingleTargetClassMap_mk, adjunctionSingleTargetClassMap_mk,
    adjunctionSingleTargetClassMap_mk, adjunctionSingleTargetCocycleAddEquiv_comp]

/-- **Composition at the canonical single-zero indices.**

For every integer degree $n$, the composite single-zero class adjunction
is obtained by the two stage adjunctions in their original order, after the native input comparison.

Source: derived here.
-/
theorem adjunctionSingleZeroClassAddEquiv_comp (n : ℤ)
    (e : CohomologyClass (((F₁ ⋙ F₂).mapHomologicalComplex (.up ℤ)).obj K)
      ((singleFunctor E 0).obj Y) n) :
    let I := (Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).app K
    adjunctionSingleZeroClassAddEquiv (adj₁.comp adj₂) K Y n e =
      adjunctionSingleZeroClassAddEquiv adj₁ K (G₂.obj Y) n
        (adjunctionSingleZeroClassAddEquiv adj₂
          ((F₁.mapHomologicalComplex (.up ℤ)).obj K) Y n (CohomologyClass.precompMap I.hom e)) :=
  adjunctionSingleTargetClassAddEquiv_comp adj₁ adj₂ K Y (-n - 1) (-n) (-n + 1) 0 n
    (by omega) (by omega) (by omega) e

end CochainComplex.HomComplex
