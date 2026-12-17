/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Projective.LocalMappedResolution

/-!
**Supplied resolution comparisons between locally mapped models.**

For an additive functor $F:C\to D$, let $P,P'$ be supplied projective
resolutions of $X,X'$, with projective image terms and locally quasi-isomorphic
mapped augmentations. A supplied resolution morphism $\phi:P\to P'$ over $g:X\to X'$
maps to a supplied morphism of the constructed local models over $F(g)$.

The degreewise maps are $F(\phi_i)$ and the augmentation equation is obtained
from the original degree-zero comparison. No global homology-preservation assumption is used.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] {X X' : C}
  {P : ProjectiveResolution X} {P' : ProjectiveResolution X'} {g : X ⟶ X'}
  (hP : ∀ i : ℕ, Projective (F.obj (P.complex.X i)))
  (hP' : ∀ i : ℕ, Projective (F.obj (P'.complex.X i)))
  (hπ : QuasiIso (localMappedAugmentation F P))
  (hπ' : QuasiIso (localMappedAugmentation F P'))

/-- **Actual mapped resolution morphism between two local models.**

For a supplied $\phi:P\to P'$ over $g:X\to X'$, map its chain map
by $F$. The resulting map between the locally mapped projective resolutions
has base map $F(g)$ and the original mapped augmentation equation.

Source: derived here.
-/
def localMappedResolutionHom (φ : Hom P P' g) :
    Hom (localMappedResolution F P hP hπ) (localMappedResolution F P' hP' hπ') (F.map g) where
  hom := (F.mapHomologicalComplex (.down ℕ)).map φ.hom
  hom_f_zero_comp_π_f_zero := by
    have hc : φ.hom.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g := by
      simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
    change F.map (φ.hom.f 0) ≫ (F.map (P'.π.f 0) ≫ 𝟙 _) =
      (F.map (P.π.f 0) ≫ 𝟙 _) ≫ F.map g
    simp only [Category.comp_id]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg F.map hc

/-- **Underlying mapped chain map of the supplied local comparison.**

For the given two local models and supplied comparison $\phi$, the underlying
chain map is exactly $F$ of the original comparison chain map.

Source: derived here.
-/
theorem localMappedResolutionHom_hom (φ : Hom P P' g) :
    (localMappedResolutionHom F hP hP' hπ hπ' φ).hom =
      (F.mapHomologicalComplex (.down ℕ)).map φ.hom := rfl

/-- **Degreewise map of the supplied local comparison.**

For every natural degree $n$, the mapped resolution comparison has component
$F(\phi_n)$ in the original image objects.

Source: derived here.
-/
theorem localMappedResolutionHom_hom_f (φ : Hom P P' g) (n : ℕ) :
    (localMappedResolutionHom F hP hP' hπ hπ' φ).hom.f n = F.map (φ.hom.f n) := rfl

end CategoryTheory.ProjectiveResolution
