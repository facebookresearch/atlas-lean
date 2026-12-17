/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Actual limit-map comparison under a limit-preserving coefficient functor

For actual diagrams $X,Y:J\to C$ and their morphism $\tau:X\to Y$, let
$G:C\to D$ preserve these original limits. The native comparison isomorphisms
identify $G(\lim X)$ and $G(\lim Y)$ with the limits of the mapped diagrams.
Their original projection equations prove the naturality square for the actual
map $\operatorname{limMap}(\tau)$.

If $G$ also preserves and reflects epimorphisms, that square identifies epimorphy
of the original limit map with epimorphy of the limit map after postcomposition.
No expected limit-map or vanishing outcome is an input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uJ vJ

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {J : Type uJ} [Category.{vJ} J]
  (G : C ⥤ D) {X Y : J ⥤ C} (τ : X ⟶ Y)
  [HasLimit X] [HasLimit Y] [PreservesLimit X G] [PreservesLimit Y G]
  [HasLimit (X ⋙ G)] [HasLimit (Y ⋙ G)]

/-- **The actual native limit comparison intertwines the original diagram map.**
For $G,X,Y,\tau$ above, let $e_X:G(\lim X)\cong\lim(XG)$ and
$e_Y:G(\lim Y)\cong\lim(YG)$ be the native preservation isomorphisms.
Their actual maps satisfy
$e_Y\circ G(\operatorname{limMap}(\tau))=
 \operatorname{limMap}(\tau G)\circ e_X$.

Source: derived here. -/
lemma originalLimitMap_preservesLimitIso_square :
    G.map (limMap τ) ≫ (preservesLimitIso G Y).hom =
      (preservesLimitIso G X).hom ≫ limMap (Functor.whiskerRight τ G) := by
  apply limit.hom_ext
  intro j
  calc
    (G.map (limMap τ) ≫ (preservesLimitIso G Y).hom) ≫ limit.π (Y ⋙ G) j =
        G.map (limMap τ) ≫ G.map (limit.π Y j) := by
      rw [Category.assoc, preservesLimitIso_hom_π]
    _ = G.map (limit.π X j ≫ τ.app j) := by
      rw [← G.map_comp, limMap_π]
    _ = G.map (limit.π X j) ≫ G.map (τ.app j) := G.map_comp _ _
    _ = ((preservesLimitIso G X).hom ≫ limMap (Functor.whiskerRight τ G)) ≫
        limit.π (Y ⋙ G) j := by
      rw [Category.assoc, limMap_π, ← Category.assoc, preservesLimitIso_hom_π]
      rfl

/-- **Epimorphy of an actual limit map is preserved and reflected by coefficients.**
Assume the same $G$ preserves and reflects epimorphisms. With its native limit
preservation isomorphisms, the original maps satisfy
$\operatorname{Epi}(\operatorname{limMap}(\tau))\iff
 \operatorname{Epi}(\operatorname{limMap}(\tau G))$.

Source: derived here. -/
lemma originalLimitMap_epi_iff_postcompose
    [G.PreservesEpimorphisms] [G.ReflectsEpimorphisms] :
    Epi (limMap τ) ↔ Epi (limMap (Functor.whiskerRight τ G)) := by
  have h := originalLimitMap_preservesLimitIso_square G τ
  calc
    Epi (limMap τ) ↔ Epi (G.map (limMap τ)) := (G.epi_map_iff_epi (limMap τ)).symm
    _ ↔ Epi (G.map (limMap τ) ≫ (preservesLimitIso G Y).hom) :=
      (epi_comp_iff_of_isIso _ _).symm
    _ ↔ Epi ((preservesLimitIso G X).hom ≫ limMap (Functor.whiskerRight τ G)) := by rw [h]
    _ ↔ Epi (limMap (Functor.whiskerRight τ G)) := epi_comp_iff_of_epi _ _

end CategoryTheory.Limits
