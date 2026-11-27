/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHornHomMapFaces

/-!
# Coherent nerves of locally Kan simplicial categories

If every enriched Hom is a Kan complex, the coherent nerve has fillers for
all inner horns. The filler construction preserves the prescribed faces.
-/

noncomputable section
universe u
open CategoryTheory
open scoped Simplicial

namespace CategoryTheory.SimplicialEnrichment
open CoherentRealization

/-- If every Hom simplicial set of `C` is a Kan complex, its coherent nerve is a
quasicategory. -/
theorem coherentNerve_quasicategory (C : Carrier.{u})
    (hKan : ∀ x y : C, SSet.KanComplex (x ⟶[SSet.{u}] y)) :
    SSet.Quasicategory (coherentNerveFunctor.obj C) := by
  apply SSet.quasicategory_of_filler
  intro n i f h₀ hₙ
  let _ : SSet.KanComplex (HornFaces.object f 0 ⟶[SSet.{u}] HornFaces.object f (Fin.last (n + 2))) := hKan _ _
  refine ⟨HornHomMaps.simplex f (ne_of_gt h₀) (ne_of_lt hₙ), ?_⟩
  intro j hj
  change coherentSimplexMap (SimplexCategory.δ j) ≫ HornHomMaps.simplex f (ne_of_gt h₀) (ne_of_lt hₙ) =
    HornFaces.faceFunctor f j hj
  exact HornHomMapFaces.simplex_face f (ne_of_gt h₀) (ne_of_lt hₙ) j hj

/-- If every Hom simplicial set of `C` is a Kan complex, then `SimplicialNerve` of
`C` is a quasicategory. -/
theorem mathlibCoherentNerve_quasicategory (C : Carrier.{u})
    (hKan : ∀ x y : C, SSet.KanComplex (x ⟶[SSet.{u}] y)) :
    SSet.Quasicategory (SimplicialNerve (ForgetEnrichment SSet.{u} C)) := by
  rw [← coherentNerve_eq_mathlib]
  exact coherentNerve_quasicategory C hKan

end CategoryTheory.SimplicialEnrichment
