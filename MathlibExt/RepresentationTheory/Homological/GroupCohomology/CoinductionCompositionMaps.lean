/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.CoinductionComposition
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Direct and iterated coinduction cohomology maps

The comparison of coinduced representations has its actual counit equation.
Native group-cohomology functoriality turns that equation into equality of
the direct cohomology map and the two iterated counit maps, in every degree.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Rep

namespace groupCohomology

variable {k G H J : Type u} [CommRing k] [Group G] [Group H] [Group J]
variable (f : G →* H) (g : H →* J) (A : Rep.{u} k G)

/-- Actual direct coinduction and iterated counit cohomology maps agree. -/
lemma coinductionComp_counit_cohomology (n : ℕ) :
    map (MonoidHom.id J) ((Rep.coinductionCompIso (k := k) f g).hom.app A) n ≫
        map (g.comp f) ((resCoindAdjunction k (g.comp f)).counit.app A) n =
      map g ((resCoindAdjunction k g).counit.app ((coindFunctor k f).obj A)) n ≫
        map f ((resCoindAdjunction k f).counit.app A) n := by
  rw [← map_comp, ← map_comp]
  simp only [MonoidHom.id_comp]
  apply map_congr rfl
  exact congrArg (fun h => h.hom.toLinearMap) (Rep.coinductionCompIso_counit f g A)

end groupCohomology
