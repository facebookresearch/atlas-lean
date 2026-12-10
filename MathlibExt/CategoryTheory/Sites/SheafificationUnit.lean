/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/CategoryTheory/Sites/LocallyInjective.lean` (Mathlib):
Repository: https://github.com/leanprover-community/mathlib4
Revision: fc4f59e577feb1a4956671bc04ac18aaaf8cd842
Copyright (c) 2024 Joël Riou. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Joël Riou

`Mathlib/CategoryTheory/Sites/LocallySurjective.lean` (Mathlib):
Repository: https://github.com/leanprover-community/mathlib4
Revision: fc4f59e577feb1a4956671bc04ac18aaaf8cd842
Copyright (c) 2022 Andrew Yang. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Andrew Yang, Joël Riou
-/

module

public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Local bijectivity of large-universe sheafification units

For an arbitrary site, the plus and concrete plus-plus units are locally
injective and locally surjective for values in `Type (max u v z)`. Weak
sheafification transfers local surjectivity to the chosen abstract unit.
The bounds retain independent site-object, site-arrow and value universes.
-/

@[expose] public section

universe u v z

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

open GrothendieckTopology.Plus

/-- For an arbitrary site on `C : Type u` with morphisms in `Type v`, the plus
unit of a presheaf valued in `Type (max u v z)` is locally injective. -/
theorem isLocallyInjective_toPlus_large
    (P : Cᵒᵖ ⥤ Type (max u v z)) :
    Presheaf.IsLocallyInjective J (J.toPlus P) := by
  constructor
  intro X x y h
  rw [toPlus_eq_mk, toPlus_eq_mk, eq_mk_iff_exists] at h
  obtain ⟨W, h₁, h₂, eq⟩ := h
  exact J.superset_covering
    (fun Y f hf ↦ congr_fun (congr_arg Subtype.val eq) ⟨Y, f, hf⟩) W.2

/-- For an arbitrary site on `C : Type u` with morphisms in `Type v`, the plus
unit of a presheaf valued in `Type (max u v z)` is locally surjective. -/
theorem isLocallySurjective_toPlus_large
    (P : Cᵒᵖ ⥤ Type (max u v z)) :
    Presheaf.IsLocallySurjective J (J.toPlus P) := by
  constructor
  intro X x
  obtain ⟨S, x, rfl⟩ := exists_rep x
  refine J.superset_covering (fun Y f hf => ⟨x.1 ⟨Y, f, hf⟩, ?_⟩) S.2
  rw [toPlus_eq_mk, res_mk_eq_mk_pullback, eq_mk_iff_exists]
  refine ⟨S.pullback f, homOfLE le_top, 𝟙 _, ?_⟩
  ext ⟨Z, g, hg⟩
  simpa using!
    x.2
    { fst.hf := hf, snd.hf := S.1.downward_closed hf g, r.g₁ := g, r.g₂ := 𝟙 Z, .. }

/-- For an arbitrary site, the concrete plus-plus sheafification unit of a
presheaf valued in `Type (max u v z)` is locally injective. -/
theorem isLocallyInjective_toConcreteSheafify_large
    (P : Cᵒᵖ ⥤ Type (max u v z)) :
    Presheaf.IsLocallyInjective J (J.toSheafify P) := by
  dsimp [GrothendieckTopology.toSheafify]
  rw [GrothendieckTopology.plusMap_toPlus]
  let _ : Presheaf.IsLocallyInjective J (J.toPlus P) :=
    isLocallyInjective_toPlus_large (J := J) P
  let _ : Presheaf.IsLocallyInjective J (J.toPlus (J.plusObj P)) :=
    isLocallyInjective_toPlus_large (J := J) (J.plusObj P)
  exact Presheaf.isLocallyInjective_comp J (J.toPlus P) (J.toPlus (J.plusObj P))

/-- For an arbitrary site, the concrete plus-plus sheafification unit of a
presheaf valued in `Type (max u v z)` is locally surjective. -/
theorem isLocallySurjective_toConcreteSheafify_large
    (P : Cᵒᵖ ⥤ Type (max u v z)) :
    Presheaf.IsLocallySurjective J (J.toSheafify P) := by
  dsimp [GrothendieckTopology.toSheafify]
  rw [GrothendieckTopology.plusMap_toPlus]
  let _ : Presheaf.IsLocallySurjective J (J.toPlus P) :=
    isLocallySurjective_toPlus_large (J := J) P
  let _ : Presheaf.IsLocallySurjective J (J.toPlus (J.plusObj P)) :=
    isLocallySurjective_toPlus_large (J := J) (J.plusObj P)
  exact Presheaf.isLocallySurjective_comp J (J.toPlus P) (J.toPlus (J.plusObj P))

variable [HasWeakSheafify J (Type (max u v z))]

/-- For an arbitrary site with `HasWeakSheafify J (Type (max u v z))`, the chosen
abstract sheafification unit `toSheafify J P` of a presheaf `P` valued in
`Type (max u v z)` is locally surjective. -/
theorem isLocallySurjective_toAbstractSheafify_large
    (P : Cᵒᵖ ⥤ Type (max u v z)) :
    Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P) := by
  rw [← toSheafify_plusPlusIsoSheafify_hom
    (J := J) (D := Type (max u v z)) P]
  let _ : Presheaf.IsLocallySurjective J (J.toSheafify P) :=
    isLocallySurjective_toConcreteSheafify_large (J := J) P
  infer_instance

end CategoryTheory.Presheaf
