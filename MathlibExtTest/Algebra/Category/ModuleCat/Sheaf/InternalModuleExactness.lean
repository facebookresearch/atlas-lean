/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleExactness
import MathlibExtTest.CategoryTheory.Sites.InternalCommRingEquivalenceTests
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-! On the Sierpiński site, the second-coordinate projection has kernel the first coordinates.
Twice the first-coordinate projection has strictly smaller local image: already on the proper
singleton, the odd first-coordinate section cannot be lifted along any cover. -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalModuleExactnessTests

open InternalRingSheafTests

attribute [local instance] CommRingObj.ofSheaf

private abbrev coefficients := ModuleObj.underlyingRingSheaf site ringSheaf

private abbrev pairsPresheaf : PresheafOfModules.{0} coefficients.obj where
  obj U := by
    letI : Module (coefficients.obj.obj U) (U.unop → ℤ × ℤ) := by
      change Module (U.unop → ℤ) (U.unop → ℤ × ℤ)
      infer_instance
    exact ModuleCat.of (coefficients.obj.obj U) (U.unop → ℤ × ℤ)
  map {U V} f := ConcreteCategory.ofHom (C := ModuleCat (coefficients.obj.obj U))
    { toFun := fun (s : U.unop → ℤ × ℤ) (x : V.unop) ↦ s ⟨x.1, f.unop.le x.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

private abbrev pairs : SheafOfModules.{0} coefficients where
  val := pairsPresheaf
  isSheaf := (Presheaf.isSheaf_iff_isSheaf_comp site _ (forget Ab)).mpr
    (TopCat.Presheaf.toType_isSheaf space (ℤ × ℤ))

private def keep (first : Bool) : pairs ⟶ pairs where
  val :=
    { app := fun U ↦ by
        letI : Module (coefficients.obj.obj U) (pairs.val.obj U) := (pairs.val.obj U).isModule
        exact ConcreteCategory.ofHom (C := ModuleCat (coefficients.obj.obj U))
          { toFun := fun (s : U.unop → ℤ × ℤ) (x : U.unop) ↦
              if first then ((s x).1, 0) else (0, (s x).2)
            map_add' _ _ := by cases first <;> rfl
            map_smul' r s := by
              let r' : U.unop → ℤ := r
              let s' : U.unop → ℤ × ℤ := s
              change (fun x ↦ if first then (r' x * (s' x).1, 0)
                  else (0, r' x * (s' x).2)) =
                (fun x ↦ (r' x * (if first then ((s' x).1, 0) else (0, (s' x).2)).1,
                  r' x * (if first then ((s' x).1, 0) else (0, (s' x).2)).2))
              cases first <;> funext x <;> simp }
      naturality _ := by cases first <;> exact ModuleCat.hom_ext rfl }

private theorem killed : keep true ≫ keep false = 0 := by
  apply SheafOfModules.hom_ext
  ext U
  rfl

private abbrev E := ModuleObj.moduleSheafEquivalence site ringSheaf
private abbrev doubled : pairs ⟶ pairs := keep true + keep true
private def ordinary : ShortComplex (SheafOfModules.{0} coefficients) :=
  ShortComplex.mk doubled (keep false) (by rw [Preadditive.add_comp, killed, zero_add])

private abbrev oddSection : pairs.val.obj onePoint := fun _ ↦ ((1 : ℤ), 0)

/-- The odd section really belongs to the kernel of the nonzero second-coordinate projection. -/
example : ordinary.g.val.app onePoint oddSection = (0 : pairs.val.obj onePoint) := rfl

/-- The second map is not the zero internal morphism: it retains a nonzero second coordinate. -/
example : (ordinary.map E.inverse).g ≠ 0 := by
  intro h
  have he := congrArg (fun q : E.inverse.obj pairs ⟶ E.inverse.obj pairs ↦
    (q.hom.hom.app onePoint (fun _ : singleton ↦ ((0 : ℤ), 1)) ⟨(0 : Fin 2), rfl⟩).2) h
  exact (by decide : (1 : ℤ) ≠ 0) he

/-- The doubled first-coordinate map and the second-coordinate projection do not form an exact
internal complex: at the singleton, any local preimage of the odd section would have even value. -/
example : ¬ (ordinary.map E.inverse).Exact := by
  intro h
  have hl := (ModuleObj.internalShortComplex_exact_iff_local_lifts
    site ringSheaf (ordinary.map E.inverse)).1 h
  obtain ⟨K, hK, hp⟩ := hl singleton oddSection (by rfl)
  let a : space := (0 : Fin 2)
  have ha : a ∈ singleton := rfl
  obtain ⟨W, i, hi, hW⟩ := (Opens.mem_grothendieckTopology space).mp hK a ha
  obtain ⟨t, ht⟩ := hp i hi
  let x : W := ⟨a, hW⟩
  have he := congrArg (fun z : pairs.val.obj (op W) ↦ (z x).1) ht
  change (t x).1 + (t x).1 = (1 : ℤ) at he
  omega

end InternalModuleExactnessTests
