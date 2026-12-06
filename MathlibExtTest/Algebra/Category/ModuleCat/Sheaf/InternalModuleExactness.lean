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

/-- The native kernel-to-cokernel composite detects the odd section independently of the
local-lifting criterion for exactness. -/
example : ¬ (ordinary.map E.inverse).Exact := by
  intro h
  have ho : ordinary.Exact := (ordinary.exact_map_iff_of_faithful E.inverse).1 h
  have hn := ordinary.exact_iff_kernel_ι_comp_cokernel_π_zero.1 ho
  let k := kernel.ι ordinary.g
  let p := ModuleObj.internalSheafifiedCokernelπ site ringSheaf ordinary.f
  let t : (kernel ordinary.g).val.obj onePoint :=
    (kernel.lift ordinary.g (keep true) killed).val.app onePoint oddSection
  have hk : k.val.app onePoint t = oddSection :=
    congrArg (fun q : pairs ⟶ pairs ↦ q.val.app onePoint oddSection)
      (kernel.lift_ι ordinary.g (keep true) killed)
  have hp : E.inverse.map k ≫ p = 0 := by
    dsimp only [p, k]
    rw [← ModuleObj.internalSheafifiedCokernelIso_π, ← Category.assoc, ← Functor.map_comp,
      hn, Functor.map_zero, zero_comp]
  have he := congrArg (fun q : E.inverse.obj (kernel ordinary.g) ⟶
      ModuleObj.internalSheafifiedCokernel site ringSheaf ordinary.f ↦ q.hom.hom.app onePoint t)
    hp
  have hz := (congrArg (fun s : pairs.val.obj onePoint ↦ p.hom.hom.app onePoint s) hk).symm.trans he
  obtain ⟨D, hD, hlift⟩ := (ModuleObj.internalSheafifiedCokernelπ_eq_zero_iff_exists_cover
    site ringSheaf ordinary.f singleton oddSection).1 hz
  let a : space := (0 : Fin 2)
  have ha : a ∈ singleton := rfl
  obtain ⟨W, i, hi, hW⟩ := (Opens.mem_grothendieckTopology space).mp hD a ha
  obtain ⟨s, hs⟩ := hlift i hi
  let x : W := ⟨a, hW⟩
  have hv := congrArg (fun z : pairs.val.obj (op W) ↦ (z x).1) hs
  change (s x).1 + (s x).1 = (1 : ℤ) at hv
  omega

private def split : ShortComplex (SheafOfModules.{0} coefficients) :=
  ShortComplex.mk (keep true) (keep false) killed

/-- The undoubled first projection lifts every section killed by the same second projection:
on every arrow in the maximal sieve, the restricted section itself serves as a preimage. -/
example : (split.map E.inverse).Exact := by
  apply (ModuleObj.internalShortComplex_exact_iff_local_lifts site ringSheaf
    (split.map E.inverse)).2
  intro U s hs
  refine ⟨⊤, site.top_mem U, ?_⟩
  intro V i _
  refine ⟨pairs.val.map i.op s, ?_⟩
  funext x
  let y : U := ⟨x.1, i.le x.2⟩
  have hsecond : (s y).2 = 0 :=
    congrArg (fun q : pairs.val.obj (op U) ↦ (q y).2) hs
  exact Prod.ext rfl hsecond.symm

private abbrev secondSection : pairs.val.obj onePoint := fun _ ↦ ((0 : ℤ), 1)

/-- The literal section `(0,1)` is excluded from the kernel and cannot locally lift along the
first projection, even after passing to a covering sieve of the singleton. -/
example : split.g.val.app onePoint secondSection ≠ (0 : pairs.val.obj onePoint) ∧
    ¬ ∃ D : Sieve singleton, D ∈ site singleton ∧
      ∀ ⦃V : Opens space⦄ (i : V ⟶ singleton), D i →
        ∃ t : pairs.val.obj (op V), split.f.val.app (op V) t =
          pairs.val.map i.op secondSection := by
  let a : space := (0 : Fin 2)
  have ha : a ∈ singleton := rfl
  constructor
  · intro h
    exact (by decide : (1 : ℤ) ≠ 0)
      (congrArg (fun z : pairs.val.obj onePoint ↦ (z ⟨a, ha⟩).2) h)
  · rintro ⟨D, hD, hlift⟩
    obtain ⟨W, i, hi, hW⟩ := (Opens.mem_grothendieckTopology space).mp hD a ha
    obtain ⟨t, ht⟩ := hlift i hi
    exact (by decide : (0 : ℤ) ≠ 1)
      (congrArg (fun z : pairs.val.obj (op W) ↦ (z ⟨a, hW⟩).2) ht)

end InternalModuleExactnessTests
