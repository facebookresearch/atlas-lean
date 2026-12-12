/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Families
public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Generators
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Data.Fin.VecNotation

/-!
# The finite presentation of Thompson's group `V`

`ThompsonV.relators` is the set of thirty-four relators `a * b⁻¹`, one for each base relation
`(a, b)` of `ThompsonV.Gens.basePairs` in the free group on six generators, and
`ThompsonV.Pres` is the group they present. The images `ThompsonV.presGens` of the six free
generators satisfy every relation family of the infinite presentation
(`ThompsonV.presGens_families`). Since the model generators satisfy the base relations, sending
the free generators to them defines `ThompsonV.toModel : Pres →* Equiv.Perm Cantor`, whose image
lies in Thompson's group `V`.
-/

@[expose] public section

namespace ThompsonV

/-- The six free generators of `FreeGroup (Fin 6)`. -/
def freeGens : Gens (FreeGroup (Fin 6)) :=
  ⟨.of 0, .of 1, .of 2, .of 3, .of 4, .of 5⟩

/-- The thirty-four relators `a * b⁻¹`, one for each base relation `(a, b)` of
`ThompsonV.Gens.basePairs`, in the free group on the six generators. The presentation is derived
here (see `ThompsonV.Gens.basePairs`). -/
def relators : Set (FreeGroup (Fin 6)) :=
  (fun p : FreeGroup (Fin 6) × FreeGroup (Fin 6) => p.1 * p.2⁻¹) '' {p | p ∈ freeGens.basePairs}

theorem relators_finite : relators.Finite :=
  (List.finite_toSet freeGens.basePairs).image _

/-- The group with six generators and the thirty-four relators `ThompsonV.relators`. -/
abbrev Pres : Type := PresentedGroup relators

/-- The six generators of `ThompsonV.Pres`. -/
def presGens : Gens Pres := freeGens.map (PresentedGroup.mk relators)

theorem presGens_baseRels : presGens.BaseRels := by
  intro p hp
  rw [presGens, Gens.basePairs_map, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨q, hq, rfl⟩

theorem presGens_families : presGens.Families := presGens_baseRels.families

/-- The images of the six free generators in the model. -/
noncomputable def modelFun : Fin 6 → Equiv.Perm Cantor :=
  ![x0, iota [true] x0, t0, iota [true] t0, u0, iota [true] u0]

private theorem freeGens_map_lift : freeGens.map (FreeGroup.lift modelFun) = modelGens := by
  simp [freeGens, Gens.map, modelGens, modelFun]

theorem lift_relators : ∀ r ∈ relators, FreeGroup.lift modelFun r = 1 := by
  rintro _ ⟨p, hp, rfl⟩
  have hp' : (FreeGroup.lift modelFun p.1, FreeGroup.lift modelFun p.2) ∈ modelGens.basePairs := by
    rw [← freeGens_map_lift, Gens.basePairs_map]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have h := modelGens_baseRels _ hp'
  dsimp only at h
  rw [map_mul, map_inv, h, mul_inv_cancel]

/-- The homomorphism from the presented group to the permutations of Cantor space sending the
six generators to `x₀, x₁, t₀, t₁, u₀, u₁`. -/
noncomputable def toModel : Pres →* Equiv.Perm Cantor := PresentedGroup.toGroup lift_relators

theorem toModel_of (i : Fin 6) : toModel (PresentedGroup.of i) = modelFun i :=
  PresentedGroup.toGroup.of lift_relators

theorem presGens_map_toModel : presGens.map toModel = modelGens := by
  have h : ∀ i, toModel (PresentedGroup.mk relators (FreeGroup.of i)) = modelFun i := toModel_of
  simp only [presGens, Gens.map, freeGens, h]
  rfl

theorem range_toModel :
    toModel.range = Subgroup.closure ({x0, iota [true] x0, t0, iota [true] t0, u0, iota [true] u0} :
      Set (Equiv.Perm Cantor)) := by
  rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure,
    ← Set.range_comp]
  congr 1
  ext f
  simp only [Set.mem_range, Function.comp_apply, toModel_of, Set.mem_insert_iff,
    Set.mem_singleton_iff, Fin.exists_fin_succ, Fin.exists_fin_zero, modelFun]
  simp [eq_comm]

theorem range_toModel_le : toModel.range ≤ V := by
  rw [range_toModel, Subgroup.closure_le]
  have hx1 : iota [true] x0 ∈ V := iota_mem x0_mem _
  have ht1 : iota [true] t0 ∈ V := iota_mem (swapCones_mem _ _) _
  have hu1 : iota [true] u0 ∈ V := iota_mem (swapCones_mem _ _) _
  rintro f (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [x0_mem, hx1, swapCones_mem _ _, ht1, swapCones_mem _ _, hu1]

end ThompsonV
