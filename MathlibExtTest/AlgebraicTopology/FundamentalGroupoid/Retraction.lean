/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.Retraction
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

namespace MathlibExtTest.AlgebraicTopology.FundamentalGroupoid.Retraction

open FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- A homotopy fixing the basepoint, here the constant one, gives equal induced homomorphisms.
example (f : C(X, Y)) (x : X) :
    mapOfEq f (rfl : f x = f x) = mapOfEq f rfl :=
  mapOfEq_eq_of_homotopyRel (ContinuousMap.HomotopyRel.refl f {x}) (Set.mem_singleton x) rfl rfl

-- A product retracts onto a horizontal slice, so the slice's fundamental group injects.
example (y₀ : Y) (a : {p : X × Y | p.2 = y₀}) :
    Function.Injective (map (ContinuousMap.subtypeVal {p : X × Y | p.2 = y₀}) a) := by
  let r : C(X × Y, {p : X × Y | p.2 = y₀}) :=
    ⟨fun p ↦ ⟨(p.1, y₀), rfl⟩, by fun_prop⟩
  refine map_subtypeVal_injective_of_retraction r (fun b ↦ ?_) a
  exact Subtype.ext (Prod.ext rfl b.2.symm)

-- A real normed space deformation retracts onto any of its points along straight lines.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    Function.Bijective
      (map (ContinuousMap.subtypeVal ({c} : Set E)) ⟨c, Set.mem_singleton c⟩) := by
  let H : (ContinuousMap.id E).HomotopyRel (ContinuousMap.const E c) {c} :=
    { toFun := fun p ↦ (1 - (p.1 : ℝ)) • p.2 + (p.1 : ℝ) • c
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp
      prop' := fun t x hx ↦ by
        rw [Set.mem_singleton_iff.1 hx]
        simp [← add_smul] }
  exact map_subtypeVal_bijective_of_homotopyRel H (fun _ ↦ Set.mem_singleton c) _

end MathlibExtTest.AlgebraicTopology.FundamentalGroupoid.Retraction
