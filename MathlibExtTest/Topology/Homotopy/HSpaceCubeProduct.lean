/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.HSpaceCubeProduct
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic

/-! A nonassociative H-space with non-strict units, and the native loop-space H-space. -/

noncomputable section
open ContinuousMap HSpace.Cubical
open scoped Topology Topology.Homotopy HSpaces unitInterval
namespace HSpaceCubeProductTest

-- On the real factor, x ⋀ y = 2x + 3y. Both unit homotopies really move points.
private def linearUnit (k : ℝ) : (⟨fun x : ℝ ↦ k * x, by fun_prop⟩ : C(ℝ, ℝ)).HomotopyRel
    (ContinuousMap.id ℝ) {0} :=
  ⟨⟨⟨fun p ↦ ((1 - (p.1 : ℝ)) * k + p.1) * p.2, by fun_prop⟩,
    fun x ↦ by simp, fun x ↦ by simp⟩, by rintro _ _ rfl; simp⟩

@[instance_reducible] private def skew : HSpace ℝ where
  e := 0
  hmul := ⟨fun z ↦ 2 * z.1 + 3 * z.2, by fun_prop⟩
  hmul_e_e := by norm_num
  eHmul := (linearUnit 3).cast (by ext x; simp) rfl
  hmulE := (linearUnit 2).cast (by ext x; simp) rfl

section
local instance : HSpace ℝ := skew
private abbrev leaf := FreeMagma.of ()
private abbrev testMap := wordMap (X := Circle × ℝ) (fun _ : Unit ↦ ContinuousMap.id (Circle × ℝ))

-- The left and right threefold powers are *different self-maps* (13 and 17 at 1 on
-- the real factor), but their induced maps at the unit agree, including on π₁.
example : testMap ((leaf * leaf) * leaf) ≠ testMap (leaf * (leaf * leaf)) := by
  intro eq
  have h := congrArg (fun F : C(Circle × ℝ, Circle × ℝ) ↦ (F (1, 1)).2) eq
  simp only [testMap, wordMap_branch, leaf, wordMap_leaf, ContinuousMap.id_apply] at h
  change (2 * (2 * 1 + 3 * 1) + 3 * 1 : ℝ) = 2 * 1 + 3 * (2 * 1 + 3 * 1) at h
  norm_num at h

example (a : FundamentalGroup (Circle × ℝ) HSpace.e) :
    FundamentalGroup.mapOfEq (testMap ((leaf * leaf) * leaf)) (word_base _ (fun _ ↦ rfl) _) a =
      FundamentalGroup.mapOfEq (testMap (leaf * (leaf * leaf))) (word_base _ (fun _ ↦ rfl) _) a :=
  (fundamental_power ((leaf * leaf) * leaf) a).trans
    (fundamental_power (leaf * (leaf * leaf)) a).symm
end

-- Loop-space multiplication is chronological path concatenation, not definitionally a
-- group law on paths. It still computes the inherited product on based cube classes.
example {Y : Type*} [TopologicalSpace Y] (y : Y)
    (p q : Ω^ (Fin 1) (Path y y) (Path.refl y)) :
    ∃ r : Ω^ (Fin 1) (Path y y) (Path.refl y), (∀ t, r t = (p t).trans (q t)) ∧
      (⟦r⟧ : π_ 1 (Path y y) (Path.refl y)) =
        ((· * ·) : π_ 1 (Path y y) (Path.refl y) → π_ 1 (Path y y) (Path.refl y) → _) ⟦p⟧ ⟦q⟧ :=
  ⟨pointwise p q, fun t ↦ pointwise_apply p q t, product p q⟩

-- Inversion is an antihomomorphism on a general group, but induces inversion on π₁.
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (a : π_ 1 G 1) :
    HomotopyGroup.mapOfEq (⟨fun x ↦ x ^ (-1 : ℤ), continuous_zpow _⟩ : C(G, G)) (one_zpow _) a =
      a⁻¹ := (signed_power (-1) a).trans (zpow_neg_one a)

end HSpaceCubeProductTest
