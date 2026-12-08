/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Equivalent reward functions

Let `X` be a type of prompts and `Y` a type of responses. Two rewards `r r' : X × Y → ℝ` are
equivalent when they differ by a function of the prompt alone: there is `f : X → ℝ` with
`r (x, y) - r' (x, y) = f x` for all `x` and `y`. The witnesses `0`, `-f` and `f₁ + f₂` make
this an equivalence relation, and the equivalence classes of an equivalence relation partition
its type (Mathlib's `Setoid.isPartition_classes`).

## Main definitions

* `rewardSetoid X Y`: equivalence of rewards, as a setoid on `X × Y → ℝ`. Its quotient
  `Quotient (rewardSetoid X Y)` is the type of equivalence classes of rewards.

## Main results

* `rewardSetoid_apply`: `rewardSetoid X Y r r'` holds exactly when some `f : X → ℝ` has
  `r (x, y) - r' (x, y) = f x` for all `x` and `y`.
* `rewardSetoid_iff_exists_eq_add`: equivalently, `r (x, y) = r' (x, y) + f x` for all `x`
  and `y`.
* `rewardSetoid_iff_forall_sub_eq`: equivalently, the difference `r (x, y) - r' (x, y)` does not
  depend on the response `y`.
* `rewardSetoid_eq_quotientRel`: `rewardSetoid X Y` is Mathlib's quotient relation
  `Submodule.quotientRel` by the subspace of rewards that depend on the prompt alone, the range of
  `LinearMap.funLeft ℝ ℝ Prod.fst`, so its classes are the elements of the quotient vector space
  by that subspace.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, Advances in Neural
Information Processing Systems 36 (NeurIPS 2023), Section 5.1, Definition 1 and the remark
after it.
-/

@[expose] public section

namespace Cslib.MachineLearning

variable (X Y : Type*)

/-- **Equivalence of reward functions.** Let `X` be a type of prompts and `Y` a type of
responses. Rewards `r r' : X × Y → ℝ` are equivalent when there is a function `f : X → ℝ` with
`r (x, y) - r' (x, y) = f x` for all `x : X` and `y : Y`. `rewardSetoid X Y` is this
equivalence relation on `X × Y → ℝ`, as a setoid.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, Advances in Neural
Information Processing Systems 36 (NeurIPS 2023), Section 5.1, Definition 1 and the remark
after it. -/
def rewardSetoid : Setoid (X × Y → ℝ) where
  r r₁ r₂ := ∃ f : X → ℝ, ∀ x y, r₁ (x, y) - r₂ (x, y) = f x
  iseqv :=
    { refl _ := ⟨0, fun _ _ ↦ by simp⟩
      symm := fun ⟨f, hf⟩ ↦ ⟨-f, fun x y ↦ by rw [Pi.neg_apply, ← hf x y, neg_sub]⟩
      trans := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦
        ⟨f + g, fun x y ↦ by rw [Pi.add_apply, ← hf x y, ← hg x y, sub_add_sub_cancel]⟩ }

variable {X Y}

-- Unfolding: `r` and `r'` are equivalent when `r (x, y) - r' (x, y) = f x` for some `f`.
theorem rewardSetoid_apply {r r' : X × Y → ℝ} :
    rewardSetoid X Y r r' ↔ ∃ f : X → ℝ, ∀ x y, r (x, y) - r' (x, y) = f x :=
  Iff.rfl

-- Equivalent rewards differ by a function of the prompt: `r (x, y) = r' (x, y) + f x`.
theorem rewardSetoid_iff_exists_eq_add {r r' : X × Y → ℝ} :
    rewardSetoid X Y r r' ↔ ∃ f : X → ℝ, ∀ x y, r (x, y) = r' (x, y) + f x := by
  simp only [rewardSetoid_apply, sub_eq_iff_eq_add']

-- Rewards are equivalent exactly when their difference does not depend on the response.
theorem rewardSetoid_iff_forall_sub_eq {r r' : X × Y → ℝ} :
    rewardSetoid X Y r r' ↔ ∀ x y y', r (x, y) - r' (x, y) = r (x, y') - r' (x, y') := by
  refine ⟨fun ⟨f, hf⟩ x y y' ↦ by rw [hf, hf], fun h ↦ ?_⟩
  classical
  refine ⟨fun x ↦ if hY : Nonempty Y then r (x, hY.some) - r' (x, hY.some) else 0,
    fun x y ↦ ?_⟩
  dsimp only
  rw [dite_eq_left ⟨y⟩]
  exact h x y _

-- The relation is Mathlib's quotient relation by the subspace of rewards that depend on the
-- prompt alone, the rewards `g ∘ Prod.fst` for `g : X → ℝ`.
theorem rewardSetoid_eq_quotientRel :
    rewardSetoid X Y =
      (LinearMap.range (LinearMap.funLeft ℝ ℝ (Prod.fst : X × Y → X))).quotientRel := by
  ext r r'
  rw [Submodule.quotientRel_def, LinearMap.mem_range, rewardSetoid_apply]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, funext fun p ↦ (hf p.1 p.2).symm⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, fun x y ↦ (congrFun hf (x, y)).symm⟩

end Cslib.MachineLearning
