/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.XorMarginalIntervalRecursion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open BooleanCube

example {n : ℕ} (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) (p : BoolCube n → ℝ) (nn : ∀ x,0≤p x)
    (tot : (∑ x,p x)=1) :
    let odd := fun x => cubeChi n univ x= -1
    (∑ x,if odd x then p x else 0)=0 → ∀ s : BoolCube n → ℝ,
      (∀ x,s x∈Set.Icc 0 (p x)) → (∑ x,s x)=t → (∑ x,if odd x then p x-s x else s x)=t := by
  intro odd z s hs mass
  let L : Set (BoolCube n → ℝ) := {p}
  have eq := (xor_marginal_interval_recursion t ht L 0 0 le_rfl le_rfl
    (fun q h => by obtain rfl : q=p := h; exact ⟨nn,tot⟩) (by simp [L,odd,z] )).1 p rfl
  have range := eq ▸ (show (∑ x,if odd x then p x-s x else s x)∈
      {b | ∃ s' : BoolCube n → ℝ,((∀ x,s' x∈Set.Icc 0 (p x)) ∧ (∑ x,s' x)=t) ∧
        (∑ x,if odd x then p x-s' x else s' x)=b} from ⟨s,⟨hs,mass⟩,rfl⟩)
  change _∈Set.Icc |(∑ x,if odd x then p x else 0)-t| _ at range
  rw [z] at range
  rcases range with ⟨a,b⟩; simp only [zero_sub,abs_neg,abs_of_nonneg ht.1] at a
  change _≤1-|(∑ x,if odd x then p x else 0)+t-1| at b
  rw [z,zero_add,abs_of_nonpos (sub_nonpos.mpr ht.2)] at b
  exact le_antisymm (by linarith only [b]) a
