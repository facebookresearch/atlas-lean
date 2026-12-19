/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.DnfMultiplicityEstimator
import Mathlib.Tactic

/-! # Variance on repeated and contradictory DNF terms -/

namespace Cslib.Complexity.DnfMultiplicityEstimatorTest
open DnfMultiplicityEstimator Finset Matrix
open scoped BigOperators

-- Repeat the first term and include a contradiction at the end. The three models have
-- multiplicities 1, 2, 3, respectively, so uniform tagged sampling is not uniform on models.
private def φ : List (List (ℕ × Bool)) := [[(0,true)],[(0,true)],[(1,true)],[(0,true),(0,false)]]
private def a : Fin 2 → Bool := ![false,true]
private def b : Fin 2 → Bool := ![true,false]
private def c : Fin 2 → Bool := ![true,true]
private theorem support_eq : models 2 φ = {a,b,c} := by decide
private theorem fibre_sizes : (hits φ a).card = 1 ∧ (hits φ b).card = 2 ∧ (hits φ c).card = 3 := by
  decide
private instance : Nonempty (Tag 2 φ) := ⟨⟨⟨a,by decide⟩,⟨⟨2,by decide⟩,by decide⟩⟩⟩

-- The unbiased count is 3. Second moments are 18 versus 11, hence variances 9 versus 2.
example : let N : ℝ := (models 2 φ).card
    N = 3 ∧ (∀ r : Bool, 𝔼 z, score (n := 2) (φ := φ) r z = N) ∧
    𝔼 z : Tag 2 φ, (score false z - N)^2 = 9 ∧
    𝔼 z : Tag 2 φ, (score true z - N)^2 = 2 := by
  intro N; obtain ⟨hu,hf,hr⟩ := moments (n := 2) (φ := φ)
  have hN : (models 2 φ).card = 3 := by decide
  have hB : Fintype.card (Tag 2 φ) = 6 := by decide
  have hS : (∑ x : ↥(models 2 φ), ((hits φ x.val).card : ℝ)⁻¹) = 11/6 := by
    let v (x : Fin 2 → Bool) := ((hits φ x).card : ℝ)⁻¹
    change ∑ x : ↥(models 2 φ), v (x : Fin 2 → Bool) = _
    rw [sum_coe_sort, support_eq]
    dsimp only [v]
    obtain ⟨ha,hb,hc⟩ := fibre_sizes
    norm_num [ha,hb,hc,show a ≠ b by decide,show a ≠ c by decide,show b ≠ c by decide]
  refine ⟨by simp [N,hN],hu,?_,?_⟩ <;> dsimp only [N]
  · rw [centered _ (hu false),hf,hN,hB]; norm_num
  · rw [centered _ (hu true),hr,hS,hN,hB]; norm_num

-- If there are no models, no tag can be sampled. The totalized estimator returns zero.
example : estimate 2 [] 10 true = PMF.pure 0 := by
  have h : ¬Nonempty (Tag 2 []) := by
    rintro ⟨⟨_,i⟩⟩; exact Fin.elim0 i.val
  simp [estimate,h]

end Cslib.Complexity.DnfMultiplicityEstimatorTest
