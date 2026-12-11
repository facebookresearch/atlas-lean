/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.FairRandomSubset

/-!
# Fair random subsets: tests

* The fair law gives each assignment of three coins probability `1 / 8`, as the uniform law does.
* A biased random subset has the prescribed marginal `1 / 3`.
* Two independent bits, the first fair and the second biased, differ with probability `1 / 2`.
* Independence is needed: a fair bit and a copy of it never differ.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval MathlibExt.Probability.Combinatorics.RandomSubset

namespace MathlibExtTest.Probability.Combinatorics.FairRandomSubset

/-- Each of the eight assignments of three fair coins has probability `1 / 8`. -/
example (b : Fin 3 → Bool) : (fairLaw (Fin 3)).real {b} = 1 / 8 := by
  rw [fairLaw, randomSubsetLaw_real_singleton, Fin.prod_univ_three]
  cases b 0 <;> cases b 1 <;> cases b 2 <;> norm_num

/-- The same value from the uniform law. -/
example (b : Fin 3 → Bool) : (uniformOn (Set.univ : Set (Fin 3 → Bool))).real {b} = 1 / 8 := by
  rw [← fairLaw_eq_uniformOn, fairLaw, randomSubsetLaw_real_singleton, Fin.prod_univ_three]
  cases b 0 <;> cases b 1 <;> cases b 2 <;> norm_num

/-- A fair first coordinate and a biased second coordinate. -/
noncomputable abbrev halfThird : Fin 2 → I :=
  ![⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 3, by norm_num, by norm_num⟩]

/-- Element-dependent probabilities: coordinate `1` is `true` with probability `1 / 3`. -/
example : (randomSubsetLaw halfThird).real {ω | ω 1 = true} = 1 / 3 := by
  rw [randomSubsetLaw_real_eval_eq_true]
  rfl

/-- A fair bit and an independent biased bit differ with probability `1 / 2`. -/
example : (randomSubsetLaw halfThird).real {ω | ω 0 ≠ ω 1} = 1 / 2 := by
  refine measureReal_ne_eq_half (measurable_pi_apply 0) (measurable_pi_apply 1)
    ((iIndepFun_randomSubsetLaw _).indepFun (by decide)) ?_
  rw [randomSubsetLaw_real_eval_eq_true]
  rfl

/-- Independence is needed: a fair coin and a copy of itself never differ. -/
example : (fairLaw (Fin 1)).real {ω | ω 0 ≠ ω 0} = 0 := by
  simp

end MathlibExtTest.Probability.Combinatorics.FairRandomSubset
