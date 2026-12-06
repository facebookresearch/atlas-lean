/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.HawkDoveHeterogeneity
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests for `Domains.Biology.CancerGenomics.HawkDoveHeterogeneity`, mostly for a tumour of
`n = 10` cells with resource value `v = 1` and fighting cost `c = 2`, so `v / c = 1/2`:

* **thresholds**: `x̄_A = x̄_E = 9/20`, the example of the source's statement, and the aggression
  on B reaches `1` at `x_A = x̄_A` and `0` at `x_E = x̄_E`;
* **the model**: the encounter probabilities of a type sum to `1`, a one-type tumour plays the
  homogeneous game, and pure aggression `1` and the level `1/4` are invaded in the homogeneous
  game while `1/2` is evolutionarily stable;
* **two versus three types at `x_A = 1/5`** (two A-cells), with `x_E = 1/5`: the two-type
  equilibrium is `(0, 9/14)` with best-off payoff `11/14`, the three-type one is `(0, 1/2, 1)`
  with best-off payoff `7/9 < 11/14`, both checked against the model's definitions; `(0, 1/2)`
  is not the two-type equilibrium, and at `x_E = 0` the two payoffs agree, so `0 < x_E` is
  needed;
* **above the threshold**: with five A-cells there is no equilibrium with `U_A > U_B > U_E`,
  and `(0, 1, 1)` is evolutionarily stable; with six A-cells the aggression on A is `1/10`. -/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.HawkDoveHeterogeneity

open MathlibExt.GameTheory Domains.Biology.CancerGenomics.HawkDoveHeterogeneity

/-! ### Thresholds -/

example : xbarA 10 1 2 = 9 / 20 := by norm_num [xbarA]

example : xbarE 10 1 2 = 9 / 20 := by norm_num [xbarE]

/- The aggression on B saturates at the threshold, computed and from the theorem. -/
example : alphaB2 10 1 2 (9 / 20) = 1 := by norm_num [alphaB2]

example : alphaB2 10 1 2 (xbarA 10 1 2) = 1 := alphaB2_xbarA (by norm_num) one_pos two_pos

example : alphaB3 10 1 2 (9 / 20) (1 / 5) = 1 := by norm_num [alphaB3]

example : alphaB3 10 1 2 (1 / 5) (9 / 20) = 0 := by norm_num [alphaB3]

example : alphaB3 10 1 2 (1 / 5) (1 / 5) = 1 / 2 := by norm_num [alphaB3]

example : alphaB2 10 1 2 (1 / 5) = 9 / 14 := by norm_num [alphaB2]

/-! ### The model -/

/- A cell of type A meets some cell with probability `1`. -/
example : ∑ J, meetProb 10 (threeTypeProportions (1 / 5) (1 / 5)) 0 J = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [meetProb]

/- A one-type tumour plays the homogeneous game. -/
example (a b : ℝ) : payoff 1 2 10 (fun _ : Fin 1 => (1 : ℝ)) ![a] ![b] = pairPayoff 1 2 a b := by
  simp [payoff, typePayoff, meetProb, pairPayoff]
  ring

/-- The probability `1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The probability `1/4`. -/
noncomputable def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/- In the homogeneous game `v / c = 1/2` is evolutionarily stable and pure aggression is not. -/
example : EvolutionaryGame.IsEvolutionarilyStable
    (fun a b : unitInterval => pairPayoff 1 2 a b) half :=
  (isEvolutionarilyStable_pairPayoff_iff one_pos one_lt_two half).2 (by norm_num [half])

example : ¬ EvolutionaryGame.IsEvolutionarilyStable
    (fun a b : unitInterval => pairPayoff 1 2 a b) 1 := by
  rw [isEvolutionarilyStable_pairPayoff_iff one_pos one_lt_two]
  norm_num

/- Against the level `1/4`, pure aggression earns more than `1/4` itself, so it invades. -/
example : pairPayoff 1 2 (quarter : ℝ) quarter < pairPayoff 1 2 1 quarter := by
  norm_num [pairPayoff, quarter]

example : ¬ EvolutionaryGame.IsEvolutionarilyStable
    (fun a b : unitInterval => pairPayoff 1 2 a b) quarter := by
  rw [isEvolutionarilyStable_pairPayoff_iff one_pos one_lt_two]
  norm_num [quarter]

/-! ### Two versus three types at `x_A = 1/5` -/

/-- The two-type equilibrium `(0, 9/14)` for `x_A = 1/5`. -/
noncomputable def twoESS : Fin 2 → unitInterval :=
  ![⟨0, le_rfl, zero_le_one⟩, ⟨9 / 14, by norm_num, by norm_num⟩]

/-- The three-type equilibrium `(0, 1/2, 1)` for `x_A = x_E = 1/5`. -/
noncomputable def threeESS : Fin 3 → unitInterval :=
  ![⟨0, le_rfl, zero_le_one⟩, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1, zero_le_one, le_rfl⟩]

/-- The strategy `(0, 1/2)` of the two-type game. -/
noncomputable def twoOff : Fin 2 → unitInterval :=
  ![⟨0, le_rfl, zero_le_one⟩, ⟨1 / 2, by norm_num, by norm_num⟩]

theorem twoESS_spec :
    EvolutionaryGame.IsEvolutionarilyStable (game 1 2 10 (twoTypeProportions (1 / 5))) twoESS ∧
      typePayoff 1 2 10 (twoTypeProportions (1 / 5)) (fun i => (twoESS i : ℝ))
          (fun i => (twoESS i : ℝ)) 1 <
        typePayoff 1 2 10 (twoTypeProportions (1 / 5)) (fun i => (twoESS i : ℝ))
          (fun i => (twoESS i : ℝ)) 0 :=
  (twoType_isEvolutionarilyStable_iff (by norm_num) one_pos one_lt_two (by norm_num)
    (by norm_num [xbarA]) twoESS).2 ⟨rfl, by norm_num [twoESS, alphaB2]⟩

theorem threeESS_spec :
    EvolutionaryGame.IsEvolutionarilyStable
        (game 1 2 10 (threeTypeProportions (1 / 5) (1 / 5))) threeESS ∧
      typePayoff 1 2 10 (threeTypeProportions (1 / 5) (1 / 5)) (fun i => (threeESS i : ℝ))
          (fun i => (threeESS i : ℝ)) 2 <
        typePayoff 1 2 10 (threeTypeProportions (1 / 5) (1 / 5)) (fun i => (threeESS i : ℝ))
          (fun i => (threeESS i : ℝ)) 1 ∧
      typePayoff 1 2 10 (threeTypeProportions (1 / 5) (1 / 5)) (fun i => (threeESS i : ℝ))
          (fun i => (threeESS i : ℝ)) 1 <
        typePayoff 1 2 10 (threeTypeProportions (1 / 5) (1 / 5)) (fun i => (threeESS i : ℝ))
          (fun i => (threeESS i : ℝ)) 0 :=
  (threeType_isEvolutionarilyStable_iff (by norm_num) one_pos one_lt_two (by norm_num)
    (by norm_num) (by norm_num) threeESS).2
    ⟨by norm_num [xbarA], by norm_num [xbarE], rfl, by norm_num [threeESS, alphaB3], rfl⟩

/- `(0, 1/2)` is not an equilibrium with `U_A > U_B`. -/
example : ¬ (EvolutionaryGame.IsEvolutionarilyStable
      (game 1 2 10 (twoTypeProportions (1 / 5))) twoOff ∧
    typePayoff 1 2 10 (twoTypeProportions (1 / 5)) (fun i => (twoOff i : ℝ))
        (fun i => (twoOff i : ℝ)) 1 <
      typePayoff 1 2 10 (twoTypeProportions (1 / 5)) (fun i => (twoOff i : ℝ))
        (fun i => (twoOff i : ℝ)) 0) := by
  rw [twoType_isEvolutionarilyStable_iff (by norm_num) one_pos one_lt_two (by norm_num)
    (by norm_num [xbarA])]
  norm_num [twoOff, alphaB2]

/- The best-off payoffs, from the model's definitions. -/
example : typePayoff 1 2 10 (twoTypeProportions (1 / 5)) (fun i => (twoESS i : ℝ))
    (fun i => (twoESS i : ℝ)) 0 = 11 / 14 := by
  simp [typePayoff, meetProb, pairPayoff, Fin.sum_univ_two, twoESS]
  norm_num

example : typePayoff 1 2 10 (threeTypeProportions (1 / 5) (1 / 5))
    (fun i => (threeESS i : ℝ)) (fun i => (threeESS i : ℝ)) 0 = 7 / 9 := by
  simp [typePayoff, meetProb, pairPayoff, Fin.sum_univ_three, threeESS]
  norm_num

example : bestOffPayoffTwo 10 1 2 (1 / 5) = 11 / 14 := by norm_num [bestOffPayoffTwo]

example : bestOffPayoffThree 10 1 2 (1 / 5) (1 / 5) = 7 / 9 := by
  norm_num [bestOffPayoffThree]

/- Proposition 3 on this tumour, from the theorem. -/
example : typePayoff 1 2 10 (threeTypeProportions (1 / 5) (1 / 5)) (fun i => (threeESS i : ℝ))
      (fun i => (threeESS i : ℝ)) 0 <
    typePayoff 1 2 10 (twoTypeProportions (1 / 5)) (fun i => (twoESS i : ℝ))
      (fun i => (twoESS i : ℝ)) 0 :=
  typePayoff_threeType_lt_twoType (by norm_num) one_pos one_lt_two (by norm_num) (by norm_num)
    (by norm_num) twoESS threeESS twoESS_spec threeESS_spec

/- At `x_E = 0` the two best-off payoffs agree. -/
example : bestOffPayoffThree 10 1 2 (1 / 5) 0 = bestOffPayoffTwo 10 1 2 (1 / 5) := by
  norm_num [bestOffPayoffThree, bestOffPayoffTwo]

/- The two-type best-off payoff increases from one to two A-cells. -/
example : bestOffPayoffTwo 10 1 2 (1 / 10) < bestOffPayoffTwo 10 1 2 (1 / 5) :=
  bestOffPayoffTwo_strictMonoOn (by norm_num) one_pos one_lt_two
    (by norm_num [xbarA]) (by norm_num [xbarA]) (by norm_num)

/-! ### Above the threshold -/

/-- The equilibrium `(0, 1, 1)`. -/
noncomputable def highESS : Fin 3 → unitInterval :=
  ![⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, ⟨1, zero_le_one, le_rfl⟩]

/- With five A-cells, two B-cells and three E-cells there is no equilibrium with
`U_A > U_B > U_E`. -/
example : ¬ ∃ s : Fin 3 → unitInterval,
    EvolutionaryGame.IsEvolutionarilyStable (game 1 2 10 (threeTypeProportions (1 / 2) (3 / 10)))
        s ∧
      typePayoff 1 2 10 (threeTypeProportions (1 / 2) (3 / 10)) (fun i => (s i : ℝ))
          (fun i => (s i : ℝ)) 2 <
        typePayoff 1 2 10 (threeTypeProportions (1 / 2) (3 / 10)) (fun i => (s i : ℝ))
          (fun i => (s i : ℝ)) 1 ∧
      typePayoff 1 2 10 (threeTypeProportions (1 / 2) (3 / 10)) (fun i => (s i : ℝ))
          (fun i => (s i : ℝ)) 1 <
        typePayoff 1 2 10 (threeTypeProportions (1 / 2) (3 / 10)) (fun i => (s i : ℝ))
          (fun i => (s i : ℝ)) 0 := by
  rw [threeType_exists_isEvolutionarilyStable_iff (by norm_num) one_pos one_lt_two (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num [xbarA]

/- With five A-cells the aggression on A is `0`, and `(0, 1, 1)` is evolutionarily stable with
`U_A > U_B = U_E`. -/
example : alphaAHigh 10 1 2 (1 / 2) = 0 := by norm_num [alphaAHigh, xbarA]

example : EvolutionaryGame.IsEvolutionarilyStable
    (game 1 2 10 (threeTypeProportions (1 / 2) (3 / 10))) highESS :=
  (threeType_isEvolutionarilyStable_high (by norm_num) one_pos one_lt_two (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [xbarA]) highESS
    (by norm_num [highESS, alphaAHigh, xbarA]) rfl rfl).1

/- With six A-cells the aggression on A is `1/10`. -/
example : alphaAHigh 10 1 2 (3 / 5) = 1 / 10 := by norm_num [alphaAHigh, xbarA]

end DomainsTest.Biology.CancerGenomics.HawkDoveHeterogeneity
