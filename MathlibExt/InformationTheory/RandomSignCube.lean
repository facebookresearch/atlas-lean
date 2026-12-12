/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`openai/math`, revision `3344da59991ed94f9ba711217b29c1d760badfa6`:

* `lean/ComparatorChallenges/CourtadeKumar.lean`, lines 21–30: the coordinate product in
  `bitFlipMass` and the uniform average over a Boolean statistic’s level set in
  `randomSignJointMass_statistic`.
* `lean/ComparatorChallenges/SoftChannel204.lean`, lines 13–15, 28–29 and 60–64: the sign
  convention, conditional sign factor and uniform joint mass used in `signMass` and
  `randomSignJointMass`, with correlation `ρ = 1 − 2ε`.

Project author: OpenAI (`lean/formalization.yaml`). Neither source file names an individual
author or gives a file-specific copyright notice. The project is licensed under the Apache
License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.InformationTheory.MutualInformation

/-!
# Randomized signs observed through binary-cube noise

A sign profile assigns `+1` with probability `(1 + u x) / 2` to an input word `x`.
The product kernel connects independent bit flips to the canonical Fourier noise operator.

For the Boolean-statistic experiment, see Courtade and Kumar,
*Which Boolean Functions Maximize Mutual Information on Noisy Inputs?*
([2014](https://doi.org/10.1109/TIT.2014.2326877)).
-/

@[expose] public section

namespace BooleanCube

variable {n : ℕ}

/-- The product over coordinates of `1 − ε` where `xᵢ = yᵢ` and `ε` where they differ.
For `0 ≤ ε ≤ 1` it is the probability of obtaining `y` by independently flipping each bit of `x`. -/
def bitFlipMass (ε : ℝ) (x y : BoolCube n) : ℝ :=
  ∏ i, if x i = y i then 1 - ε else ε

/-- For every real `ρ`, the flip mass at `ε = (1 − ρ)/2` is the product over `i` of
`(1 + ρ σ(xᵢ) σ(yᵢ))/2`, where `σ(true) = 1` and `σ(false) = −1`. -/
theorem bitFlipMass_eq_signKernel (ρ : ℝ) (x y : BoolCube n) :
    bitFlipMass ((1 - ρ) / 2) x y = ∏ i, (1 + ρ * cubeVal (x i) * cubeVal (y i)) / 2 := by
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> cases y i <;> simp [cubeVal] <;> ring

/-- For every real `ε`, summing `bitFlipMass ε x y · f(y)` over `y` gives the noise
operator `T_{1−2ε} f` at `x`. For `0 ≤ ε ≤ 1` the sum is the conditional expectation of `f`
after independently flipping the bits of `x`. -/
theorem sum_bitFlipMass_mul (ε : ℝ) (f : BoolCube n → ℝ) (x : BoolCube n) :
    ∑ y, bitFlipMass ε x y * f y = boolNoiseOp (1 - 2 * ε) f x := by
  have h (y : BoolCube n) := bitFlipMass_eq_signKernel (1 - 2 * ε) x y
  have he : (1 - (1 - 2 * ε)) / 2 = ε := by ring
  simp only [he] at h
  simp only [boolNoiseOp, h]

/-- For any real `ε` and word `x`, summing the flip weights over all output words gives one. -/
theorem sum_bitFlipMass (ε : ℝ) (x : BoolCube n) : ∑ y, bitFlipMass ε x y = 1 := by
  simpa using sum_bitFlipMass_mul ε (fun _ ↦ 1) x

/-- The sign weight `(1 + σ(b) v)/2`, with `σ(true) = 1` and `σ(false) = −1`. For
`−1 ≤ v ≤ 1` the two weights are probabilities. -/
noncomputable def signMass (v : ℝ) (b : Bool) : ℝ := (1 + cubeVal b * v) / 2

/-- The real weight `2⁻ⁿ ∑ₓ signMass (u x) b · bitFlipMass ε x y`. For `0 ≤ ε ≤ 1` and
`−1 ≤ u(x) ≤ 1`, this is the joint mass of sign `b` and word `y`: given the uniform input `x`,
the randomized sign and the coordinate flips are independent. -/
noncomputable def randomSignJointMass (ε : ℝ) (u : BoolCube n → ℝ) (b : Bool)
    (y : BoolCube n) : ℝ :=
  (∑ x, signMass (u x) b * bitFlipMass ε x y) / (2 : ℝ) ^ n

private theorem signMass_add (v : ℝ) : signMass v false + signMass v true = 1 := by
  simp [signMass, cubeVal]
  ring

private theorem bitFlipMass_swap (ε : ℝ) (x y : BoolCube n) :
    bitFlipMass ε x y = bitFlipMass ε y x := by simp only [bitFlipMass, eq_comm]

/-- The noisy word stays uniform, regardless of the randomized sign profile. -/
theorem sum_randomSignJointMass (ε : ℝ) (u : BoolCube n → ℝ) (y : BoolCube n) :
    ∑ b, randomSignJointMass ε u b y = 1 / (2 : ℝ) ^ n := by
  simp only [Fintype.sum_bool, randomSignJointMass, ← add_div, ← Finset.sum_add_distrib]
  have h (x : BoolCube n) : signMass (u x) false * bitFlipMass ε x y +
      signMass (u x) true * bitFlipMass ε x y = bitFlipMass ε y x := by
    rw [← add_mul, signMass_add, one_mul, bitFlipMass_swap]
  simp only [add_comm (signMass _ true * _), h, sum_bitFlipMass]

/-- A deterministic Boolean statistic is the corresponding extremal sign profile: the joint
mass is the average bit-flip mass restricted to the level set of that statistic. -/
theorem randomSignJointMass_statistic (ε : ℝ) (f : BoolCube n → Bool) (b : Bool) (y : BoolCube n) :
    randomSignJointMass ε (cubeVal ∘ f) b y =
      (∑ x, if f x = b then bitFlipMass ε x y else 0) / (2 : ℝ) ^ n := by
  unfold randomSignJointMass
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  cases b <;> cases h : f x <;> norm_num [Function.comp_def, h, signMass, cubeVal]

/-- For `0 ≤ ε ≤ 1` and `−1 ≤ u(x) ≤ 1` for every word `x`, every value
`randomSignJointMass ε u b y` is nonnegative. -/
theorem randomSignJointMass_nonneg (ε : ℝ) (hε : ε ∈ Set.Icc 0 1) (u : BoolCube n → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (-1) 1) (b : Bool) (y : BoolCube n) :
    0 ≤ randomSignJointMass ε u b y := by
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg
  · have hx := hu x
    rcases hx with ⟨hlo, hhi⟩
    cases b <;> simp [signMass, cubeVal] <;> linarith
  · apply Finset.prod_nonneg
    intro i _
    split <;> linarith [hε.1, hε.2]

/-- The law of the randomized sign and noisy word. For `0 ≤ ε ≤ 1` and `−1 ≤ u(x) ≤ 1`
for every word `x`, its mass at `(b, y)` is `randomSignJointMass ε u b y`. The corresponding
noise correlation `ρ = 1 − 2ε` ranges over `[-1, 1]`. -/
noncomputable def randomSignJoint (ε : ℝ) (hε : ε ∈ Set.Icc 0 1) (u : BoolCube n → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (-1) 1) : PMF (Bool × BoolCube n) := by
  classical
  refine PMF.ofFintype (fun z ↦ ENNReal.ofReal (randomSignJointMass ε u z.1 z.2)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ randomSignJointMass_nonneg ε hε u hu z.1 z.2),
    Fintype.sum_prod_type_right]
  simp only [sum_randomSignJointMass, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_one_div]
  simp

/-- For `0 ≤ ε ≤ 1` and `−1 ≤ u(x) ≤ 1` for every word `x`, the mass of
`randomSignJoint ε hε u hu` at `(b, y)` is `ENNReal.ofReal (randomSignJointMass ε u b y)`. -/
@[simp] theorem randomSignJoint_apply (ε : ℝ) (hε : ε ∈ Set.Icc 0 1) (u : BoolCube n → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (-1) 1) (b : Bool) (y : BoolCube n) :
    randomSignJoint ε hε u hu (b, y) = ENNReal.ofReal (randomSignJointMass ε u b y) := rfl

/-- For `0 ≤ ε ≤ 1` and `−1 ≤ u(x) ≤ 1` for every word `x`, the real number that the mass of
`randomSignJoint ε hε u hu` at `(b, y)` gives is `randomSignJointMass ε u b y`. -/
theorem toReal_randomSignJoint_apply (ε : ℝ) (hε : ε ∈ Set.Icc 0 1) (u : BoolCube n → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (-1) 1) (b : Bool) (y : BoolCube n) :
    (randomSignJoint ε hε u hu (b, y)).toReal = randomSignJointMass ε u b y := by
  rw [randomSignJoint_apply, ENNReal.toReal_ofReal (randomSignJointMass_nonneg ε hε u hu b y)]

/-- Mutual information in nats for the joint mass `p` of the sign and noisy word. It is the
sum over `(b,y)` of `p(b,y) log(p(b,y)/(p_B(b) p_Y(y)))`, where `p_B` and `p_Y` are the
marginals. An atom of mass zero contributes zero. -/
noncomputable def randomSignMutualInfo (ε : ℝ) (hε : ε ∈ Set.Icc 0 1) (u : BoolCube n → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (-1) 1) : ℝ :=
  InformationTheory.mutualInfo (randomSignJoint ε hε u hu)

end BooleanCube
