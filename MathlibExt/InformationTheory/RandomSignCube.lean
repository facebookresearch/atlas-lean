/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.InformationTheory.MutualInformation

/-!
# Randomized signs observed through binary-cube noise

A sign profile assigns `+1` with probability `(1 + u x) / 2` to an input word `x`.
The product kernel connects independent bit flips to the canonical Fourier noise operator.

Sources: *Courtade–Kumar*, definitions of the finite joint law, and *SoftChannel204*,
definitions of the sign kernel and randomized profile, at openai/math revision
`3344da59991ed94f9ba711217b29c1d760badfa6`.
-/

@[expose] public section

namespace BooleanCube

variable {n : ℕ}

/-- Probability of obtaining `y` from `x` by flipping each bit independently with probability
`ε`, for `0 ≤ ε ≤ 1`. -/
def bitFlipMass (ε : ℝ) (x y : BoolCube n) : ℝ :=
  ∏ i, if x i = y i then 1 - ε else ε

/-- The product in the Fourier kernel is the bit-flip mass for `ε = (1-ρ)/2`. This covers
negative correlations as well as the `0 ≤ ρ ≤ 1` range corresponding to `ε ≤ 1/2`. -/
theorem bitFlipMass_eq_signKernel (ρ : ℝ) (x y : BoolCube n) :
    bitFlipMass ((1 - ρ) / 2) x y = ∏ i, (1 + ρ * cubeVal (x i) * cubeVal (y i)) / 2 := by
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> cases y i <;> simp [cubeVal] <;> ring

/-- Conditional expectation after independent bit flips in terms of the existing noise
operator. -/
theorem sum_bitFlipMass_mul (ε : ℝ) (f : BoolCube n → ℝ) (x : BoolCube n) :
    ∑ y, bitFlipMass ε x y * f y = boolNoiseOp (1 - 2 * ε) f x := by
  have h (y : BoolCube n) := bitFlipMass_eq_signKernel (1 - 2 * ε) x y
  have he : (1 - (1 - 2 * ε)) / 2 = ε := by ring
  simp only [he] at h
  simp only [boolNoiseOp, h]

/-- The total mass of the conditional output law is one. -/
theorem sum_bitFlipMass (ε : ℝ) (x : BoolCube n) : ∑ y, bitFlipMass ε x y = 1 := by
  simpa using sum_bitFlipMass_mul ε (fun _ ↦ 1) x

/-- The conditional sign mass for a profile value `v ∈ [-1,1]`, with `true` denoting `+1`. -/
noncomputable def signMass (v : ℝ) (b : Bool) : ℝ := (1 + cubeVal b * v) / 2

/-- Joint mass of the randomized sign and the noisy word. Conditional on the uniform input,
the sign and the coordinate flips are independent. -/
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

/-- The randomized sign and noisy word form a joint probability mass function. This uses
`ε ∈ [0,1]` so the corresponding sign parameter ranges over the whole interval `[-1,1]`. -/
noncomputable def randomSignJoint (ε : ℝ) (hε : ε ∈ Set.Icc 0 1) (u : BoolCube n → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (-1) 1) : PMF (Bool × BoolCube n) := by
  classical
  have hnon (b : Bool) (y : BoolCube n) : 0 ≤ randomSignJointMass ε u b y := by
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
  refine PMF.ofFintype (fun z ↦ ENNReal.ofReal (randomSignJointMass ε u z.1 z.2)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hnon z.1 z.2), Fintype.sum_prod_type_right]
  simp only [sum_randomSignJointMass, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_one_div]
  simp

/-- Finite mutual information, in nats, between the randomized sign and the noisy observation.
The canonical finite joint-law API interprets each zero atomic contribution as zero. -/
noncomputable def randomSignMutualInfo (ε : ℝ) (hε : ε ∈ Set.Icc 0 1) (u : BoolCube n → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (-1) 1) : ℝ :=
  InformationTheory.mutualInfo (randomSignJoint ε hε u hu)

end BooleanCube
