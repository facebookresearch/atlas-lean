/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteConditioning

/-!
# Finite group fairness criteria for scores and classifiers

These criteria depend only on the joint law of the output, group, and binary label. A finite
weighted sample space can include the randomness used to produce the output. We index groups
by the support of the group law.

Groupwise calibration and class-conditional mean balance are the finite score criteria of
Kleinberg, Mullainathan and Raghavan, *Inherent Trade-Offs in the Fair Determination of Risk
Scores* (ITCS 2017; [arXiv:1609.05807v2](https://arxiv.org/pdf/1609.05807), §1.1, p. 4,
conditions (A), (B), and (C)). Calibration is almost-sure equality on the finite space, or
equivalently equality of the positive-label probability to the score in each non-null
score/group cell. Class balance compares means, not full score distributions.

Equalized odds is conditional independence given the label (Hardt, Price and Srebro,
*Equality of Opportunity in Supervised Learning* (NeurIPS 2016), [Definition 2.1 and §2.2,
pp. 3–4](https://home.ttic.edu/~nati/Publications/HardtPriceSrebro2016.pdf)). For binary outputs
it reduces to equality of the positive prediction rates in each class. Statistical parity is
unconditional independence (ibid., §1, pp. 1–2, under demographic parity for decisions).
-/

@[expose] public section

namespace Cslib.MachineLearning.FiniteGroupFairness

open MathlibExt.Probability.FiniteConditioning
open scoped BigOperators

variable {Ω G B : Type*} [Fintype Ω] [Fintype G] [DecidableEq G] [DecidableEq B]

/-- A finite probability law with group membership and binary labels. Every group has positive
mass; `true` is the positive class. Individual atoms may have zero mass. -/
structure JointLaw (Ω G : Type*) [Fintype Ω] [Fintype G] [DecidableEq G] where
  weight : Ω → ℝ
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  sum_weight : ∑ ω, weight ω = 1
  group : Ω → G
  label : Ω → Bool
  group_pos : ∀ a, 0 < cellMass weight group a

namespace JointLaw

variable (P : JointLaw Ω G)

/-- The joint mass of group `a` and label `y`. -/
noncomputable def classMass (a : G) (y : Bool) : ℝ :=
  cellMass P.weight (fun ω => (P.group ω, P.label ω)) (a, y)

/-- The probability of output `b` in a group/class cell. The cell mean returns `0` on empty
cells by convention; this value is never used as a conditional probability in equalized odds. -/
noncomputable def classOutputProbability (output : Ω → B) (b : B) (a : G) (y : Bool) : ℝ :=
  cellMean P.weight (fun ω => (P.group ω, P.label ω)) (fun ω => if output ω = b then 1 else 0)
    (a, y)

open scoped Classical in
/-- The finite almost-sure calibration condition `E[Y | S, A] = S`: compare the conditional
mean of the positive-label indicator to the score at every positive-weight atom. -/
def CalibrationWithinGroups (score : Ω → Set.Icc (0 : ℝ) 1) : Prop :=
  ∀ ω, 0 < P.weight ω →
    cellMean P.weight (fun x => (score x, P.group x)) (fun x => if P.label x then 1 else 0)
      (score ω, P.group ω) = (score ω : ℝ)

open scoped Classical in
/-- Groupwise calibration is equivalent to `P(Y = 1 | S = s, A = a) = s` in every
positive-mass score/group cell. No equation is required at null cells. -/
theorem calibrationWithinGroups_iff (score : Ω → Set.Icc (0 : ℝ) 1) :
    P.CalibrationWithinGroups score ↔
      ∀ s a, 0 < cellMass P.weight (fun ω => (score ω, P.group ω)) (s, a) →
        cellMass P.weight (fun ω => ((score ω, P.group ω), P.label ω)) ((s, a), true) /
          cellMass P.weight (fun ω => (score ω, P.group ω)) (s, a) = (s : ℝ) := by
  have hmean (s : Set.Icc (0 : ℝ) 1) (a : G) :
      cellMean P.weight (fun ω => (score ω, P.group ω)) (fun ω => if P.label ω then 1 else 0)
          (s, a) =
        cellMass P.weight (fun ω => ((score ω, P.group ω), P.label ω)) ((s, a), true) /
          cellMass P.weight (fun ω => (score ω, P.group ω)) (s, a) := by
    unfold cellMean
    congr 1
    simp only [cellMass, Finset.sum_filter, Prod.mk.injEq]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hs : (score ω, P.group ω) = (s, a) <;> cases hy : P.label ω <;>
      simp_all only [Prod.mk.injEq, Bool.false_eq_true, and_false, ↓reduceIte, mul_zero, and_true,
        mul_one]
  unfold CalibrationWithinGroups
  simp only [hmean]
  constructor
  · intro h s a hpos
    rw [cellMass, Finset.sum_pos_iff_of_nonneg (fun ω _ => P.weight_nonneg ω)] at hpos
    obtain ⟨ω, hω, hp⟩ := hpos
    rw [Finset.mem_filter_univ] at hω
    have hs := congrArg Prod.fst hω
    have ha := congrArg Prod.snd hω
    dsimp at hs ha
    subst s
    subst a
    exact h ω hp
  · intro h ω hp
    apply h
    unfold cellMass
    exact lt_of_lt_of_le hp (Finset.single_le_sum (fun x _ => P.weight_nonneg x) (by simp))

/-- Balance for label `y`: every group/class cell must have positive mass, and the conditional
mean score in that class must be the same in all groups. Set `y = true` for positive-class
balance and `y = false` for negative-class balance. -/
def ClassBalance (score : Ω → Set.Icc (0 : ℝ) 1) (y : Bool) : Prop :=
  (∀ a, 0 < P.classMass a y) ∧
    ∀ a a', cellMean P.weight (fun ω => (P.group ω, P.label ω)) (fun ω => (score ω : ℝ)) (a, y) =
      cellMean P.weight (fun ω => (P.group ω, P.label ω)) (fun ω => (score ω : ℝ)) (a', y)

/-- Equalized odds: in a fixed label class, all positive-mass groups have the same full
conditional output law. Equality of these point masses is conditional independence of the
output and group given the label, since the output has finite support. There is no condition
on a label or group/class cell of zero mass. -/
def EqualizedOdds (output : Ω → B) : Prop :=
  ∀ y a a', 0 < P.classMass a y → 0 < P.classMass a' y →
    ∀ b, P.classOutputProbability output b a y = P.classOutputProbability output b a' y

/-- Statistical parity: the joint output/group probability factors into the corresponding
marginal probabilities, without conditioning on the label. -/
def StatisticalParity (output : Ω → B) : Prop :=
  ∀ b a, cellMass P.weight (fun ω => (output ω, P.group ω)) (b, a) =
    cellMass P.weight output b * cellMass P.weight P.group a

private theorem classOutputProbability_false (output : Ω → Bool) (a : G) (y : Bool)
    (h : 0 < P.classMass a y) :
    P.classOutputProbability output false a y = 1 - P.classOutputProbability output true a y := by
  apply mul_left_cancel₀ h.ne'
  rw [mul_sub, mul_one]
  unfold classOutputProbability
  change cellMass P.weight _ _ * _ = cellMass P.weight _ _ - cellMass P.weight _ _ * _
  rw [cellMass_mul_cellMean P.weight_nonneg, cellMass_mul_cellMean P.weight_nonneg,
    eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  unfold cellMass
  apply Finset.sum_congr rfl
  intro ω _
  cases output ω <;> simp

/-- For a binary classifier, equalized odds is exactly equality of the true-positive rates
(`y = true`) and false-positive rates (`y = false`) across groups on the positive-mass domain.
For general scores, equality of a single rate or mean does not express the full conditional law. -/
theorem equalizedOdds_iff_binary_rates (output : Ω → Bool) :
    P.EqualizedOdds output ↔
      ∀ y a a', 0 < P.classMass a y → 0 < P.classMass a' y →
        P.classOutputProbability output true a y = P.classOutputProbability output true a' y := by
  constructor
  · intro h y a a' ha ha'
    exact h y a a' ha ha' true
  · intro h y a a' ha ha' b
    cases b with
    | false => rw [P.classOutputProbability_false output a y ha,
        P.classOutputProbability_false output a' y ha', h y a a' ha ha']
    | true => exact h y a a' ha ha'

end JointLaw

end Cslib.MachineLearning.FiniteGroupFairness
