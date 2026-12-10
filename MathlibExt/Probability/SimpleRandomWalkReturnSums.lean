/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SimpleRandomWalkMaximum
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import MathlibExt.Probability.IndianBuffet
import MathlibExt.Probability.LocalDeMoivreLaplace
import Mathlib.Probability.UniformOn
import Mathlib.Analysis.PSeries

/-!
# Returns to the origin on the line and square lattice

Encode each planar step by the changes to the sum and difference of the coordinates.
The two resulting sign words both have to be balanced for a return. The local binomial
limit at the center then gives the asymptotics in both dimensions.
-/

open MeasureTheory Finset Filter Asymptotics
open scoped ENNReal Topology
open MathlibExt.Probability.IndianBuffet (onesCount card_filter_onesCount_eq)
open ProbabilityTheory.SimpleRandomWalkMaximum (walkPosition)

namespace ProbabilityTheory.SimpleRandomWalk

private lemma uniform_univ_apply {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) [DecidablePred (· ∈ s)] :
    uniformOn Set.univ s = (#{x : α | x ∈ s} : ℝ≥0∞) / Fintype.card α := by
  have he : s = (↑(univ.filter (· ∈ s)) : Set α) := by ext; simp
  rw [uniformOn_univ]
  congr 1
  exact (congrArg Measure.count he).trans (Measure.count_apply_finset _)

-- Count step words by sampling uniform codes on a finite alphabet. The walk itself may be
-- defined on any probability space, and its increments are actual lattice vectors.
private lemma prob_return_of_code {Ω α G : Type*} [MeasurableSpace Ω]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [AddCommMonoid G] [Countable G] [MeasurableSpace G] [DiscreteMeasurableSpace G] [DecidableEq G]
    {μ : Measure Ω} {X : ℕ → Ω → G} (hi : iIndepFun X μ)
    {s : Finset G} (hlaw : ∀ i, HasLaw (X i) (Measure.uniformOfFinset s) μ)
    (f : α → G) (hinj : Function.Injective f) (hs : univ.image f = s) (m : ℕ) :
    μ.real {ω | ∑ i ∈ range m, X i ω = 0} =
      (#{w : Fin m → α | ∑ i, f (w i) = 0} : ℝ) / Fintype.card α ^ m := by
  classical
  let U : Measure α := uniformOn Set.univ
  have hmap : MeasurePreserving f U (Measure.uniformOfFinset s) := by
    refine ⟨measurable_of_finite f, ?_⟩
    ext t ht
    dsimp only [U]
    rw [Measure.map_apply (measurable_of_finite f) ht, uniform_univ_apply,
      Measure.uniformOfFinset_apply, ← hs, filter_image, card_image_of_injective _ hinj,
      card_image_of_injective _ hinj, card_univ]
    rfl
  have hne : s.Nonempty := hs ▸ univ_nonempty.image f
  have : IsProbabilityMeasure (Measure.uniformOfFinset s) := ⟨by
    rw [Measure.uniformOfFinset_apply]; simp only [Set.mem_univ, filter_true]
    exact ENNReal.div_self (by exact_mod_cast hne.card_ne_zero) (ENNReal.natCast_ne_top _)⟩
  let P := Measure.pi (fun _ : Fin m ↦ U)
  let F (w : Fin m → α) (i : Fin m) := f (w i)
  have hF : MeasurePreserving F P (Measure.pi fun _ ↦ Measure.uniformOfFinset s) :=
    measurePreserving_pi _ _ (fun _ ↦ hmap)
  have hX := (hi.precomp (Fin.val_injective (n := m))).hasLaw_pi (fun i : Fin m ↦ hlaw i.val)
  let p (w : Fin m → G) := ∑ i, w i = 0
  have hp : MeasurableSet {w | p w} := .of_discrete
  have eqs (ω : Ω) : (∑ i ∈ range m, X i ω = 0) ↔ p (fun i ↦ X i.val ω) := by
    rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [eqs]
  rw [hX.measureReal_eq hp, ← hF.hasLaw.measureReal_eq hp, measureReal_def]
  have hU : P = uniformOn Set.univ := by
    simpa only [P, U, Set.pi_univ] using
      (uniformOn_pi (ι := Fin m) (f := fun _ ↦ (Set.univ : Set α))).symm
  rw [hU, uniform_univ_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rfl

private def signStep (b : Bool) : ℤ := if b then 1 else -1

private def axisStep : Bool × Bool → ℤ × ℤ
  | (true, true) => (1, 0)
  | (false, false) => (-1, 0)
  | (true, false) => (0, 1)
  | (false, true) => (0, -1)

private lemma sign_sum {m : ℕ} (w : Fin m → Bool) :
    ∑ i, signStep (w i) = 2 * (onesCount w : ℤ) - m := by
  have h (i : Fin m) : signStep (w i) = 2 * (if w i = true then 1 else 0) - 1 := by
    cases w i <;> simp [signStep]
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, sum_boole]
  simp [onesCount]

private lemma balanced_count (n : ℕ) :
    #{w : Fin (2 * n) → Bool | ∑ i, signStep (w i) = 0} = n.centralBinom := by
  have h (w : Fin (2 * n) → Bool) : (∑ i, signStep (w i) = 0) ↔ onesCount w = n := by
    rw [sign_sum]; omega
  simp_rw [h]
  exact card_filter_onesCount_eq _

private lemma axis_balanced {m : ℕ} (w : Fin m → Bool × Bool) :
    (∑ i, axisStep (w i) = 0) ↔ (∑ i, signStep (w i).1 = 0) ∧ (∑ i, signStep (w i).2 = 0) := by
  have h₁ (v : Bool × Bool) : signStep v.1 = (axisStep v).1 + (axisStep v).2 := by decide +revert
  have h₂ (v : Bool × Bool) : signStep v.2 = (axisStep v).1 - (axisStep v).2 := by decide +revert
  simp_rw [h₁ (w _), h₂ (w _)]
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, sum_add_distrib, sum_sub_distrib]
  change (_ = (0 : ℤ) ∧ _ = (0 : ℤ)) ↔ _
  omega

private lemma balanced_count_plane (n : ℕ) :
    #{w : Fin (2 * n) → Bool × Bool | ∑ i, axisStep (w i) = 0} = n.centralBinom ^ 2 := by
  let B : Finset (Fin (2 * n) → Bool) := univ.filter fun w ↦ ∑ i, signStep (w i) = 0
  have h : #{w : Fin (2 * n) → Bool × Bool | ∑ i, axisStep (w i) = 0} = #(B ×ˢ B) := by
    apply card_equiv (Equiv.arrowProdEquivProdArrow _ _ _)
    intro w
    simpa [B, Equiv.arrowProdEquivProdArrow] using axis_balanced w
  rw [h, card_product, ← sq, show B.card = n.centralBinom from balanced_count n]

/-- **Even-time return probability on the integer line.** A simple symmetric walk starting at
zero with independent increments uniform on $\{-1,1\}$ is at zero at time $2n$ with
probability $\binom{2n}{n}/4^n$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[§3.1, opening display, p. 113](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=121), specialized to $k=0$; see also the
[proof of Theorem 5.4.4, p. 289](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=297). -/
public theorem line_return_even {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℤ}
    (hi : iIndepFun X μ) (hlaw : ∀ i, HasLaw (X i) (Measure.uniformOfFinset {1, -1}) μ) (n : ℕ) :
    μ.real {ω | walkPosition X (2 * n) ω = 0} = (n.centralBinom : ℝ) / 4 ^ n := by
  have h := prob_return_of_code hi hlaw signStep (by decide) (by decide) (2 * n)
  rw [balanced_count] at h
  norm_num [walkPosition, pow_mul] at h ⊢
  exact h

/-- **Even-time return probability on the square lattice.** For a walk starting at the origin
with independent steps uniform on the four coordinate unit directions, the probability of
being at the origin at time $2n$ is $\bigl(\binom{2n}{n}/4^n\bigr)^2$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., proof of Theorem 5.4.4,
[§5.4, pp. 289–290](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=297). -/
public theorem plane_return_even {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℤ × ℤ} (hi : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (Measure.uniformOfFinset {(1, 0), (-1, 0), (0, 1), (0, -1)}) μ)
    (n : ℕ) :
    μ.real {ω | ∑ i ∈ range (2 * n), X i ω = 0} = ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 := by
  have h := prob_return_of_code hi hlaw axisStep (by decide) (by decide) (2 * n)
  rw [balanced_count_plane, Fintype.card_prod, Fintype.card_bool, Nat.cast_pow] at h
  rw [h, div_pow, ← pow_mul, Nat.mul_comm n 2]
  norm_num

private lemma sign_sum_odd_ne_zero {n : ℕ} (w : Fin (2 * n + 1) → Bool) :
    ∑ i, signStep (w i) ≠ 0 := by rw [sign_sum]; omega

/-- **Absence of odd-time returns on the line.** A walk on $\mathbb Z$ started at zero with
independent fair unit steps has probability zero of being at zero after $2n+1$ steps.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., §5.4, proof of Theorem 5.4.4,
[p. 289](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=297). -/
public theorem line_return_odd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℤ}
    (hi : iIndepFun X μ) (hlaw : ∀ i, HasLaw (X i) (Measure.uniformOfFinset {1, -1}) μ) (n : ℕ) :
    μ.real {ω | walkPosition X (2 * n + 1) ω = 0} = 0 := by
  change μ.real {ω | ∑ i ∈ range (2 * n + 1), X i ω = 0} = 0
  rw [prob_return_of_code hi hlaw signStep (by decide) (by decide)]
  simp [sign_sum_odd_ne_zero]

/-- **Absence of odd-time returns on the square lattice.** A walk on $\mathbb Z^2$ started at
the origin with independent steps uniform on the four coordinate unit directions has
probability zero of being at the origin after $2n+1$ steps.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., §5.4, proof of Theorem 5.4.4,
[p. 289](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=297). -/
public theorem plane_return_odd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℤ × ℤ} (hi : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (Measure.uniformOfFinset {(1, 0), (-1, 0), (0, 1), (0, -1)}) μ)
    (n : ℕ) : μ.real {ω | ∑ i ∈ range (2 * n + 1), X i ω = 0} = 0 := by
  rw [prob_return_of_code hi hlaw axisStep (by decide) (by decide)]
  simp [axis_balanced, sign_sum_odd_ne_zero]

private noncomputable def centralMass (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

private lemma centralMass_asymptotic : centralMass ~[atTop]
    (fun n : ℕ ↦ (Real.sqrt (Real.pi * n))⁻¹) := by
  have h := local_deMoivreLaplace_half_of_tendsto (k := fun _ ↦ 0) (x := 0) (by simp)
  unfold centralMass
  simpa [Nat.centralBinom, binomProbHalf, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    using h

private lemma centralMass_sq_asymptotic : (fun n ↦ centralMass n ^ 2) ~[atTop]
    (fun n : ℕ ↦ (Real.pi * n)⁻¹) := by
  refine (centralMass_asymptotic.pow 2).trans_eventuallyEq (.of_forall fun n ↦ ?_)
  change (Real.sqrt (Real.pi * n))⁻¹ ^ 2 = _
  rw [inv_pow, Real.sq_sqrt (by positivity)]

private lemma not_summable_centralMass_sq : ¬ Summable (fun n ↦ centralMass n ^ 2) := by
  intro h
  have hs := (centralMass_sq_asymptotic.summable_iff_nat.mp h).mul_left Real.pi
  apply Real.not_summable_one_div_natCast (hs.congr fun n ↦ ?_)
  simp [mul_inv_rev, Real.pi_ne_zero, one_div, mul_comm (n : ℝ)⁻¹]

/-- **Return asymptotic and divergent return sum on the line.** For the simple symmetric walk
on $\mathbb Z$ begun at zero, the probability of being at zero at time $2n$ is asymptotic to
$1/\sqrt{\pi n}$, and the sum of these return probabilities over $n\ge0$ is infinite.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[§5.4, Theorem 5.4.3(iii) and proof of Theorem 5.4.4, p. 289](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=297). The proof gives
the asymptotic; the divergence statement here is the even-time form of the all-time criterion. -/
public theorem line_return_asymptotic_and_tsum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℤ} (hi : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (Measure.uniformOfFinset {1, -1}) μ) :
    ((fun n ↦ μ.real {ω | walkPosition X (2 * n) ω = 0}) ~[atTop]
      (fun n : ℕ ↦ (Real.sqrt (Real.pi * n))⁻¹)) ∧
      ∑' n, μ {ω | walkPosition X (2 * n) ω = 0} = ∞ := by
  have hm (n) : μ.real {ω | walkPosition X (2 * n) ω = 0} = centralMass n :=
    line_return_even hi hlaw n
  constructor
  · simpa only [hm] using centralMass_asymptotic
  · have := hi.isProbabilityMeasure
    by_contra h
    have hs := ENNReal.summable_toReal h
    simp_rw [← measureReal_def, hm] at hs
    apply not_summable_centralMass_sq (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ ?_) hs)
    rw [← hm, sq]
    exact mul_le_of_le_one_right measureReal_nonneg measureReal_le_one

/-- **Return asymptotic and divergent return sum on the square lattice.** For the simple
symmetric walk on $\mathbb Z^2$ begun at the origin, the probability of being at the origin at
time $2n$ is asymptotic to $1/(\pi n)$, and the sum of these probabilities over $n\ge0$ is
infinite.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[§5.4, Theorem 5.4.3(iii) and proof of Theorem 5.4.4, p. 289](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=297). The proof gives
the asymptotic; the divergence statement here is the even-time form of the all-time criterion. -/
public theorem plane_return_asymptotic_and_tsum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℤ × ℤ} (hi : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (Measure.uniformOfFinset {(1, 0), (-1, 0), (0, 1), (0, -1)}) μ) :
    ((fun n ↦ μ.real {ω | ∑ i ∈ range (2 * n), X i ω = 0}) ~[atTop]
      (fun n : ℕ ↦ (Real.pi * n)⁻¹)) ∧
      ∑' n, μ {ω | ∑ i ∈ range (2 * n), X i ω = 0} = ∞ := by
  have hm (n) : μ.real {ω | ∑ i ∈ range (2 * n), X i ω = 0} = centralMass n ^ 2 :=
    plane_return_even hi hlaw n
  constructor
  · simpa only [hm] using centralMass_sq_asymptotic
  · by_contra h
    have hs := ENNReal.summable_toReal h
    simp only [← measureReal_def, hm, not_summable_centralMass_sq] at hs

end ProbabilityTheory.SimpleRandomWalk
