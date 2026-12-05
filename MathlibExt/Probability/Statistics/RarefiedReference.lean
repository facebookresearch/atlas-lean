/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Testing a reference contrast in compositional count data

Fix a set of reference categories and a target outside it. The null concerns the **entire**
normalized vector on their union, not just the target's share. The input to the test is a matrix
of observed counts and a vector of traits. Each row contributes one uniform subset of distinct
positions from the target and reference categories, at the smallest observed total across rows.
The response is the number of target positions in that subset. A zero minimum gives no test.

`testProbability` enumerates these equally likely choices rather than using a random seed. It is
the rejection probability of *one* random draw per row, not a test on averaged responses.
`permutationTest` applies a concrete upper-tail permutation rule to each drawn count vector,
including the observed ordering and ties in `permutationPValue`.

Source: B. Brill, A. Amir and R. Heller, arXiv:1904.08937, §2, §3 and Appendix A,
<https://arxiv.org/abs/1904.08937>.
-/

@[expose] public section

namespace RarefiedReference

open Finset MeasureTheory ProbabilityTheory

/-- A known reference set and one target category not in it. No selection from the data is made. -/
structure Contrast (C : Type*) where
  reference : Finset C
  target : C
  outside : target ∉ reference

variable {C I Ω T : Type*} [DecidableEq C]

/-- Categories retained when computing the sampling total. -/
def Contrast.augmented (c : Contrast C) : Finset C := insert c.target c.reference

/-- The observed target-plus-reference total of a count vector. -/
def Contrast.total (c : Contrast C) (x : C → ℕ) : ℕ := ∑ a ∈ c.augmented, x a

theorem Contrast.total_eq (c : Contrast C) (x : C → ℕ) :
    c.total x = x c.target + ∑ a ∈ c.reference, x a := sum_insert c.outside

/-- Mass of a set of categories under a categorical probability law. -/
noncomputable def setMass (s : Finset C) (p : PMF C) : ℝ := ∑ a ∈ s, (p a).toReal

/-- Normalized vector indexed by the members of `s`. Used on sets with positive mass. -/
noncomputable def composition (s : Finset C) (p : PMF C) (a : s) : ℝ :=
  (p a).toReal / setMass s p

/-- Definition 2.1: positive reference mass almost surely, and trait independence of the
whole normalized reference vector. Positivity does not require positive observed counts. -/
def Contrast.IsReference [MeasurableSpace Ω] [MeasurableSpace T] (c : Contrast C)
    (μ : Measure Ω) (p : Ω → PMF C) (y : Ω → T) : Prop :=
  (∀ᵐ w ∂μ, 0 < setMass c.reference (p w)) ∧
    IndepFun (fun w ↦ composition c.reference (p w)) y μ

/-- Null hypothesis (2.2): independence of the full augmented composition and the trait. -/
def Contrast.AugmentedNull [MeasurableSpace Ω] [MeasurableSpace T] (c : Contrast C)
    (μ : Measure Ω) (p : Ω → PMF C) (y : Ω → T) : Prop :=
  IndepFun (fun w ↦ composition c.augmented (p w)) y μ

/-- Joint independence used when conditioning on observed totals: the augmented composition
is independent of the tuple of trait, original depth, and augmented probability mass. -/
def Contrast.JointNull [MeasurableSpace Ω] [MeasurableSpace T] (c : Contrast C)
    (μ : Measure Ω) (p : Ω → PMF C) (y : Ω → T) (depth : Ω → ℕ) : Prop :=
  IndepFun (fun w ↦ composition c.augmented (p w))
    (fun w ↦ (y w, depth w, setMass c.augmented (p w))) μ

theorem Contrast.JointNull.augmentedNull [MeasurableSpace Ω] [MeasurableSpace T]
    {c : Contrast C} {μ : Measure Ω} {p : Ω → PMF C} {y : Ω → T} {depth : Ω → ℕ}
    (h : c.JointNull μ p y depth) : c.AugmentedNull μ p y :=
  h.comp measurable_id measurable_fst

/-- Count vector of a word of categorical draws: coordinates are actual frequencies. -/
def frequencies {n : ℕ} (w : Fin n → C) (a : C) : ℕ := (univ.filter (w · = a)).card

/-- Expected score of the count vector in `n` independent draws of categorical law `p`.
Grouping the words by their frequencies gives the multinomial count distribution. -/
noncomputable def multinomialMean [Fintype C] (p : PMF C) (n : ℕ) (f : (C → ℕ) → ℝ) : ℝ :=
  ∑ w : Fin n → C, (∏ i, (p (w i)).toReal) * f (frequencies w)

/-- The multinomial weights have total mass one, including at zero original depth. -/
theorem multinomialMean_one [Fintype C] (p : PMF C) (n : ℕ) :
    multinomialMean p n (fun _ ↦ 1) = 1 := by
  have hs : ∑ a, p a = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  have hp : ∑ a, (p a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ ↦ ((p.coe_le_one a).trans_lt (by simp)).ne), hs,
      ENNReal.toReal_one]
  simp only [multinomialMean, mul_one]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : C) ↦ (p a).toReal)]
  simp [hp]

/-- At original depth one the count vector is the indicator of the observed category. -/
theorem multinomialMean_single_draw [Fintype C] (p : PMF C) (f : (C → ℕ) → ℝ) :
    multinomialMean p 1 f = ∑ a, (p a).toReal * f (fun b ↦ if a = b then 1 else 0) := by
  unfold multinomialMean
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) C)
  intro w
  have heq : frequencies w = fun b ↦ if w 0 = b then 1 else 0 := by
    funext b
    simp only [frequencies, Finset.univ_unique, Fin.default_eq_zero, Finset.filter_singleton]
    split <;> simp_all
  simp [heq, Finset.univ_unique, Fin.default_eq_zero]

/-- Expected score of a count matrix. Conditional on the row parameters, all categorical
trials in all rows are independent; each word is tallied before the score is evaluated. -/
noncomputable def matrixMean [Fintype I] [DecidableEq I] [Fintype C] (p : I → PMF C)
    (n : I → ℕ) (f : (I → C → ℕ) → ℝ) : ℝ :=
  ∑ w : (i : I) → Fin (n i) → C,
    (∏ i, ∏ k, (p i (w i k)).toReal) * f (fun i ↦ frequencies (w i))

/-- Probability of the target among the augmented categories. If their mass is zero the
ratio is totalized to zero; the conditional binomial statement requires positive mass. -/
noncomputable def Contrast.targetShare (c : Contrast C) (p : PMF C) : Set.Icc (0 : ℝ) 1 :=
  let a := setMass c.augmented p
  have h : (p c.target).toReal ≤ a := Finset.single_le_sum
    (f := fun b ↦ (p b).toReal) (fun b _ ↦ ENNReal.toReal_nonneg) (mem_insert_self _ _)
  have ha : 0 ≤ a := ENNReal.toReal_nonneg.trans h
  ⟨(p c.target).toReal / a, div_nonneg ENNReal.toReal_nonneg ha, by
    rcases ha.eq_or_lt with hz | hpos
    · simp [← hz]
    · exact (div_le_one hpos).2 h⟩

/-- The smallest total in a nonempty sample. -/
def commonDepth [Fintype I] [Nonempty I] (t : I → ℕ) : ℕ :=
  (univ.image t).min' (univ_nonempty.image t)

theorem commonDepth_le [Fintype I] [Nonempty I] (t : I → ℕ) (i : I) : commonDepth t ≤ t i :=
  min'_le _ _ (mem_image_of_mem t (mem_univ i))

/-- Every size-`d` subset of distinct positions in a row with `total` retained observations. -/
def subsets (total d : ℕ) : Finset (Finset ℕ) := (range total).powersetCard d

/-- The target occupies the first `u` positions in the pooled row. Relabeling positions does
not change a uniform draw; picking a subset counts repeated observations as distinct units. -/
def hits (u : ℕ) (s : Finset ℕ) : ℕ := (s.filter (· < u)).card

/-- Probability of `k` hits in one uniform size-`d` draw. Used with `u ≤ total` and `d ≤ total`. -/
def drawProbability (total u d k : ℕ) : ℚ :=
  ((subsets total d).filter (fun s ↦ hits u s = k)).card / ((subsets total d).card : ℚ)

/-- The denominator counts subsets, not ordered samples with replacement. -/
theorem card_subsets (total d : ℕ) : (subsets total d).card = total.choose d := by
  simp [subsets, card_powersetCard]

variable [Fintype I] [DecidableEq I]

/-- Rejection probability given the observed matrix and traits. Each element of `choices` is
one draw in every row. `none` means the minimum was zero, not that any rows were discarded. -/
def Contrast.testProbability [Nonempty I] (c : Contrast C) (x : I → C → ℕ) (y : I → T)
    (reject : (I → ℕ) → (I → T) → Bool) : Option ℚ :=
  let t i := c.total (x i)
  let d := commonDepth t
  if d = 0 then none else
    let choices := Fintype.piFinset fun i ↦ subsets (t i) d
    let rejected := choices.filter fun s ↦ reject (fun i ↦ hits (x i c.target) (s i)) y
    some ((rejected.card : ℚ) / choices.card)

/-- Once a draw is feasible, a rule that always rejects has probability one. In particular
the denominator of the simultaneous uniform draw is nonzero even with unequal row totals. -/
theorem Contrast.testProbability_always [Nonempty I] (c : Contrast C) (x : I → C → ℕ) (y : I → T)
    (h : 0 < commonDepth (fun i ↦ c.total (x i))) :
    c.testProbability x y (fun _ _ ↦ true) = some 1 := by
  let t i := c.total (x i)
  let d := commonDepth t
  have hpos : ∀ i, 0 < (subsets (t i) d).card := fun i ↦ by
    rw [card_subsets]
    exact Nat.choose_pos (commonDepth_le t i)
  have hchoices := Fintype.piFinset_nonempty.mpr (fun i ↦ Finset.card_pos.mp (hpos i))
  have hden : ((Fintype.piFinset (fun i ↦ subsets (t i) d)).card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hchoices).ne'
  simp only [Contrast.testProbability, h.ne', ite_false, eq_self, filter_true]
  exact congrArg some (div_self hden)

/-- Upper-tail permutation p-value for a score on response counts and fixed traits. The
observed ordering and all ties are included; permutations are counted with multiplicities. -/
def permutationPValue (score : (I → ℕ) → (I → T) → ℚ) (z : I → ℕ) (y : I → T) : ℚ :=
  let tail := univ.filter fun (e : Equiv.Perm I) ↦ score z y ≤ score (z ∘ e) y
  (tail.card : ℚ) / Fintype.card (Equiv.Perm I)

/-- Exact rejection probability of the rarefied upper-tail permutation test on a count matrix.
For each possible subsample, compute its own p-value and compare it to the cutoff; the test
never averages the p-values before thresholding. An ineligible matrix returns `none`. -/
def Contrast.permutationTest [Nonempty I] (c : Contrast C) (x : I → C → ℕ) (y : I → T)
    (score : (I → ℕ) → (I → T) → ℚ) (cutoff : ℚ) : Option ℚ :=
  c.testProbability x y fun z labels ↦ decide (permutationPValue score z labels ≤ cutoff)

/-- Calibration on each permutation orbit at fixed traits. This is a check on the test rule
alone: it involves neither categorical probabilities nor the law of any rarefied response. -/
def OrbitCalibrated (reject : (I → ℕ) → (I → T) → Bool) (α : ℝ) : Prop :=
  ∀ (z : I → ℕ) (y : I → T),
    (((univ : Finset (Equiv.Perm I)).filter (fun (e : Equiv.Perm I) ↦ reject (z ∘ e) y)).card : ℝ) ≤
    α * Fintype.card (Equiv.Perm I)

/-- Upper-tail permutation p-values are calibrated on every orbit, including tied scores.
Among the rejected permutations choose one of least score. Its upper tail contains all the
rejections, and the rejection criterion bounds the size of that tail. -/
theorem permutationPValue_calibrated (score : (I → ℕ) → (I → T) → ℚ) (α : ℝ) (hα : 0 ≤ α) :
    OrbitCalibrated (fun z y ↦ decide ((permutationPValue score z y : ℝ) ≤ α)) α := by
  intro z y
  let s (e : Equiv.Perm I) := score (z ∘ e) y
  let tail (e : Equiv.Perm I) := univ.filter fun f ↦ s e ≤ s f
  let rejected := univ.filter fun (e : Equiv.Perm I) ↦ (permutationPValue score (z ∘ e) y : ℝ) ≤ α
  simp only [decide_eq_true_eq]
  change (rejected.card : ℝ) ≤ α * Fintype.card (Equiv.Perm I)
  rcases rejected.eq_empty_or_nonempty with hempty | hne
  · simp [hempty, mul_nonneg hα]
  obtain ⟨e, he, hmin⟩ := rejected.exists_min_image s hne
  have hsub : rejected ⊆ tail e := fun f hf ↦ mem_filter.mpr ⟨mem_univ _, hmin f hf⟩
  have hcard : (univ.filter (fun (f : Equiv.Perm I) ↦
      s e ≤ score ((z ∘ e) ∘ f) y)).card = (tail e).card := by
    apply card_equiv (Equiv.mulLeft e)
    intro f
    simp only [mem_filter, mem_univ, true_and, tail]
    rfl
  have hp := (mem_filter.mp he).2
  change (((_ / _ : ℚ) : ℝ) ≤ α) at hp
  push_cast at hp
  change ((univ.filter (fun (f : Equiv.Perm I) ↦
    s e ≤ score ((z ∘ e) ∘ f) y)).card : ℝ) / Fintype.card (Equiv.Perm I) ≤ α at hp
  rw [hcard] at hp
  have hpos : (0 : ℝ) < Fintype.card (Equiv.Perm I) := by exact_mod_cast Fintype.card_pos
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans ((div_le_iff₀ hpos).mp hp)

end RarefiedReference
