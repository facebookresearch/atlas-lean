/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Increase of a global peak under rare recombination -/

@[expose] public section

namespace WantedExt.Biology.RareRecombinationWanted

open scoped BigOperators

/-- Expected genotype proportions after fitness-proportional selection and recombination.
`parents` is the joint distribution of the two parents among selected individuals;
`offspring u v` is the genotype distribution of a randomly chosen offspring of `u` and `v`. -/
noncomputable def nextFrequency {A : Type*} [Fintype A] (L : ℕ)
    (p w : (Fin L → A) → ℝ) (r : ℝ)
    (parents : (Fin L → A) → (Fin L → A) → ℝ)
    (offspring : (Fin L → A) → (Fin L → A) → (Fin L → A) → ℝ)
    (g : Fin L → A) : ℝ :=
  (1 - r) * (p g * w g / (∑ x, p x * w x)) +
    r * (∑ u, ∑ v, parents u v * offspring u v g)

/-- A present global-peak genotype increases in expected proportion under
fitness-proportional selection followed by sufficiently rare recombination. The second-highest
fitness is the maximum over genotypes different from `g_max`, so a tied maximizer gives a zero
threshold. Strict increase applies before fixation; fixation is preserved.

The initial frequencies and recombination rate are real-valued, with no integer-realizability
condition. Both parental marginals equal the selected frequency distribution. The offspring
kernel is a probability distribution supported on genotypes inheriting each locus from one of
the two parents; neither independent parental draws nor independent loci are required.
`nextFrequency` is the expected proportion, not a claim about every sampled finite population.

Source: K. Crona, "Recombination and peak jumping", PLoS ONE 13(3) (2018), e0193123,
Theorem 1 and Lemma 1, https://doi.org/10.1371/journal.pone.0193123. -/
public theorem_wanted global_peak_frequency_increases
    {A : Type*} [Fintype A] (L : ℕ)
    (w : (Fin L → A) → ℝ) (hw : ∀ g, 0 < w g)
    (g_max : Fin L → A) (hmax : ∀ g, w g ≤ w g_max)
    (w_second : ℝ)
    (hsecond : (∀ g, g ≠ g_max → w g ≤ w_second) ∧
      ∃ g, g ≠ g_max ∧ w g = w_second)
    (p : (Fin L → A) → ℝ) (hp0 : ∀ g, 0 ≤ p g)
    (hp : ∑ g, p g = 1) (hpresent : 0 < p g_max)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hrare : r < (w g_max - w_second) / (w g_max + w_second))
    (parents : (Fin L → A) → (Fin L → A) → ℝ)
    (hparents0 : ∀ u v, 0 ≤ parents u v)
    (hleft : ∀ u, (∑ v, parents u v) = p u * w u / (∑ x, p x * w x))
    (hright : ∀ v, (∑ u, parents u v) = p v * w v / (∑ x, p x * w x))
    (offspring : (Fin L → A) → (Fin L → A) → (Fin L → A) → ℝ)
    (hoffspring0 : ∀ u v g, 0 ≤ offspring u v g)
    (hoffspring : ∀ u v, ∑ g, offspring u v g = 1)
    (hinheritance : ∀ u v g, 0 < offspring u v g →
      ∀ l : Fin L, g l = u l ∨ g l = v l) :
    p g_max ≤ nextFrequency L p w r parents offspring g_max ∧
      (p g_max < 1 → p g_max < nextFrequency L p w r parents offspring g_max) ∧
      (p g_max = 1 → nextFrequency L p w r parents offspring g_max = 1)

end WantedExt.Biology.RareRecombinationWanted
