/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.MultipleTesting.Bonferroni
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Multiple testing in recursive independence screening

Nilsson, Peña, Björkegren and Tegnér (2007), supplement 1, Theorem 4, and supplementary
figure 2. The maximum tests a union null for one route; the minimum is taken across routes.
The fixed-frontier lemma uses marginal super-uniformity at a fixed frontier. Its adaptive
counterpart assumes super-uniformity under each positive-probability selection history.
The final BH bound assumes validity and positive regression dependence of the *assigned*
scores. These are separate sufficient conditions, not a derivation of adaptive validity or
final FDR control from validity or independence of the raw pairwise tests.
-/

@[expose] public section

namespace MathlibExt.Probability.RecursiveIndependence

open MeasureTheory MathlibExt.Probability.Statistics.MultipleTesting
open scoped ProbabilityTheory

variable {n : ℕ}

/-- Untruncated intersection–union score from a nonempty frontier: the cardinality times
its smallest bottleneck p-value. It may exceed one, which does not cause rejection. -/
noncomputable def routeScore (F : Finset (Fin n)) (h : F.Nonempty) (p q : Fin n → ℝ) : ℝ :=
  F.card * F.inf' h (fun i => max (p i) (q i))

/-- The intersection–union decision is equivalent to the existence of a single route on
which *both* constituent tests pass the Bonferroni cutoff. -/
theorem routeScore_le_iff (F : Finset (Fin n)) (h : F.Nonempty) (p q : Fin n → ℝ) (a : ℝ) :
    routeScore F h p q ≤ a ↔ ∃ i ∈ F, p i ≤ a / F.card ∧ q i ≤ a / F.card := by
  have hc : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr h
  simp only [routeScore, mul_comm (F.card : ℝ), ← le_div_iff₀ hc, Finset.inf'_le_iff, max_le_iff]

/-- Validity for a fixed frontier under the composite null. For each predecessor at least
one of the two scores must be super-uniform under the actual null law; the choice can vary
with the predecessor, and the scores need not be independent. -/
theorem routeScore_valid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Finset (Fin n)) (h : F.Nonempty) (p q : Fin n → Ω → ℝ)
    (hnull : ∀ i ∈ F, IsValidPValue μ (p i) ∨ IsValidPValue μ (q i)) :
    IsValidPValue μ (fun ω => routeScore F h (fun i => p i ω) (fun i => q i ω)) := by
  intro a ha
  have hc : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr h
  have hc1 : (1 : ℝ) ≤ F.card := by exact_mod_cast Finset.card_pos.mpr h
  have hvalid : ∀ i ∈ F, IsValidPValue μ (fun ω => max (p i ω) (q i ω)) := by
    intro i hi
    rcases hnull i hi with hp | hq
    · exact hp.mono_ae (.of_forall fun _ => le_max_left ..)
    · exact hq.mono_ae (.of_forall fun _ => le_max_right ..)
  have h := measure_exists_mem_le_le μ _ F hvalid
    (c := a / F.card) ⟨div_nonneg ha.1 hc.le, (div_le_one hc).2 (ha.2.trans hc1)⟩
  convert h using 2
  · ext ω
    simp [routeScore_le_iff]
  · field_simp

/-- A frontier may be chosen from the data. If the valid member of each union null is
super-uniform *under each positive-probability selection history*, then mixing the histories
preserves validity. A stopped (empty-frontier) branch assigns one. Marginal validity before
selection alone is not the conditional hypothesis here. -/
theorem adaptive_routeScore_valid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (history : Ω → ℕ) (hm : Measurable history)
    (F : ℕ → Finset (Fin n)) (p q : ℕ → Fin n → Ω → ℝ)
    (hv : ∀ s, μ (history ⁻¹' {s}) ≠ 0 → ∀ i ∈ F s,
      IsValidPValue (μ[|history ⁻¹' {s}]) (p s i) ∨
      IsValidPValue (μ[|history ⁻¹' {s}]) (q s i)) :
    IsValidPValue μ (fun ω => if h : (F (history ω)).Nonempty then
      routeScore _ h (fun i => p (history ω) i ω) (fun i => q (history ω) i ω) else 1) := by
  let branch := fun s ω => if h : (F s).Nonempty then
    routeScore _ h (fun i => p s i ω) (fun i => q s i ω) else 1
  apply isValidPValue_of_forall_cond_of_ne_zero (q := branch) hm (.of_forall fun _ => rfl)
  intro s hs
  by_cases h : (F s).Nonempty
  · simpa [branch, h] using routeScore_valid (μ[|history ⁻¹' {s}]) (F s) h (p s) (q s) (hv s hs)
  · let _ := ProbabilityTheory.cond_isProbabilityMeasure hs
    intro t ht
    by_cases ht1 : 1 ≤ t
    · have := le_antisymm ht.2 ht1
      simp [branch, h, this]
    · simp [branch, h, ht1]

/-- Rank-adjusted value in the current candidate family, as in supplementary figure 2:
`m p_j / r_j`, with tied scores assigned their upper rank. Only called on candidates. -/
noncomputable def rankAdjusted (R : Finset (Fin n)) (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  R.card * p j / (R.filter fun k => p k ≤ p j).card

/-- Supplementary figure 2: store the rank-adjusted score for every remaining candidate;
only the passing candidates become the next frontier. Previously selected scores are kept.
Fuel counts nonempty frontiers; each consumes at least one remaining candidate. -/
noncomputable def extendScores (a : ℝ) (pair : Fin n → Fin n → ℝ) :
    ℕ → Finset (Fin n) → Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, _, _, p => p
  | d + 1, F, R, p =>
    if h : F.Nonempty then
      let raw := fun j => routeScore F h p (fun i => pair i j)
      let score := rankAdjusted R raw
      let next := R.filter fun j => score j ≤ a
      extendScores a pair d next (R \ next) (fun j => if j ∈ R then score j else p j)
    else p

-- This is the supplementary rank rule, without the running minimum over higher ranks.
-- In particular the two implementations of the initial screening step can differ.
/-- Scores from the literal rank-by-rank pseudocode in supplementary figure 2. -/
noncomputable def supplementScores (a : ℝ) (first : Fin n → ℝ) (pair : Fin n → Fin n → ℝ) :
    Fin n → ℝ :=
  let p := rankAdjusted Finset.univ first
  let F := Finset.univ.filter fun i => p i ≤ a
  extendScores a pair n F (Finset.univ \ F) p

/-- BH-adjusted first-round score: the smallest rank adjustment at or above `i`'s raw
p-value, truncated at one. The upper rank handles equal raw p-values together. -/
noncomputable def bhSeedScore (p : Fin n → ℝ) (i : Fin n) : ℝ :=
  let above := Finset.univ.filter fun j => p i ≤ p j
  min 1 (above.inf' (show above.Nonempty from ⟨i, by simp [above]⟩) (rankAdjusted Finset.univ p))

/-- Corrected RIT using the main paper's BH first round: seed with ordinary step-up
rejections, carry their adjusted values into subsequent frontiers, and keep later
intersection–union and rank corrections as in supplementary figure 2. -/
noncomputable def assignedScores (a : ℝ) (first : Fin n → ℝ) (pair : Fin n → Fin n → ℝ) :
    Fin n → ℝ :=
  let F := bhRejections a first
  extendScores a pair n F (Finset.univ \ F) (bhSeedScore first)

/-- The final BH step controls FDR at level `a` when the assigned scores are measurable,
valid on the true nulls, and PRDS there. These hypotheses are not implied by PCWT. -/
theorem finalBH_fdr_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (H₀ : Finset (Fin n))
    (first : Ω → Fin n → ℝ) (pair : Ω → Fin n → Fin n → ℝ)
    (hm : ∀ i, Measurable (fun ω => assignedScores a (first ω) (pair ω) i))
    (hv : ∀ i ∈ H₀, IsValidPValue μ (fun ω => assignedScores a (first ω) (pair ω) i))
    (hd : IsPRDSOn μ (fun i ω => assignedScores a (first ω) (pair ω) i) H₀) :
    ∫ ω, falseDiscoveryProportion H₀ (bhRejections a (assignedScores a (first ω) (pair ω))) ∂μ
      ≤ a := by
  refine (integral_falseDiscoveryProportion_bhRejections_le_of_isPRDSOn
    μ _ hm H₀ hd hv a ha₀ ha₁).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using ha₀
  · have hcard : (H₀.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ H₀).trans_eq (Fintype.card_fin n)
    exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).2 (mul_le_mul_of_nonneg_left hcard ha₀)

end MathlibExt.Probability.RecursiveIndependence
