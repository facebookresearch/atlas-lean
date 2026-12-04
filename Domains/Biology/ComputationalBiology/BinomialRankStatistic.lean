/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

/-!
# Binomial rank statistic for gene-level hit calling

A pooled genetic screen ranks `N` perturbations by a per-perturbation readout. For a gene targeted
by `n` of them, at overall ranks `R i`, and a threshold keeping the top `θ * N` perturbations of
the experiment, each perturbation of the gene that passes the threshold contributes the binomial
mass `(n.choose k) * p ^ k * (1 - p) ^ (n - k)`, where `k` is its within-gene rank among the
passing perturbations and `p = R i / N` is the fraction of the experiment ranking at least as
high. The gene score is the least of those masses, and a gene is scored only when at least two of
its perturbations pass the threshold.

## Main definitions and results

* `geneScore`: the score of a gene from the overall ranks of its perturbations: the least
  binomial mass of a passing perturbation, and no score at all when fewer than two of them pass.
* `geneScore_spec`: the eligibility rule, the score as the least mass of a passing perturbation,
  and the within-gene rank `1` of the first passing perturbation of distinct ranks.

## References

* J. G. Doench, N. Fusi, M. Sullender, M. Hegde, E. W. Vaimberg, K. F. Donovan, I. Smith,
  Z. Tothova, C. Wilen, R. Orchard, H. W. Virgin, J. Listgarten and D. E. Root, "Optimized sgRNA
  design to maximize activity and minimize off-target effects of CRISPR-Cas9", *Nature
  Biotechnology* 34 (2016), 184–191, Methods, "STARS". https://doi.org/10.1038/nbt.3437
-/

namespace Domains.Biology.ComputationalBiology.BinomialRankStatistic

variable {n : ℕ}

/-- **Binomial rank statistic for gene-level hit calling** (Doench et al. 2016, Methods, "STARS").
A pooled screen ranks `N` perturbations by a per-perturbation readout. For a gene targeted by `n`
of them, with `R i` the overall rank of the gene's `i`-th perturbation, and a threshold keeping
the top `θ * N` perturbations, the perturbations of the gene that pass the threshold are those
with `R i ≤ θ * N`. Writing `P` for that set and indexing its perturbations by their within-gene
rank `k = 1, 2, …` in the order of the experiment makes the one at overall rank `R i` the `k`-th,
with

`k = #{j ∈ P | R j ≤ R i}` and `p = R i / N`,

the fraction of all perturbations ranking at least as high, and gives it the binomial mass

`(n.choose k) * p ^ k * (1 - p) ^ (n - k)`.

The gene score is the smallest of these masses over the passing perturbations, the first one
(`k = 1`) included. A gene receives a score only if at least two of its perturbations pass the
threshold, so a gene with fewer passing perturbations has no score, `none`. The ranks of an
experiment are distinct; passing perturbations of equal rank all take the largest within-gene
rank of their tie, since each counts the others. An experiment has `0 < N`; Lean's convention
`x / 0 = 0` makes every `p` zero when `N = 0`. -/
@[expose] public noncomputable def geneScore (N : ℕ) (θ : ℝ) (R : Fin n → ℕ) : Option ℝ :=
  let P : Finset (Fin n) := Finset.univ.filter fun i ↦ (R i : ℝ) ≤ θ * N
  if h : 2 ≤ P.card then
    some (P.inf' (Finset.card_pos.mp (by omega)) fun i ↦
      (n.choose (P.filter fun j ↦ R j ≤ R i).card : ℝ) *
          ((R i : ℝ) / N) ^ (P.filter fun j ↦ R j ≤ R i).card *
        (1 - (R i : ℝ) / N) ^ (n - (P.filter fun j ↦ R j ≤ R i).card))
  else none

/-- **Eligibility and minimality of the gene score** (Doench et al. 2016, Methods, "STARS"). Let
`P` be the set of the perturbations of a gene that pass the threshold keeping the top `θ * N` of
the `N` perturbations of the experiment, let `k i` be the within-gene rank of a passing
perturbation among them, and let `b i` be its binomial mass. Then:

1. the gene has no score exactly when at most one of its perturbations passes the threshold;
2. a real number `s` is the gene's score exactly when at least two of its perturbations pass the
   threshold and `s` is the least of the masses `b i` of the passing perturbations;
3. every passing perturbation has within-gene rank at least `1`, and, when the overall ranks are
   distinct, the first passing perturbation, the one of least overall rank among them, has
   within-gene rank `1`, so the eligibility rule does not remove `k = 1` from the minimum. -/
public theorem geneScore_spec (N : ℕ) (θ : ℝ) (R : Fin n → ℕ) (P : Finset (Fin n))
    (hP : ∀ i, i ∈ P ↔ (R i : ℝ) ≤ θ * N) (k : Fin n → ℕ)
    (hk : ∀ i, k i = (P.filter fun j ↦ R j ≤ R i).card) (b : Fin n → ℝ)
    (hb : ∀ i, b i =
      (n.choose (k i) : ℝ) * ((R i : ℝ) / N) ^ k i * (1 - (R i : ℝ) / N) ^ (n - k i)) :
    (geneScore N θ R = none ↔ P.card ≤ 1) ∧
      (∀ s : ℝ, geneScore N θ R = some s ↔
        2 ≤ P.card ∧ (∃ i ∈ P, b i = s) ∧ ∀ i ∈ P, s ≤ b i) ∧
      (∀ i ∈ P, 1 ≤ k i) ∧ (Function.Injective R →
        ∀ i ∈ P, (∀ j ∈ P, R i ≤ R j) → k i = 1) := by
  -- The passing perturbations of the definition are the elements of `P`.
  have hPeq : (Finset.univ.filter fun i ↦ (R i : ℝ) ≤ θ * N) = P := Finset.ext fun i ↦ by
    simp [hP i]
  have hmass : (fun i ↦ (n.choose (P.filter fun j ↦ R j ≤ R i).card : ℝ) *
      ((R i : ℝ) / N) ^ (P.filter fun j ↦ R j ≤ R i).card *
      (1 - (R i : ℝ) / N) ^ (n - (P.filter fun j ↦ R j ≤ R i).card)) = b :=
    funext fun i ↦ by rw [hb i, hk i]
  have hsome : ∀ (h2 : 2 ≤ P.card) (hne : P.Nonempty), geneScore N θ R = some (P.inf' hne b) := by
    intro h2 hne
    simp only [geneScore, hPeq, hmass]
    rw [dite_eq_left h2]
  have hnone : P.card ≤ 1 → geneScore N θ R = none := by
    intro h1
    simp only [geneScore, hPeq, hmass]
    rw [dite_eq_right (by omega)]
  refine ⟨⟨fun h ↦ ?_, hnone⟩, fun s ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun i hi ↦ ?_, ?_⟩
  · by_contra hcon
    rw [hsome (by omega) (Finset.card_pos.mp (by omega))] at h
    exact absurd h (Option.some_ne_none _)
  · by_cases h2 : 2 ≤ P.card
    · have hne : P.Nonempty := Finset.card_pos.mp (by omega)
      rw [hsome h2 hne] at h
      have hs : P.inf' hne b = s := Option.some.inj h
      obtain ⟨i, hi, hiv⟩ := Finset.exists_mem_eq_inf' hne b
      exact ⟨h2, ⟨i, hi, by rw [← hiv, hs]⟩, fun j hj ↦ hs ▸ Finset.inf'_le b hj⟩
    · rw [hnone (by omega)] at h
      exact absurd h.symm (Option.some_ne_none s)
  · obtain ⟨h2, ⟨i, hi, hbi⟩, hle⟩ := h
    have hne : P.Nonempty := ⟨i, hi⟩
    rw [hsome h2 hne]
    exact congrArg some (le_antisymm (hbi ▸ Finset.inf'_le b hi) (Finset.le_inf' hne b hle))
  · exact hk i ▸ Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, le_rfl⟩⟩
  · intro hRinj i hi hmin
    rw [hk i, Finset.card_eq_one]
    refine ⟨i, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hi, le_rfl⟩, ?_⟩⟩
    intro j hj
    obtain ⟨hjP, hji⟩ := Finset.mem_filter.mp hj
    exact hRinj (le_antisymm hji (hmin j hjP))

end Domains.Biology.ComputationalBiology.BinomialRankStatistic
