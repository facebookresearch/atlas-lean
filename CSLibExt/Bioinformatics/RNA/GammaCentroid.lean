/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.GammaCentroid
public import CSLibExt.Bioinformatics.RNA.PartitionFunction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# γ-centroid estimators of RNA secondary structure

The γ-centroid estimator of Hamada, Kiryu, Iwasaki and Asai (`Cslib.Bioinformatics.GammaCentroid`)
for RNA secondary structure. Fix a sequence `s`, a complementarity relation `pair`, a minimum
hairpin size `m` and nonnegative weights `w i j` of the pairs of positions. The secondary
structures `P` of `s` (`Nussinov.IsStructure pair m s`) with probabilities `weight w P / Z`,
`Z = ∑_P weight w P` (the ensemble of `Cslib.Bioinformatics.RNA.PartitionFunction`; Boltzmann
weights `w i j = exp (-e i j / RT)` give the Boltzmann distribution of an additive base-pair
energy), form a posterior on binary vectors indexed by the pairs `(i, j)` of positions of `s`, and
its marginal probabilities are the base-pair probabilities `pairProb pair m s w i j`. For
`0 ≤ γ ≤ 1` the pairs of base-pair probability greater than `1 / (γ + 1)` form a secondary
structure that is a γ-centroid estimator, and the only one when no base-pair probability equals
`1 / (γ + 1)`: the γ-centroid structure is found by thresholding the base-pair probabilities.

* `toVector s P`: the binary vector of a set `P` of pairs, over the pairs of positions of `s`;
  `structureVectors pair m s`: the vectors of the secondary structures.
* `boltzmannPosterior pair m s w`: the weight `weight w P / Z` of the vector of each secondary
  structure `P`; for nonnegative weights it is a probability distribution supported on
  `structureVectors pair m s` (`boltzmannPosterior_nonneg`, `sum_boltzmannPosterior`,
  `boltzmannPosterior_eq_zero`).
* `thresholdStructure pair m s w t`: the pairs of positions of base-pair probability greater
  than `t`.

## Main results

* `marginal_boltzmannPosterior`: the marginals of `boltzmannPosterior` are the base-pair
  probabilities.
* `thresholdStructure_isGammaCentroidEstimator`: for nonnegative weights and `0 ≤ γ ≤ 1`, the
  threshold structure at `1 / (γ + 1)` is a secondary structure whose vector is a γ-centroid
  estimator over `structureVectors pair m s`, and the only secondary structure with that property
  when no base-pair probability equals `1 / (γ + 1)`.

## References

* M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in
  bioinformatics*, PLoS ONE 6 (2011), e16450, Corollary 1 and Appendix, "Secondary structure
  prediction of an RNA sequence (Problem 2)", Estimator 2 and Property 6.
* J. S. McCaskill, *The equilibrium partition function and base pair binding probabilities for
  RNA secondary structure*, Biopolymers 29 (1990), 1105–1119.
-/

@[expose] public section

set_option autoImplicit false

open Finset Cslib.Bioinformatics.GammaCentroid Cslib.Bioinformatics.RNA.Nussinov
  Cslib.Bioinformatics.RNA.PartitionFunction

namespace Cslib.Bioinformatics.RNA.GammaCentroid

variable {B : Type*} (pair : B → B → Prop) (m : ℕ) (s : List B)

-- The binary vector of a set `P` of pairs over the pairs `(i, j)` of positions of `s`:
-- coordinate `(i, j)` is `1` exactly when `(i, j) ∈ P`.
def toVector (P : Finset (ℕ × ℕ)) : Fin s.length × Fin s.length → Bool :=
  fun q => decide ((q.1.val, q.2.val) ∈ P)

-- The binary vectors of the secondary structures of `s`.
def structureVectors : Set (Fin s.length × Fin s.length → Bool) :=
  {y | ∃ P ∈ structures pair m s, toVector s P = y}

-- The posterior on binary vectors of the structure ensemble with weights `w`: a binary vector
-- gets the weight of the secondary structures it represents, divided by their total weight
-- `Z = ∑_P weight w P`.
noncomputable def boltzmannPosterior (w : ℕ → ℕ → ℝ)
    (y : Fin s.length × Fin s.length → Bool) : ℝ :=
  (∑ P ∈ structures pair m s with toVector s P = y, weight w P) /
    ∑ P ∈ structures pair m s, weight w P

-- The pairs of positions of `s` whose base-pair probability exceeds `t`.
noncomputable def thresholdStructure (w : ℕ → ℕ → ℝ) (t : ℝ) : Finset (ℕ × ℕ) :=
  {q ∈ range s.length ×ˢ range s.length | t < pairProb pair m s w q.1 q.2}

variable {pair m s}

-- Both positions of a pair of a secondary structure of `s` lie in `s`.
private theorem lt_length_of_mem {P : Finset (ℕ × ℕ)} (hP : IsStructure pair m s P)
    {p : ℕ × ℕ} (hp : p ∈ P) : p.1 < s.length ∧ p.2 < s.length := by
  obtain ⟨a, b, ha, hb, _⟩ := hP.compl p hp
  exact ⟨(List.getElem?_eq_some_iff.mp ha).choose, (List.getElem?_eq_some_iff.mp hb).choose⟩

-- Secondary structures with the same vector are equal.
theorem toVector_injOn {P Q : Finset (ℕ × ℕ)} (hP : P ∈ structures pair m s)
    (hQ : Q ∈ structures pair m s) (h : toVector s P = toVector s Q) : P = Q := by
  rw [mem_structures] at hP hQ
  ext p
  constructor
  · intro hp
    obtain ⟨h1, h2⟩ := lt_length_of_mem hP hp
    simpa [toVector, hp] using congrFun h (⟨p.1, h1⟩, ⟨p.2, h2⟩)
  · intro hq
    obtain ⟨h1, h2⟩ := lt_length_of_mem hQ hq
    simpa [toVector, hq] using congrFun h (⟨p.1, h1⟩, ⟨p.2, h2⟩)

-- For nonnegative weights the total weight of the secondary structures is positive.
private theorem total_pos {w : ℕ → ℕ → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    0 < ∑ P ∈ structures pair m s, weight w P :=
  lt_of_lt_of_le one_pos (one_le_sum_weight pair m s w hw)

-- For nonnegative weights the posterior is nonnegative.
theorem boltzmannPosterior_nonneg {w : ℕ → ℕ → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (y : Fin s.length × Fin s.length → Bool) : 0 ≤ boltzmannPosterior pair m s w y :=
  div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _ _) (total_pos hw).le

-- For nonnegative weights the posterior has total weight `1`.
theorem sum_boltzmannPosterior {w : ℕ → ℕ → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    ∑ y, boltzmannPosterior pair m s w y = 1 := by
  simp only [boltzmannPosterior, ← sum_div, sum_fiberwise]
  exact div_self (total_pos hw).ne'

-- The posterior vanishes off the vectors of secondary structures.
theorem boltzmannPosterior_eq_zero (w : ℕ → ℕ → ℝ) {y : Fin s.length × Fin s.length → Bool}
    (hy : y ∉ structureVectors pair m s) : boltzmannPosterior pair m s w y = 0 := by
  rw [boltzmannPosterior, sum_eq_zero, zero_div]
  intro P hP
  rw [mem_filter] at hP
  exact absurd ⟨P, hP.1, hP.2⟩ hy

/-- **Marginals of the RNA structure ensemble are base-pair probabilities.** Let `s` be a sequence,
`pair` a complementarity relation, `m` a minimum hairpin size and `w i j` real weights of the
pairs of positions. Index binary vectors by the ordered pairs `(i, j)` of positions of `s`
(`i, j < |s|`), and give each binary vector `y` the weight
`π(y) = (∑_{P : vector of P = y} weight w P) / Z`, where `P` ranges over the secondary structures
of `s` (`Nussinov.IsStructure pair m s`), the vector of `P` is `1` exactly at the pairs of `P`,
`weight w P = ∏_{(i, j) ∈ P} w i j` and `Z = ∑_P weight w P`. Then for every ordered pair `(i, j)`
of positions of `s`, the marginal weight `∑_{y : y (i, j) = 1} π(y)` equals the base-pair
probability `pairProb pair m s w i j = (∑_{P ∋ (i, j)} weight w P) / Z`. Both sides use Lean's
convention `x / 0 = 0` when `Z = 0`; for nonnegative weights `Z ≥ 1`.

Source: M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in
bioinformatics*, PLoS ONE 6 (2011), e16450, Eq. (7) and Appendix, "Secondary structure
prediction of an RNA sequence (Problem 2)" (the marginalized probability is the base-pairing
probability). -/
theorem marginal_boltzmannPosterior (w : ℕ → ℕ → ℝ) (q : Fin s.length × Fin s.length) :
    marginal (boltzmannPosterior pair m s w) q = pairProb pair m s w q.1 q.2 := by
  rw [marginal, pairProb]
  simp only [boltzmannPosterior, ← sum_div]
  congr 1
  rw [sum_fiberwise_eq_sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext P
  simp [toVector]

-- Two pairs that no secondary structure contains together have base-pair probabilities of sum
-- at most `1`, for nonnegative weights.
private theorem pairProb_add_pairProb_le_one {w : ℕ → ℕ → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {p q : ℕ × ℕ} (h : ∀ P ∈ structures pair m s, p ∈ P → q ∈ P → False) :
    pairProb pair m s w p.1 p.2 + pairProb pair m s w q.1 q.2 ≤ 1 := by
  rw [pairProb, pairProb, ← add_div, div_le_one (total_pos hw), sum_filter, sum_filter,
    ← sum_add_distrib]
  refine sum_le_sum fun P hP => ?_
  have hwP : 0 ≤ weight w P := prod_nonneg fun _ _ => hw _ _
  simp only [Prod.mk.eta]
  by_cases hp : p ∈ P <;> by_cases hq : q ∈ P
  · exact (h P hP hp hq).elim
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq, hwP]

-- A pair of positive base-pair probability lies in some secondary structure.
private theorem exists_mem_of_pairProb_pos {w : ℕ → ℕ → ℝ} {i j : ℕ}
    (h : 0 < pairProb pair m s w i j) : ∃ P ∈ structures pair m s, (i, j) ∈ P := by
  by_contra hne
  have h0 : ∑ P ∈ structures pair m s with (i, j) ∈ P, weight w P = 0 := by
    refine sum_eq_zero fun P hP => ?_
    rw [mem_filter] at hP
    exact absurd ⟨P, hP.1, hP.2⟩ hne
  rw [pairProb, h0, zero_div] at h
  exact lt_irrefl 0 h

-- For nonnegative weights and `t ≥ 1/2`, the threshold structure is a secondary structure: any
-- two of its pairs lie together in some secondary structure, as their probabilities sum to more
-- than `1`.
theorem isStructure_thresholdStructure {w : ℕ → ℕ → ℝ} (hw : ∀ i j, 0 ≤ w i j) {t : ℝ}
    (ht : 1 / 2 ≤ t) : IsStructure pair m s (thresholdStructure pair m s w t) := by
  have hmem (p : ℕ × ℕ) (hp : p ∈ thresholdStructure pair m s w t) :
      t < pairProb pair m s w p.1 p.2 :=
    (mem_filter.mp hp).2
  have htog (p : ℕ × ℕ) (hp : p ∈ thresholdStructure pair m s w t) (q : ℕ × ℕ)
      (hq : q ∈ thresholdStructure pair m s w t) :
      ∃ P ∈ structures pair m s, p ∈ P ∧ q ∈ P := by
    by_contra hne
    have := pairProb_add_pairProb_le_one hw (p := p) (q := q) fun P hP hpP hqP =>
      hne ⟨P, hP, hpP, hqP⟩
    linarith [hmem p hp, hmem q hq]
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp q hq hpq => ?_, fun p hp q hq => ?_⟩
  · obtain ⟨P, hP, hpP, -⟩ := htog p hp p hp
    exact ((mem_structures pair m s P).mp hP).loop p hpP
  · obtain ⟨P, hP, hpP, -⟩ := htog p hp p hp
    exact ((mem_structures pair m s P).mp hP).compl p hpP
  · obtain ⟨P, hP, hpP, hqP⟩ := htog p hp q hq
    exact ((mem_structures pair m s P).mp hP).disjoint p hpP q hqP hpq
  · obtain ⟨P, hP, hpP, hqP⟩ := htog p hp q hq
    exact ((mem_structures pair m s P).mp hP).noncrossing p hpP q hqP

-- The vector of the threshold structure at `1 / (γ + 1)` is the consensus estimator of the
-- posterior.
theorem toVector_thresholdStructure (w : ℕ → ℕ → ℝ) (γ : ℝ) :
    toVector s (thresholdStructure pair m s w (1 / (γ + 1))) =
      consensus (boltzmannPosterior pair m s w) γ := by
  funext q
  simp [toVector, thresholdStructure, consensus, marginal_boltzmannPosterior]

/-- **γ-centroid RNA secondary structures by thresholding base-pair probabilities.** Let `s` be a
sequence, `pair` a complementarity relation, `m` a minimum hairpin size and `w i j ≥ 0` weights
of the pairs of positions. Let the secondary structures `P` of `s` (`Nussinov.IsStructure pair m s`)
have probabilities `weight w P / Z`, where `weight w P = ∏_{(i, j) ∈ P} w i j` and
`Z = ∑_P weight w P ≥ 1`, so that the pair `(i, j)` has the base-pair probability
`pairProb pair m s w i j`; represent a set of pairs by its binary vector over the ordered pairs of
positions of `s`, which is `1` exactly at its pairs, and give each binary vector the probability
of the secondary structures it represents (`boltzmannPosterior`). Let `0 ≤ γ ≤ 1` and let `T` be
the set of ordered pairs `(i, j)` of positions of `s` with base-pair probability greater than
`1 / (γ + 1)`. Then `T` is a secondary structure; its vector is a γ-centroid estimator
(`IsGammaCentroidEstimator`) over the vectors of the secondary structures; and if no ordered pair
of positions has base-pair probability exactly `1 / (γ + 1)`, every secondary structure whose
vector is a γ-centroid estimator equals `T`.

Source: M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in
bioinformatics*, PLoS ONE 6 (2011), e16450, Appendix, "Secondary structure prediction of an RNA
sequence (Problem 2)", Property 6, from Corollary 1; the uniqueness clause is derived here. -/
theorem thresholdStructure_isGammaCentroidEstimator {w : ℕ → ℕ → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsStructure pair m s (thresholdStructure pair m s w (1 / (γ + 1))) ∧
      IsGammaCentroidEstimator (boltzmannPosterior pair m s w) (structureVectors pair m s) γ
        (toVector s (thresholdStructure pair m s w (1 / (γ + 1)))) ∧
      ((∀ i j, i < s.length → j < s.length → pairProb pair m s w i j ≠ 1 / (γ + 1)) →
        ∀ P ∈ structures pair m s,
          IsGammaCentroidEstimator (boltzmannPosterior pair m s w) (structureVectors pair m s) γ
              (toVector s P) →
            P = thresholdStructure pair m s w (1 / (γ + 1))) := by
  have ht : 1 / 2 ≤ 1 / (γ + 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hT := isStructure_thresholdStructure (pair := pair) (m := m) (s := s) hw ht
  have hTmem : thresholdStructure pair m s w (1 / (γ + 1)) ∈ structures pair m s :=
    (mem_structures pair m s _).mpr hT
  have hc : consensus (boltzmannPosterior pair m s w) γ ∈ structureVectors pair m s :=
    ⟨_, hTmem, toVector_thresholdStructure w γ⟩
  have hsum := sum_boltzmannPosterior (pair := pair) (m := m) (s := s) hw
  refine ⟨hT, ?_, fun hne P hP hPc => ?_⟩
  · rw [toVector_thresholdStructure]
    exact isGammaCentroidEstimator_consensus _ hsum (by linarith) hc
  · have hne' (q : Fin s.length × Fin s.length) :
        marginal (boltzmannPosterior pair m s w) q ≠ 1 / (γ + 1) := by
      rw [marginal_boltzmannPosterior]
      exact hne _ _ q.1.isLt q.2.isLt
    have h := eq_consensus_of_isGammaCentroidEstimator _ hsum (by linarith) hc hne' hPc
    rw [← toVector_thresholdStructure] at h
    exact toVector_injOn hP hTmem h

end Cslib.Bioinformatics.RNA.GammaCentroid
