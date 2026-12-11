/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.UniformOn
public import WantedExt.Probability.RandomWalkFavouriteSitesErdosProblem1166Wanted

/-! # Shared sites in independent planar simple random walks -/

namespace WantedExt.Biology.Ecology.RandomWalkAssociation

open MathlibExt.Probability.RandomWalkFavouriteSitesErdosProblem1166Wanted (unitSteps walkPosition)
open scoped BigOperators

private abbrev Site := ℤ × ℤ
private abbrev Walk (n : ℕ) := Fin n → ↥unitSteps

private def position {n : ℕ} (w : Walk n) (t : ℕ) : Site :=
  walkPosition (fun k => if hk : k < n then (w ⟨k, hk⟩).val else 0) t

private def visitedSites {T : ℕ} (w : Walk T) : Finset Site :=
  (Finset.Icc 1 T).image (position w)

private def usedSites {T : ℕ} (F : Finset Site) (w : Walk T) : Finset Site :=
  visitedSites w ∩ F

private def siteAgents {N T : ℕ} (F : Finset Site) (w : Fin N → Walk T)
    (x : Site) : Finset (Fin N) :=
  Finset.univ.filter fun i => x ∈ usedSites F (w i)

private def associationGraph {N T : ℕ} (F : Finset Site) (w : Fin N → Walk T) :
    SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ ∃ x ∈ F, i ∈ siteAgents F w x ∧ j ∈ siteAgents F w x
  symm := by
    constructor
    rintro i j ⟨hij, x, hx, hi, hj⟩
    exact ⟨Ne.symm hij, x, hx, hj, hi⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private noncomputable abbrev finiteUniform (α : Type*) : @MeasureTheory.Measure α ⊤ :=
  @ProbabilityTheory.uniformOn α ⊤ Set.univ

private noncomputable def visitProbability (A : Finset Site) (T : ℕ) : ℝ :=
  (finiteUniform (Walk T)).real {w | A ⊆ visitedSites w}

private noncomputable def transitionProbability (x : Site) (n : ℕ) : ℝ :=
  (finiteUniform (Walk n)).real {w | position w n = x}

private noncomputable def firstArrivalProbability (x : Site) (n : ℕ) : ℝ :=
  (finiteUniform (Walk n)).real
    {w | 0 < n ∧ position w n = x ∧ ∀ t ∈ Finset.Ico 1 n, position w t ≠ x}

-- The index is half the time index in the paper: this is `a_{2k}`.
private noncomputable def inverseReturnCoeff : ℕ → ℝ
  | 0 => 1
  | k + 1 => ∑ c : Composition (k + 1),
      (-1 : ℝ) ^ c.blocks.length *
        (c.blocks.map fun j => transitionProbability 0 (2 * j)).prod

private noncomputable def cumulativeReturnCoeff (h : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (h + 1), inverseReturnCoeff k

/-- **Shared-site probabilities for random-walk association networks.** Independent simple walks
on `ℤ × ℤ` start at zero and use the four unit steps uniformly. The law up to time `T` is
represented by uniform counting on the product of the finite step histories. Only times `1`
through `T` contribute visits; at the origin a first arrival means the first positive return.
Let `F` be a finite set of sites, `eᵢ` the sites in `F` visited by agent `i`, and `Q(A,T)` the
probability that one walk visits all of `A`. The site hyperedges give a graph with an edge
between distinct agents exactly when they share a visited site.

The exact distribution of `eᵢ` is the alternating sum of `Q(A',T)` over supersets `A'` of `A`
inside `F`, with sign `(-1)^(|A'|-|A|)`. For any `K` distinct agents, `K ≥ 1`, the probability
that they share a site is the alternating sum of `Q(A,T)^K` over nonempty subsets of `F`, with
sign `(-1)^(|A|+1)`. Two agents give the edge probability.

At each positive time `n`, the transition probability `p_x(n)` is the convolution of the
first-arrival probabilities `q_x(k)` for `1 ≤ k ≤ n` with the return probabilities `p_0(n-k)`.
Set `a₀ = 1`; for `k ≥ 1`, `a₂ₖ` sums the signed return-probability products over the ordered
compositions of `k` into positive parts. The even first-arrival formula sums
`a₂ₖ p_x(2m-2k)` for `0 ≤ k < m`, and the odd formula sums `a₂ₖ p_x(2m+1-2k)` for
`0 ≤ k ≤ m`. Arrivals of the wrong parity or before the lattice distance have probability zero.
The singleton visit probability is the sum of positive-time first-arrival masses through `T`.
In even parity it sums `b_(m-h) p_x(2h)` over `1 ≤ h ≤ m`, `m = ⌊T/2⌋`. In odd parity it
sums `b_(m-h) p_x(2h+1)` over `0 ≤ h ≤ m`, `m = ⌊(T-1)/2⌋`; the condition `2h+1 ≤ T`
keeps the range empty at `T = 0`. Here `b_h = ∑_{k=0}^h a₂ₖ` is nonnegative and independent
of the site and time horizon.

Source: P. Cermelli, S. Marchese, L. Sacerdote and C. Zucca, *Animal social networks as
intersection graphs of random walks*, J. Math. Biol. 93 (2026), art. 72,
<https://doi.org/10.1007/s00285-026-02484-1>. Locators in the authors' arXiv:2511.11130v1:
§§3.1–3.3, Eqs. (14)–(16), (29); Proposition 1 and Corollary 1; Propositions 2–4,
Eqs. (35), (37)–(40) and Remarks 1–2, pp. 15–17; Proposition 9, Eq. (50), pp. 21–22; and,
for the edge probability, §5.1, Eq. (52), p. 23. The source does not prove the two
odd-parity formulas in the form stated here: its Eq. (37) sums the odd first-arrival terms
over $0 \le k \le m - 1$, and its Eq. (40) sums the odd singleton terms from $h = 1$; the
time-one terms included here are those of the examples in its Remark 1. -/
public theorem_wanted sharedSiteProbabilities (N T : ℕ) (F : Finset Site) :
    (∀ (w : Fin N → Walk T) (i j : Fin N),
      (associationGraph F w).Adj i j ↔ i ≠ j ∧ (usedSites F (w i) ∩ usedSites F (w j)).Nonempty) ∧
    (∀ A : Finset Site, A ⊆ F →
      (finiteUniform (Walk T)).real {w | usedSites F w = A} =
        ∑ B ∈ F.powerset.filter (A ⊆ ·),
          (-1 : ℝ) ^ (B.card - A.card) * visitProbability B T) ∧
    (∀ I : Finset (Fin N), I.Nonempty →
      (finiteUniform (Fin N → Walk T)).real {w | ∃ x ∈ F, ∀ i ∈ I, x ∈ usedSites F (w i)} =
        ∑ A ∈ F.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (A.card + 1) * visitProbability A T ^ I.card) ∧
    (∀ i j : Fin N, i ≠ j →
      (finiteUniform (Fin N → Walk T)).real {w | (associationGraph F w).Adj i j} =
        ∑ A ∈ F.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (A.card + 1) * visitProbability A T ^ 2) ∧
    (∀ (x : Site) (n : ℕ), 0 < n → transitionProbability x n =
      ∑ k ∈ Finset.Icc 1 n, firstArrivalProbability x k * transitionProbability 0 (n - k)) ∧
    (∀ (x : Site) (m : ℕ), Even (x.1 + x.2) → firstArrivalProbability x (2 * m) =
      ∑ k ∈ Finset.range m, inverseReturnCoeff k * transitionProbability x (2 * (m - k))) ∧
    (∀ (x : Site) (m : ℕ), Odd (x.1 + x.2) → firstArrivalProbability x (2 * m + 1) =
      ∑ k ∈ Finset.range (m + 1),
        inverseReturnCoeff k * transitionProbability x (2 * (m - k) + 1)) ∧
    (∀ (x : Site) (n : ℕ), (↑n - x.1 - x.2 : ℤ) % 2 ≠ 0 ∨ n < x.1.natAbs + x.2.natAbs →
      firstArrivalProbability x n = 0) ∧
    (∀ x : Site, visitProbability {x} T = ∑ n ∈ Finset.Icc 1 T, firstArrivalProbability x n) ∧
    (∀ x : Site, Even (x.1 + x.2) → visitProbability {x} T =
      ∑ h ∈ Finset.Icc 1 (T / 2), cumulativeReturnCoeff (T / 2 - h) *
        transitionProbability x (2 * h)) ∧
    (∀ x : Site, Odd (x.1 + x.2) → visitProbability {x} T =
      ∑ h ∈ (Finset.range (T + 1)).filter (fun h => 2 * h + 1 ≤ T),
        cumulativeReturnCoeff ((T - 1) / 2 - h) * transitionProbability x (2 * h + 1)) ∧
    ∀ h : ℕ, 0 ≤ cumulativeReturnCoeff h

end WantedExt.Biology.Ecology.RandomWalkAssociation
