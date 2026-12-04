/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic

/-!
# Evolutionary dynamics models of revision protocols

A population plays the strategies `ι` (a finite type); its state is a vector `x` of the
probability simplex (`simplex ι`), whose coordinate `x i` is the share of the population playing
`i`. A **revision protocol** `T` gives, for each state `x` and payoff vector `p`, the rate
`T x p i j` at which an agent playing `i` switches to `j`. The resulting **evolutionary dynamics
model** is `ẋ = V(x, p)`, with the mean dynamic `V = meanDynamic T`: the inflow into each strategy
minus the outflow from it.

## Main definitions

* `simplex ι`: the probability simplex, as a set of vectors.
* `meanDynamic T`: the mean dynamic of a revision protocol.
* `bestResponses p`: the population states that maximize `x ⬝ᵥ p` over the simplex.
* `IsNashStationary T`: the rest points of the mean dynamic are exactly the best responses.
* `IsDeltaPassive T S P`: `δ`-passivity of the mean dynamic, with storage function `S` and
  dissipation function `P`.

## Main results

* `isCompact_simplex`: the simplex is compact.
* `sum_meanDynamic`: the mean dynamic preserves the total mass, `∑ i, V i = 0`.
* `abs_meanDynamic_le`: for a protocol with rates in `[0, M]`, `|V i| ≤ card ι * M` on the
  simplex.
* `mem_bestResponses_iff`: a state is a best response to `p` exactly when it puts weight only on
  strategies of maximal payoff; `bestResponses_smul` and `bestResponses_add_const`: best responses
  do not change when `p` is multiplied by a positive number or shifted by a constant.

## Implementation notes

Population states are vectors in `ι → ℝ` rather than points of Mathlib's type `StdSimplex`, so
that solutions of the dynamics can be differentiated as curves in `ι → ℝ`.

## References

* N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary dynamics*,
  Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.1 (the evolutionary dynamics model
  (EDMa)–(EDMb)) and Section 3.3 (Nash stationarity and Assumption 2).
* W. H. Sandholm, *Population Games and Evolutionary Dynamics*, MIT Press (2010), Section 4.1.2
  (mean dynamics of revision protocols).
-/

@[expose] public section

open Set Finset

namespace MathlibExt.GameTheory.EvolutionaryDynamicsModel

variable {ι : Type*} [Fintype ι]

/-- **Probability simplex.** The vectors `x : ι → ℝ` whose coordinates are nonnegative and sum to
`1`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.1 (the simplex `𝕏`). -/
def simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- **Mean dynamic of a revision protocol.** For a revision protocol
`T : (ι → ℝ) → (ι → ℝ) → ι → ι → ℝ`, where `T x p i j` is the rate at which agents playing `i`
switch to `j` at the population state `x` and payoff vector `p`, the mean dynamic has coordinates
`V i = ∑_{j ≠ i} x j * T x p j i - x i * ∑_{j ≠ i} T x p i j`: the inflow into strategy `i` minus
the outflow from it.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.1, equation (EDMb); W. H.
Sandholm, *Population Games and Evolutionary Dynamics* (2010), Section 4.1.2. -/
def meanDynamic [DecidableEq ι] (T : (ι → ℝ) → (ι → ℝ) → ι → ι → ℝ) (x p : ι → ℝ) (i : ι) :
    ℝ :=
  ∑ j ∈ univ.erase i, x j * T x p j i - x i * ∑ j ∈ univ.erase i, T x p i j

/-- **Best responses to a payoff vector.** For a payoff vector `p : ι → ℝ`, the population states
`x` in the simplex with `y ⬝ᵥ p ≤ x ⬝ᵥ p` for every `y` in the simplex: the maximizers of the
average payoff `x ⬝ᵥ p` over the simplex.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.3 (the best response map `M`).
-/
def bestResponses (p : ι → ℝ) : Set (ι → ℝ) :=
  {x | x ∈ simplex ι ∧ ∀ y ∈ simplex ι, y ⬝ᵥ p ≤ x ⬝ᵥ p}

/-- **Nash stationary revision protocol.** A revision protocol `T` is Nash stationary when, for
every population state `x` in the simplex and every payoff vector `p`, the mean dynamic vanishes,
`meanDynamic T x p = 0`, exactly when `x` is a best response to `p`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.3, Definition 5 (condition
(NS)). -/
def IsNashStationary [DecidableEq ι] (T : (ι → ℝ) → (ι → ℝ) → ι → ι → ℝ) : Prop :=
  ∀ x ∈ simplex ι, ∀ p : ι → ℝ, meanDynamic T x p = 0 ↔ x ∈ bestResponses p

/-- **`δ`-passive revision protocol.** A revision protocol `T` is `δ`-passive with storage
function `S` and dissipation function `P`, both functions of pairs `(x, p)`, when on
`simplex ι ×ˢ univ`:
* `S ≥ 0` and `P ≥ 0`;
* at every `(x, p)` with `x` in the simplex, `S` has a derivative `D` within
  `simplex ι ×ˢ univ` such that `D (V, u) ≤ -P (x, p) + u ⬝ᵥ V` for every `u`, where
  `V = meanDynamic T x p` (the inequality `∂S/∂x V + ∂S/∂p u ≤ -P + uᵀV`);
* `P` is Lipschitz on `simplex ι ×ˢ closedBall 0 r` for every `r`, that is, on bounded sets of
  payoffs;
* `S (x, p) = 0` exactly when `V = 0`, and `P (x, p) = 0` exactly when `V = 0`.

Pairs carry the sup norm of the product.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.3, Assumption 2, conditions
(10a)–(10c), with a Lipschitz `P`, after M. J. Fox and J. S. Shamma (2013). Asking for `P` to be
Lipschitz only on bounded sets of payoffs, and reading the derivative of `S` as a derivative within
`simplex ι ×ˢ univ`, is not stated in the cited source. -/
structure IsDeltaPassive [DecidableEq ι] (T : (ι → ℝ) → (ι → ℝ) → ι → ι → ℝ)
    (S P : (ι → ℝ) × (ι → ℝ) → ℝ) : Prop where
  /-- The storage function is nonnegative. -/
  storage_nonneg : ∀ x ∈ simplex ι, ∀ p, 0 ≤ S (x, p)
  /-- The dissipation function is nonnegative. -/
  dissipation_nonneg : ∀ x ∈ simplex ι, ∀ p, 0 ≤ P (x, p)
  /-- The dissipation inequality (10a). -/
  exists_hasFDerivWithinAt : ∀ x ∈ simplex ι, ∀ p,
    ∃ D : (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ, HasFDerivWithinAt S D (simplex ι ×ˢ univ) (x, p) ∧
      ∀ u, D (meanDynamic T x p, u) ≤ -P (x, p) + u ⬝ᵥ meanDynamic T x p
  /-- The dissipation function is Lipschitz on bounded sets of payoffs. -/
  lipschitzOnWith : ∀ r : ℝ, ∃ K, LipschitzOnWith K P (simplex ι ×ˢ Metric.closedBall 0 r)
  /-- The storage function vanishes exactly at rest points (10b). -/
  storage_eq_zero_iff : ∀ x ∈ simplex ι, ∀ p, S (x, p) = 0 ↔ meanDynamic T x p = 0
  /-- The dissipation function vanishes exactly at rest points (10c). -/
  dissipation_eq_zero_iff : ∀ x ∈ simplex ι, ∀ p, P (x, p) = 0 ↔ meanDynamic T x p = 0

section Simplex

/-- **The probability simplex is compact.** For a finite type `ι`, the set `simplex ι` of vectors
`x : ι → ℝ` with nonnegative coordinates summing to `1` is compact.

Source: derived here (standard). -/
theorem isCompact_simplex : IsCompact (simplex ι) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed {y : ι → ℝ | ∀ i, 0 ≤ y i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {y : ι → ℝ | ∑ i, y i = 1} := isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hy.1 i)]
    calc y i ≤ ∑ j, y j := Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)
      _ = 1 := hy.2

end Simplex

section MeanDynamic

variable [DecidableEq ι] {T : (ι → ℝ) → (ι → ℝ) → ι → ι → ℝ}

/-- **The mean dynamic with sums over all strategies.** For a revision protocol `T`, a state `x`,
a payoff vector `p` and a strategy `i`, the mean dynamic satisfies
`V i = ∑ j, x j * T x p j i - x i * ∑ j, T x p i j`: the terms with `j = i` of the inflow and of
the outflow cancel.

Source: derived here. -/
theorem meanDynamic_eq (x p : ι → ℝ) (i : ι) :
    meanDynamic T x p i = ∑ j, x j * T x p j i - x i * ∑ j, T x p i j := by
  rw [meanDynamic, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (s := univ) (fun j => T x p i j) (Finset.mem_univ i)]
  ring

/-- **The mean dynamic preserves the total mass.** For every revision protocol `T`, population
vector `x` and payoff vector `p`, `∑ i, meanDynamic T x p i = 0`.

Source: derived here (standard; W. H. Sandholm, *Population Games and Evolutionary Dynamics*
(2010), Section 4.1.2). -/
theorem sum_meanDynamic (x p : ι → ℝ) : ∑ i, meanDynamic T x p i = 0 := by
  simp only [meanDynamic_eq, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sub_self _

/-- **Bounded rates give a bounded mean dynamic.** If `x` is in the simplex and
`0 ≤ T x p i j ≤ M` for all `i, j`, then `|meanDynamic T x p i| ≤ card ι * M` for every `i`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Appendix A, which uses that the mean
dynamic of a protocol with values in `[0, T̄]` is bounded; the explicit bound is derived here. -/
theorem abs_meanDynamic_le {x p : ι → ℝ} {M : ℝ} (hx : x ∈ simplex ι)
    (hT0 : ∀ i j, 0 ≤ T x p i j) (hTM : ∀ i j, T x p i j ≤ M) (i : ι) :
    |meanDynamic T x p i| ≤ Fintype.card ι * M := by
  rw [meanDynamic_eq]
  have hM : 0 ≤ M := (hT0 i i).trans (hTM i i)
  have hxi1 : x i ≤ 1 := by
    rw [← hx.2]; exact Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
  have hin0 : 0 ≤ ∑ j, x j * T x p j i := Finset.sum_nonneg fun j _ => mul_nonneg (hx.1 j) (hT0 j i)
  have hin : ∑ j, x j * T x p j i ≤ M := by
    calc ∑ j, x j * T x p j i ≤ ∑ j, x j * M :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hTM j i) (hx.1 j)
      _ = M := by rw [← Finset.sum_mul, hx.2, one_mul]
  have hout0 : 0 ≤ x i * ∑ j, T x p i j :=
    mul_nonneg (hx.1 i) (Finset.sum_nonneg fun j _ => hT0 i j)
  have hout : x i * ∑ j, T x p i j ≤ Fintype.card ι * M := by
    calc x i * ∑ j, T x p i j ≤ 1 * ∑ j, T x p i j :=
          mul_le_mul_of_nonneg_right hxi1 (Finset.sum_nonneg fun j _ => hT0 i j)
      _ ≤ ∑ _j : ι, M := by rw [one_mul]; exact Finset.sum_le_sum fun j _ => hTM i j
      _ = Fintype.card ι * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
    exact_mod_cast this
  have hMc : M ≤ Fintype.card ι * M := le_mul_of_one_le_left hM hcard
  rw [abs_le]
  constructor <;> linarith

end MeanDynamic

section BestResponses

/-- **Best responses put weight only on optimal strategies.** A vector `x` is a best response to
`p` exactly when it lies in the simplex and `p j ≤ p i` for every `j` whenever `x i > 0`.

Source: derived here (standard). -/
theorem mem_bestResponses_iff {p x : ι → ℝ} :
    x ∈ bestResponses p ↔ x ∈ simplex ι ∧ ∀ i, 0 < x i → ∀ j, p j ≤ p i := by
  classical
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, fun i hi j => ?_⟩
    by_contra hlt
    push Not at hlt
    -- move the weight of `i` to `j`
    set y : ι → ℝ := x + x i • (Pi.single j 1 - Pi.single i 1) with hy
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
    have hy0 : ∀ k, 0 ≤ y k := by
      intro k
      simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hk : k = i
      · subst hk; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hk]; nlinarith [hx.1 k]
        · simpa [hk, hkj] using hx.1 k
    have hy1 : ∑ k, y k = 1 := by
      simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [hx.2]
    have h1 := hmax y ⟨hy0, hy1⟩
    have h2 : y ⬝ᵥ p = x ⬝ᵥ p + x i * (p j - p i) := by
      simp only [hy, add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul]
      simp [dotProduct, Pi.single_apply]
    have h3 : 0 < x i * (p j - p i) := mul_pos hi (by linarith)
    linarith
  · rintro ⟨hx, hopt⟩
    refine ⟨hx, fun y hy => ?_⟩
    -- the average payoff of `x` is the largest payoff
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, 0 < x i₀ := by
      by_contra hcon
      push Not at hcon
      have : ∑ i, x i ≤ 0 := Finset.sum_nonpos fun i _ => hcon i
      linarith [hx.2]
    have hval : x ⬝ᵥ p = p i₀ := by
      have : ∀ i, x i * p i = x i * p i₀ := by
        intro i
        rcases (hx.1 i).lt_or_eq with h | h
        · exact congrArg _ (le_antisymm (hopt i₀ hi₀ i) (hopt i h i₀))
        · rw [← h]; ring
      simp only [dotProduct, this, ← Finset.sum_mul, hx.2, one_mul]
    rw [hval]
    calc y ⬝ᵥ p = ∑ i, y i * p i := rfl
      _ ≤ ∑ i, y i * p i₀ := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hopt i₀ hi₀ i) (hy.1 i)
      _ = p i₀ := by rw [← Finset.sum_mul, hy.2, one_mul]

/-- **Best responses ignore positive scalings of the payoff.** For `c > 0`,
`bestResponses (c • p) = bestResponses p`.

Source: derived here (standard). -/
theorem bestResponses_smul {c : ℝ} (hc : 0 < c) (p : ι → ℝ) :
    bestResponses (c • p) = bestResponses p := by
  ext x
  simp only [mem_bestResponses_iff, Pi.smul_apply, smul_eq_mul]
  refine and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ =>
    forall_congr' fun j => ?_
  exact mul_le_mul_iff_of_pos_left hc

/-- **Best responses ignore a common shift of the payoff.** For every `a`,
`bestResponses (p + fun _ => a) = bestResponses p`.

Source: derived here (standard). -/
theorem bestResponses_add_const (p : ι → ℝ) (a : ℝ) :
    bestResponses (p + fun _ => a) = bestResponses p := by
  ext x
  simp only [mem_bestResponses_iff, Pi.add_apply, add_le_add_iff_right]

end BestResponses

end MathlibExt.GameTheory.EvolutionaryDynamicsModel
