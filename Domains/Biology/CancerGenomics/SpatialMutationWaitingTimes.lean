/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.ENatENNReal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Waiting times for mutations in a spatial growth model

Sites of a space `X` carry types `0, 1, 2, …`; at time `0` every site has type `0`. The
opportunities for the `(i + 1)`-th mutation form a set `M i` of space–time points `(y, s)`. If
`(y, s) ∈ M i`, `s ≥ 0` and the site `y` has type at least `i` at time `s`, a mutant region
starts at `y` and grows at speed `α`: at time `t ≥ s` it is the closed ball of radius
`α (t - s)` around `y`, and its sites have type at least `i + 1`. The waiting time `σ_k` is the
first time some site has type `k`. On the flat torus of side `L` with the Euclidean distance and
with independent Poisson sets `M i` of rates `μ_{i+1}` per unit volume and time, this is the model
of Foo, Leder and Schweinsberg (2020).

## Main definitions

* `covered`, `arrivals`, `waitingTime`: the sets `ψ_i(t)` of sites of type at least `i`, the
  mutation events, and the waiting times `σ_k`, for any distance `ρ`, speed `α` and
  configuration `M`.
* `instantSweepTime`, `delayedSweepTime`: the times of the successive first mutations when each
  new type covers the space at once, and when every type needs a further time `D` to cover it.
* `Torus`, `torusDist`, `torusScale`, `rescaleMap`: the flat torus `(ℝ / Lℤ)^d`, its Euclidean
  distance, and the rescaling of space by `1 / L` and time by `α / L`.
* `IsIndepPoissonFamily`, `circleVolume`, `spaceTimeVolume`, `IsMutationModel`: independent
  Poisson point sets, Lebesgue measure on the torus times the time half-line, and the random
  model on the torus with mutation rates `μ`.
* `volumeBound`: the iterated integrals `m_0 = 1`, `m_{j+1}(t) = ∫_0^t c_j m_j(u) γ (t - u)^d du`
  that bound the mean volumes of the types.

## Main results

* `instantSweepTime_le_waitingTime`: `σ_k` is at least the time of the `k`-th first mutation of the
  instant-sweep comparison; adding opportunities only lowers `σ_k` (`waitingTime_antitone`).
* `waitingTime_le_delayedSweepTime`: if `0 ≤ α` and `ρ x y ≤ α D` for all sites, `σ_k` is at most
  the time of the `k`-th first mutation of the delayed comparison; on the unit torus with speed
  `1`, `D = √d / 2` works (`torusDist_le`, `waitingTime_le_delayedSweepTime_unitTorus`). These are
  the couplings behind the stochastic bounds of Proposition 14 of the source.
* `IsMutationModel.rescale`: for `L, α > 0`, the model on the torus of side `L` with speed `α` and
  rates `μ_i`, rescaled by `rescaleMap`, is the model on the unit torus with speed `1` and rates
  `μ_i L^{d+1} / α`, and its waiting times are `(α / L) σ_k`. With `N = L^d` this is the exact
  rescaling `α σ_k / N^{1/d} = Z_{d,k}(μ_1 N^{(d+1)/d} / α, …)` behind Theorem 12 of the source.
* `tendsto_rate_two`: the rate condition of Corollary 13 of the source implies the one of
  Theorem 12 for the second mutation.
* `integral_pow_mul_sub_pow`, `volumeBound_eq`, `integral_volumeBound`: the Beta integral
  `∫_0^t u^a (t - u)^b du = a! b! t^{a+b+1} / (a + b + 1)!` and the closed forms
  `m_j(t) = (d!)^j γ^j c_0 ⋯ c_{j-1} t^{j(d+1)} / (j(d+1))!` and
  `∫_0^t c_j m_j = (d!)^j γ^j c_0 ⋯ c_j t^{jd+j+1} / (jd + j + 1)!`, the computation behind
  the upper bound of Proposition 15 of the source.

## Implementation notes

The index is shifted by one against the source: `M i` is the source's `Π_{i+1}`, `covered M i` is
`ψ_i` and `waitingTime M k` is `σ_k`. Waiting times take values in `[0, ∞]`, with `∞` when no
site ever reaches type `k`.

## References

* J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
  arXiv:2001.01175 (2020), Section 1 (the model), Section 4 (the construction from independent
  Poisson processes, Equation (8)), Theorem 12, Corollary 13 and Propositions 14 and 15.
* G. Last, M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2017),
  Definition 3.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Domains.Biology.CancerGenomics.SpatialMutationWaitingTimes

variable {X Y : Type*}

/-! ### The deterministic model -/

section Model

variable (ρ : X → X → ℝ) (α : ℝ) (M : ℕ → Set (X × ℝ))

/-- **Sites of type at least `i` at time `t`.** For a distance `ρ`, a speed `α` and sets `M j` of
space–time points (the opportunities for the `(j + 1)`-th mutation), `covered ρ α M i t` is
defined by recursion on `i`:

* `covered ρ α M 0 t` is the whole space;
* `x ∈ covered ρ α M (i + 1) t` iff some `(y, s) ∈ M i` with `0 ≤ s ≤ t` and
  `y ∈ covered ρ α M i s` satisfies `ρ y x ≤ α (t - s)`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 4 (the sets `ψ_k(t)` and `R(x, t)` of Equation (8), with `M i`
in the role of `Π_{i+1}`). -/
noncomputable def covered : ℕ → ℝ → Set X
  | 0, _ => univ
  | i + 1, t => {x | ∃ p ∈ M i, 0 ≤ p.2 ∧ p.2 ≤ t ∧ p.1 ∈ covered i p.2 ∧
      ρ p.1 x ≤ α * (t - p.2)}

/-- **Mutation events.** `arrivals ρ α M i` is the set of points `(y, s) ∈ M i` with `0 ≤ s`
and `y ∈ covered ρ α M i s`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 4 (a point `(x, t)` of `Π_k` with `x` of type `k - 1` at time
`t`). -/
noncomputable def arrivals (i : ℕ) : Set (X × ℝ) :=
  {p | p ∈ M i ∧ 0 ≤ p.2 ∧ p.1 ∈ covered ρ α M i p.2}

/-- **Waiting time for `k` mutations.** `waitingTime ρ α M 0 = 0`, and `waitingTime ρ α M (k + 1)`
is the infimum in `[0, ∞]` of `s` over the points `(y, s)` of `arrivals ρ α M k`, which is `∞`
when there is no such point.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 1 (the time `σ_k`) and Section 4 (its construction). -/
noncomputable def waitingTime : ℕ → ℝ≥0∞
  | 0 => 0
  | k + 1 => ⨅ p ∈ arrivals ρ α M k, ENNReal.ofReal p.2

variable {ρ α M}

/-- **Membership in the next covered set.** A site `x` has type at least `i + 1` at time `t`
iff some mutation event `(y, s)` of type `i + 1` has `s ≤ t` and `ρ y x ≤ α (t - s)`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 4. -/
theorem mem_covered_succ {i : ℕ} {t : ℝ} {x : X} :
    x ∈ covered ρ α M (i + 1) t ↔
      ∃ p ∈ arrivals ρ α M i, p.2 ≤ t ∧ ρ p.1 x ≤ α * (t - p.2) := by
  constructor
  · rintro ⟨p, hp, h0, ht, hc, hd⟩
    exact ⟨p, ⟨hp, h0, hc⟩, ht, hd⟩
  · rintro ⟨p, ⟨hp, h0, hc⟩, ht, hd⟩
    exact ⟨p, hp, h0, ht, hc, hd⟩

/-- **A mutation event bounds the next waiting time.** If `(y, s)` is a mutation event of type
`k + 1`, then `σ_{k+1} ≤ s`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 4. -/
theorem waitingTime_succ_le {k : ℕ} {p : X × ℝ} (hp : p ∈ arrivals ρ α M k) :
    waitingTime ρ α M (k + 1) ≤ ENNReal.ofReal p.2 :=
  biInf_le (fun p : X × ℝ => ENNReal.ofReal p.2) hp

/-- **Mutation events come after the previous waiting time.** If `(y, s)` is a mutation event of
type `k + 1`, then `σ_k ≤ s`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 4. -/
theorem waitingTime_le_of_mem_arrivals {k : ℕ} {p : X × ℝ} (hp : p ∈ arrivals ρ α M k) :
    waitingTime ρ α M k ≤ ENNReal.ofReal p.2 := by
  cases k with
  | zero => exact zero_le
  | succ j =>
    obtain ⟨q, hq, hqt, -⟩ := mem_covered_succ.1 hp.2.2
    exact (waitingTime_succ_le hq).trans (ENNReal.ofReal_le_ofReal hqt)

/-- **Waiting times increase with the number of mutations.** `σ_k ≤ σ_{k+1}` for every `k`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 4. -/
theorem waitingTime_le_succ (k : ℕ) : waitingTime ρ α M k ≤ waitingTime ρ α M (k + 1) :=
  le_iInf₂ fun _ hp => waitingTime_le_of_mem_arrivals hp

/-- **The first waiting time.** `σ_1` is the infimum in `[0, ∞]` of `s` over the points
`(y, s) ∈ M 0` with `0 ≤ s`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 4. -/
theorem waitingTime_one :
    waitingTime ρ α M 1 = ⨅ p ∈ M 0, ⨅ (_ : 0 ≤ p.2), ENNReal.ofReal p.2 := by
  refine le_antisymm (le_iInf₂ fun p hp => le_iInf fun h0 => ?_)
    (le_iInf₂ fun p hp => iInf₂_le_of_le p hp.1 (iInf_le_of_le hp.2.1 le_rfl))
  exact waitingTime_succ_le ⟨hp, h0, trivial⟩

/-- **Waiting times as first hitting times.** If `ρ y y ≤ 0` for every site `y`, then
`σ_{k+1}` is the infimum in `[0, ∞]` of the times `t ≥ 0` at which some site has type at least
`k + 1`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 1 (`σ_k` is the first time some site has `k` mutations). -/
theorem waitingTime_succ_eq_iInf_covered (hρ : ∀ y, ρ y y ≤ 0) (k : ℕ) :
    waitingTime ρ α M (k + 1) =
      ⨅ t ∈ {t : ℝ | 0 ≤ t ∧ (covered ρ α M (k + 1) t).Nonempty}, ENNReal.ofReal t := by
  refine le_antisymm (le_iInf₂ fun t ht => ?_) (le_iInf₂ fun p hp => ?_)
  · obtain ⟨x, hx⟩ := ht.2
    obtain ⟨p, hp, hpt, -⟩ := mem_covered_succ.1 hx
    exact (waitingTime_succ_le hp).trans (ENNReal.ofReal_le_ofReal hpt)
  · refine iInf₂_le_of_le p.2 ⟨hp.2.1, p.1, mem_covered_succ.2 ⟨p, hp, le_rfl, ?_⟩⟩ le_rfl
    simpa using hρ p.1

/-- **More opportunities, more coverage.** If `M i ⊆ M' i` for every `i`, then
`covered ρ α M i t ⊆ covered ρ α M' i t` for all `i` and `t`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Proposition 15 (extra mutations only add type-`k` sites). -/
theorem covered_mono {M' : ℕ → Set (X × ℝ)} (h : ∀ i, M i ⊆ M' i) (i : ℕ) (t : ℝ) :
    covered ρ α M i t ⊆ covered ρ α M' i t := by
  induction i generalizing t with
  | zero => exact subset_rfl
  | succ i ih =>
    rintro x ⟨p, hp, h0, ht, hc, hd⟩
    exact ⟨p, h i hp, h0, ht, ih _ hc, hd⟩

/-- **More opportunities, earlier mutations.** If `M i ⊆ M' i` for every `i`, then the waiting
time of `M'` for `k` mutations is at most that of `M`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proofs of Propositions 14 and 15. -/
theorem waitingTime_antitone {M' : ℕ → Set (X × ℝ)} (h : ∀ i, M i ⊆ M' i) (k : ℕ) :
    waitingTime ρ α M' k ≤ waitingTime ρ α M k := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    exact le_iInf₂ fun p hp =>
      waitingTime_succ_le ⟨h k hp.1, hp.2.1, covered_mono h k p.2 hp.2.2⟩

end Model

/-! ### Comparison processes -/

section Comparison

/-- **First opportunity at or after a time.** For a set `S` of space–time points and
`s ∈ [0, ∞]`, `nextPointFrom S s` is the infimum in `[0, ∞]` of `t` over the points `(y, t) ∈ S`
with `0 ≤ t` and `s ≤ t`, which is `∞` when there is no such point.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Proposition 14. -/
noncomputable def nextPointFrom (S : Set (X × ℝ)) (s : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ p ∈ S, ⨅ (_ : 0 ≤ p.2 ∧ s ≤ ENNReal.ofReal p.2), ENNReal.ofReal p.2

/-- **First opportunity strictly after a time.** For a set `S` of space–time points and
`s ∈ [0, ∞]`, `nextPointAfter S s` is the infimum in `[0, ∞]` of `t` over the points
`(y, t) ∈ S` with `s < t`, which is `∞` when there is no such point.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Proposition 14. -/
noncomputable def nextPointAfter (S : Set (X × ℝ)) (s : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ p ∈ S, ⨅ (_ : s < ENNReal.ofReal p.2), ENNReal.ofReal p.2

/-- **Instant-sweep comparison times.** `instantSweepTime M 0 = 0` and
`instantSweepTime M (k + 1) = nextPointFrom (M k) (instantSweepTime M k)`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Proposition 14 (the modification in which every site takes a
new type as soon as its first mutation occurs). -/
noncomputable def instantSweepTime (M : ℕ → Set (X × ℝ)) : ℕ → ℝ≥0∞
  | 0 => 0
  | k + 1 => nextPointFrom (M k) (instantSweepTime M k)

/-- **Delayed-sweep comparison times.** For a delay `D`, `delayedSweepTime M D 0 = 0`,
`delayedSweepTime M D 1 = nextPointFrom (M 0) 0` and
`delayedSweepTime M D (k + 2) = nextPointAfter (M (k + 1)) (delayedSweepTime M D (k + 1) + D)`,
with `D` read in `[0, ∞]` as `ENNReal.ofReal D`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Proposition 14 (the modification in which further mutations
are suppressed until every site has the new type). -/
noncomputable def delayedSweepTime (M : ℕ → Set (X × ℝ)) (D : ℝ) : ℕ → ℝ≥0∞
  | 0 => 0
  | 1 => nextPointFrom (M 0) 0
  | k + 2 => nextPointAfter (M (k + 1)) (delayedSweepTime M D (k + 1) + ENNReal.ofReal D)

variable {ρ : X → X → ℝ} {α : ℝ} {M : ℕ → Set (X × ℝ)}

/-- **Instant sweeps give a lower bound.** For every distance `ρ`, speed `α`, configuration `M`
and `k`, `instantSweepTime M k ≤ σ_k`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Proposition 14 (lower bound). -/
theorem instantSweepTime_le_waitingTime (k : ℕ) :
    instantSweepTime M k ≤ waitingTime ρ α M k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    refine le_iInf₂ fun p hp => ?_
    exact iInf₂_le_of_le p hp.1
      (iInf_le_of_le ⟨hp.2.1, ih.trans (waitingTime_le_of_mem_arrivals hp)⟩ le_rfl)

/-- **Delayed sweeps give an upper bound.** If `0 ≤ α` and `ρ x y ≤ α D` for all sites `x, y`,
then `σ_k ≤ delayedSweepTime M D k` for every `k`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Proposition 14 (upper bound). -/
theorem waitingTime_le_delayedSweepTime (hα : 0 ≤ α) {D : ℝ} (hD : ∀ x y, ρ x y ≤ α * D)
    (k : ℕ) : waitingTime ρ α M k ≤ delayedSweepTime M D k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    cases k with
    | zero =>
      refine le_iInf₂ fun p hp => le_iInf fun h => ?_
      exact waitingTime_succ_le ⟨hp, h.1, trivial⟩
    | succ k =>
      refine le_iInf₂ fun p hp => le_iInf fun hlt => ?_
      have h1 : waitingTime ρ α M (k + 1) + ENNReal.ofReal D < ENNReal.ofReal p.2 :=
        lt_of_le_of_lt (add_le_add ih le_rfl) hlt
      have hsum : waitingTime ρ α M (k + 1) + ENNReal.ofReal D =
          ⨅ q ∈ arrivals ρ α M k, (ENNReal.ofReal q.2 + ENNReal.ofReal D) := by
        change (⨅ q ∈ arrivals ρ α M k, ENNReal.ofReal q.2) + _ = _
        rw [ENNReal.iInf_add]
        exact iInf_congr fun q => ENNReal.iInf_add
      rw [hsum] at h1
      obtain ⟨q, h1⟩ := iInf_lt_iff.1 h1
      obtain ⟨hq, hlt'⟩ := iInf_lt_iff.1 h1
      have hq0 : 0 ≤ q.2 := hq.2.1
      have hgap : q.2 < p.2 ∧ D ≤ p.2 - q.2 := by
        rcases le_or_gt 0 D with hD0 | hD0
        · rw [← ENNReal.ofReal_add hq0 hD0, ENNReal.ofReal_lt_ofReal_iff'] at hlt'
          constructor <;> linarith [hlt'.1]
        · rw [ENNReal.ofReal_of_nonpos hD0.le, add_zero, ENNReal.ofReal_lt_ofReal_iff'] at hlt'
          constructor <;> linarith [hlt'.1]
      refine waitingTime_succ_le ⟨hp, by linarith [hgap.1], mem_covered_succ.2 ⟨q, hq, hgap.1.le,
        (hD q.1 p.1).trans (mul_le_mul_of_nonneg_left hgap.2 hα)⟩⟩

end Comparison

/-! ### The flat torus -/

section Torus

/-- **Flat torus of side `L`.** `Torus L d` is the product `(ℝ / Lℤ)^d` of `d` copies of
`AddCircle L`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 4 (the torus `𝒯 = [0, L]^d`). -/
abbrev Torus (L : ℝ) (d : ℕ) : Type := Fin d → AddCircle L

/-- **Euclidean distance on the flat torus.** For `x y : Torus L d`,
`torusDist L d x y = √(∑ i, ‖x i - y i‖ ^ 2)`, where `‖u‖` for `u : AddCircle L` is the quotient
norm, the infimum of `|a|` over the representatives `a : ℝ` of `u`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 4 (the distances `d_L` and `|x - y|`). -/
noncomputable def torusDist (L : ℝ) (d : ℕ) (x y : Torus L d) : ℝ := √(∑ i, ‖x i - y i‖ ^ 2)

/-- **Diameter of the flat torus.** For `L ≠ 0`, every two points of `Torus L d` are at distance
at most `√d |L| / 2`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 2 (Case 1, the maximal distance `√d L / 2`) and the proof of
Proposition 14. -/
theorem torusDist_le {L : ℝ} (hL : L ≠ 0) {d : ℕ} (x y : Torus L d) :
    torusDist L d x y ≤ √d * |L| / 2 := by
  have h : ∑ i, ‖x i - y i‖ ^ 2 ≤ (d : ℝ) * (|L| / 2) ^ 2 := by
    calc ∑ i, ‖x i - y i‖ ^ 2 ≤ ∑ _i : Fin d, (|L| / 2) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (AddCircle.norm_le_half_period L hL) 2
      _ = (d : ℝ) * (|L| / 2) ^ 2 := by simp
  calc torusDist L d x y ≤ √((d : ℝ) * (|L| / 2) ^ 2) := Real.sqrt_le_sqrt h
    _ = √d * |L| / 2 := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
      ring

/-- **Delayed sweeps on the unit torus.** For every configuration `M` on `Torus 1 d` and every `k`,
the waiting time for `k` mutations with speed `1` is at most `delayedSweepTime M (√d / 2) k`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Proposition 14 (upper bound). -/
theorem waitingTime_le_delayedSweepTime_unitTorus {d : ℕ} (M : ℕ → Set (Torus 1 d × ℝ))
    (k : ℕ) : waitingTime (torusDist 1 d) 1 M k ≤ delayedSweepTime M (√d / 2) k :=
  waitingTime_le_delayedSweepTime zero_le_one
    (fun x y => by simpa [mul_div_assoc] using torusDist_le one_ne_zero x y) k

/-- **Rescaling the torus to unit side.** For `L ≠ 0`, `torusScale L hL d` applies
`AddCircle.equivAddCircle L 1` in every coordinate, the map sending the class of `a : ℝ` in
`AddCircle L` to the class of `a (L⁻¹ · 1)` in `AddCircle 1`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Theorem 12 (the site `x` of the rescaled process is the site
`N^{1/d} x` of the original one). -/
noncomputable def torusScale (L : ℝ) (hL : L ≠ 0) (d : ℕ) : Torus L d ≃ Torus 1 d :=
  Equiv.piCongrRight fun _ => (AddCircle.equivAddCircle L 1 hL one_ne_zero).toEquiv

/-- **Coordinates of the rescaled torus point.** For `L ≠ 0` and representatives `a i`,
`torusScale L hL d` maps the point with coordinates `a i` to the point with coordinates `a i / L`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Theorem 12. -/
theorem torusScale_apply_coe {L : ℝ} (hL : L ≠ 0) {d : ℕ} (a : Fin d → ℝ) :
    torusScale L hL d (fun i => (a i : AddCircle L)) =
      fun i => ((a i / L : ℝ) : AddCircle (1 : ℝ)) := by
  funext i
  change AddCircle.equivAddCircle L 1 hL one_ne_zero (a i : AddCircle L) = _
  rw [AddCircle.equivAddCircle_apply_mk]
  congr 1
  ring

/-- **Norms on the rescaled circle.** For `0 < L` and `u : AddCircle L`, the rescaled point
`AddCircle.equivAddCircle L 1 u` has norm `‖u‖ / L`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 4 (the distance `d_L`). -/
private theorem norm_equivAddCircle {L : ℝ} (hL : 0 < L) (u : AddCircle L) :
    ‖AddCircle.equivAddCircle L 1 hL.ne' one_ne_zero u‖ = L⁻¹ * ‖u‖ := by
  induction u using QuotientAddGroup.induction_on with
  | H a =>
    rw [AddCircle.equivAddCircle_apply_mk, AddCircle.norm_eq' 1 one_pos, AddCircle.norm_eq' L hL]
    have h : (1 : ℝ)⁻¹ * (a * (L⁻¹ * 1)) = L⁻¹ * a := by ring
    rw [h, one_mul, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

/-- **Distances on the rescaled torus.** For `0 < L`, `torusScale` divides the torus distance by
`L`: `torusDist 1 d (torusScale L hL d x) (torusScale L hL d y) = torusDist L d x y / L`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Theorem 12. -/
theorem torusDist_torusScale {L : ℝ} (hL : 0 < L) {d : ℕ} (x y : Torus L d) :
    torusDist 1 d (torusScale L hL.ne' d x) (torusScale L hL.ne' d y) =
      L⁻¹ * torusDist L d x y := by
  have h : ∀ i, ‖torusScale L hL.ne' d x i - torusScale L hL.ne' d y i‖ =
      L⁻¹ * ‖x i - y i‖ := fun i => by
    rw [← norm_equivAddCircle hL (x i - y i), map_sub]
    rfl
  unfold torusDist
  simp_rw [h, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end Torus

/-! ### Rescaling -/

section Rescaling

variable {ρ : X → X → ℝ} {α : ℝ} {M : ℕ → Set (X × ℝ)}

/-- **Waiting times of a rescaled configuration.** Let `e : X ≃ Y` multiply distances by
`r > 0`, that is `ρ' (e x) (e y) = r ρ x y` for all sites, and let `a > 0`. Moving each point
`(y, s)` of every `M i` to `(e y, a s)` and using the speed `α r / a` multiplies every waiting time
by `a`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Theorem 12 (the rescaled regions grow at speed
`α · N^{-1/d} · N^{1/d} / α`). -/
theorem waitingTime_image {ρ' : Y → Y → ℝ} (e : X ≃ Y) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hρ : ∀ x y, ρ' (e x) (e y) = r * ρ x y) (k : ℕ) :
    waitingTime ρ' (α * r / a) (fun i => (fun p : X × ℝ => (e p.1, a * p.2)) '' M i) k =
      ENNReal.ofReal a * waitingTime ρ α M k := by
  set M' : ℕ → Set (Y × ℝ) := fun i => (fun p : X × ℝ => (e p.1, a * p.2)) '' M i with hM'
  have hspeed : ∀ t s : ℝ, α * r / a * (a * t - a * s) = r * (α * (t - s)) := fun t s => by
    field_simp
  have hcov : ∀ i (t : ℝ) (x : X),
      e x ∈ covered ρ' (α * r / a) M' i (a * t) ↔ x ∈ covered ρ α M i t := by
    intro i
    induction i with
    | zero => intro t x; exact ⟨fun _ => trivial, fun _ => trivial⟩
    | succ i ih =>
      intro t x
      constructor
      · rintro ⟨p', ⟨p, hp, rfl⟩, h0, ht, hc, hd⟩
        refine ⟨p, hp, (mul_nonneg_iff_of_pos_left ha).1 h0, le_of_mul_le_mul_left ht ha,
          (ih p.2 p.1).1 hc, ?_⟩
        rw [hρ, hspeed] at hd
        exact le_of_mul_le_mul_left hd hr
      · rintro ⟨p, hp, h0, ht, hc, hd⟩
        refine ⟨(e p.1, a * p.2), ⟨p, hp, rfl⟩, mul_nonneg ha.le h0,
          mul_le_mul_of_nonneg_left ht ha.le, (ih p.2 p.1).2 hc, ?_⟩
        rw [hρ, hspeed]
        exact mul_le_mul_of_nonneg_left hd hr.le
  have harr : ∀ i, arrivals ρ' (α * r / a) M' i =
      (fun p : X × ℝ => (e p.1, a * p.2)) '' arrivals ρ α M i := by
    intro i
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h0, hc⟩
      exact ⟨p, ⟨hp, (mul_nonneg_iff_of_pos_left ha).1 h0, (hcov i p.2 p.1).1 hc⟩, rfl⟩
    · rintro ⟨p, ⟨hp, h0, hc⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, mul_nonneg ha.le h0, (hcov i p.2 p.1).2 hc⟩
  cases k with
  | zero => simp [waitingTime]
  | succ k =>
    change ⨅ q ∈ arrivals ρ' (α * r / a) M' k, ENNReal.ofReal q.2 =
      ENNReal.ofReal a * ⨅ p ∈ arrivals ρ α M k, ENNReal.ofReal p.2
    have h0 : ENNReal.ofReal a ≠ 0 := by simpa using ha
    rw [harr, iInf_image, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
    refine iInf_congr fun p => ?_
    rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
    exact iInf_congr fun _ => ENNReal.ofReal_mul ha.le

/-- **Space–time rescaling to the unit torus.** For `L ≠ 0` and `α : ℝ`,
`rescaleMap L hL α d (x, t) = (torusScale L hL d x, (α / L) t)`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Theorem 12 (the site `x` at time `t` of the rescaled process is
the site `N^{1/d} x` at time `N^{1/d} t / α` of the original one). -/
noncomputable def rescaleMap (L : ℝ) (hL : L ≠ 0) (α : ℝ) (d : ℕ) : Torus L d × ℝ → Torus 1 d × ℝ :=
  fun p => (torusScale L hL d p.1, α / L * p.2)

/-- **Rescaled waiting times on the torus.** For `0 < L` and `0 < α`, rescaling every point of a
configuration `M` on `Torus L d` by `rescaleMap` turns the waiting times for speed `α` into those
for speed `1` on the unit torus, multiplied by `α / L`:
`σ_k(rescaled, speed 1) = (α / L) σ_k(M, speed α)`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Theorem 12. -/
theorem waitingTime_rescale {L : ℝ} (hL : 0 < L) (hα : 0 < α) {d : ℕ}
    (M : ℕ → Set (Torus L d × ℝ)) (k : ℕ) :
    waitingTime (torusDist 1 d) 1 (fun i => rescaleMap L hL.ne' α d '' M i) k =
      ENNReal.ofReal (α / L) * waitingTime (torusDist L d) α M k := by
  have h := waitingTime_image (ρ := torusDist L d) (α := α) (M := M) (torusScale L hL.ne' d)
    (inv_pos.2 hL) (div_pos hα hL) (fun x y => torusDist_torusScale hL x y) k
  have h1 : α * L⁻¹ / (α / L) = 1 := by field_simp
  rw [h1] at h
  exact h

end Rescaling


/-! ### Independent Poisson point sets and the random model on the torus -/

section Poisson

variable {Ω E F ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]

/-- **Independent Poisson point sets.** `IsIndepPoissonFamily P S ν` says that under `P` the
random sets `S i ω ⊆ E` (`i : ι`) are independent Poisson point sets with intensities `ν i`:
for every `n`, indices `i j` and measurable sets `A j` (`j : Fin n`) with `ν (i j) (A j) < ∞`
such that `A j` and `A j'` are disjoint whenever `j ≠ j'` and `i j = i j'`, the law under `P` of
the vector of counts `#(S (i j) ω ∩ A j)`, read in `[0, ∞]`, is the product over `j` of the
Poisson laws of means `ν (i j) (A j)`.

Source: G. Last, M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press
(2017), Definition 3.1, applied to the independent processes `Π_k` of J. Foo, K. Leder,
J. Schweinsberg, *Mutation timing in a spatial model of evolution*, arXiv:2001.01175 (2020),
Section 4. -/
def IsIndepPoissonFamily (P : Measure Ω) (S : ι → Ω → Set E) (ν : ι → Measure E) : Prop :=
  ∀ (n : ℕ) (i : Fin n → ι) (A : Fin n → Set E), (∀ j, MeasurableSet (A j)) →
    (∀ j, ν (i j) (A j) ≠ ∞) → (∀ j j', j ≠ j' → i j = i j' → Disjoint (A j) (A j')) →
    P.map (fun ω j => ((S (i j) ω ∩ A j).encard : ℝ≥0∞)) =
      Measure.pi fun j => (poissonMeasure (ν (i j) (A j)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)

/-- **Mapping theorem for independent Poisson point sets.** If the random sets `S i` are
independent Poisson point sets with intensities `ν i` and `g : E ≃ᵐ F` is a measurable
equivalence, the image sets `g '' S i ω` are independent Poisson point sets with intensities
`(ν i).map g`.

Source: G. Last, M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press
(2017), Theorem 5.1. -/
theorem IsIndepPoissonFamily.image {P : Measure Ω} {S : ι → Ω → Set E} {ν : ι → Measure E}
    (h : IsIndepPoissonFamily P S ν) (g : E ≃ᵐ F) :
    IsIndepPoissonFamily P (fun i ω => g '' S i ω) (fun i => (ν i).map g) := by
  intro n i A hA hfin hdisj
  have hpre : ∀ j, (ν (i j)).map g (A j) = ν (i j) (g ⁻¹' A j) := fun j => g.map_apply _
  have hcount : ∀ ω j, ((g '' S (i j) ω ∩ A j).encard : ℝ≥0∞) =
      ((S (i j) ω ∩ g ⁻¹' A j).encard : ℝ≥0∞) := by
    intro ω j
    rw [← Set.image_inter_preimage, g.injective.encard_image]
  simp only [hcount, hpre]
  exact h n i (fun j => g ⁻¹' A j) (fun j => g.measurable (hA j))
    (fun j => by rw [← hpre]; exact hfin j) fun j j' hne heq => (hdisj j j' hne heq).preimage g

/-- **Lebesgue measure on the circle `ℝ / Lℤ`.** `circleVolume L` is the image under the quotient
map `ℝ → AddCircle L` of Lebesgue measure restricted to the interval `(0, L]`, which is empty when
`L ≤ 0`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 4 (the Lebesgue measure `|A|` on the torus). -/
noncomputable def circleVolume (L : ℝ) : Measure (AddCircle L) :=
  (volume.restrict (Ioc 0 L)).map ((↑) : ℝ → AddCircle L)

/-- **Finiteness of the circle measure.** `circleVolume L` is a finite measure. -/
instance (L : ℝ) : IsFiniteMeasure (circleVolume L) := by
  unfold circleVolume
  infer_instance

/-- **Circle measure agrees with the Haar measure.** For `0 < L`, `circleVolume L` is the standard
measure `volume` on `AddCircle L`, the Haar measure of total mass `L`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 4. -/
theorem circleVolume_eq_volume (L : ℝ) [Fact (0 < L)] : circleVolume L = volume := by
  have h := (AddCircle.measurePreserving_mk L 0).map_eq
  rwa [zero_add] at h

/-- **Circle measure for a nonpositive side.** For `L ≤ 0`, `circleVolume L = 0`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 4. -/
theorem circleVolume_of_nonpos {L : ℝ} (hL : L ≤ 0) : circleVolume L = 0 := by
  rw [circleVolume, Ioc_eq_empty (not_lt.2 hL), Measure.restrict_empty, Measure.map_zero]

/-- **Space–time Lebesgue measure on the torus.** `spaceTimeVolume L d` is the product of
`circleVolume L` over the `d` coordinates of `Torus L d`, times Lebesgue measure on the time
half-line `[0, ∞)`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 4 (Poisson processes on `𝒯 × [0, ∞)` of constant
intensity). -/
noncomputable def spaceTimeVolume (L : ℝ) (d : ℕ) : Measure (Torus L d × ℝ) :=
  (Measure.pi fun _ : Fin d => circleVolume L).prod (volume.restrict (Ici 0))

/-- **The spatial mutation model on the torus.** `IsMutationModel P L d k μ M` says that under
`P` the sets `M 0 ω, …, M (k - 1) ω ⊆ Torus L d × ℝ` of mutation opportunities are independent
Poisson point sets, `M i` with intensity `μ i • spaceTimeVolume L d`, that is rate `μ i` per unit
volume and unit time on `Torus L d × [0, ∞)`; the rate is read in `[0, ∞]` as
`ENNReal.ofReal (μ i)`, so `μ i ≤ 0` gives intensity zero. Here `M i` and `μ i` are the source's
`Π_{i+1}` and `μ_{i+1}`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 1 and Section 4. -/
def IsMutationModel (P : Measure Ω) (L : ℝ) (d k : ℕ) (μ : Fin k → ℝ)
    (M : ℕ → Ω → Set (Torus L d × ℝ)) : Prop :=
  IsIndepPoissonFamily P (fun i : Fin k => M i) fun i =>
    ENNReal.ofReal (μ i) • spaceTimeVolume L d

/-- A product of `n` copies of `c • ν` is `c ^ n` times the product of copies of `ν`. -/
private theorem pi_const_eq_smul {n : ℕ} {β : Type*} [MeasurableSpace β] {ν ν' : Measure β}
    [SigmaFinite ν] [SigmaFinite ν'] {c : ℝ≥0∞} (h : ν' = c • ν) :
    Measure.pi (fun _ : Fin n => ν') = c ^ n • Measure.pi fun _ : Fin n => ν := by
  refine Measure.pi_eq fun s _ => ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul, h]
  simp [Finset.prod_mul_distrib, Finset.prod_const]

/-- A product measure with a rescaled second factor. -/
private theorem prod_eq_smul_of_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {ν ν' : Measure β} [SFinite ν] [SFinite ν'] {c : ℝ≥0∞} (h : ν' = c • ν) :
    μ.prod ν' = c • μ.prod ν := by
  ext s hs
  rw [Measure.prod_apply hs, smul_apply, Measure.prod_apply hs, smul_eq_mul,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hs)]
  refine lintegral_congr fun x => ?_
  rw [h, smul_apply, smul_eq_mul]

/-- **Rescaling the circle measure.** For `0 < L`, the image of `circleVolume L` under
`AddCircle.equivAddCircle L 1` is `L • circleVolume 1`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Theorem 12. -/
private theorem map_equivAddCircle_circleVolume {L : ℝ} (hL : 0 < L) :
    (circleVolume L).map (AddCircle.equivAddCircle L 1 hL.ne' one_ne_zero) =
      ENNReal.ofReal L • circleVolume 1 := by
  have he : Measurable (AddCircle.equivAddCircle L 1 hL.ne' one_ne_zero) :=
    (AddCircle.continuous_equivAddCircle L 1 hL.ne' one_ne_zero).measurable
  have hcomp : (AddCircle.equivAddCircle L 1 hL.ne' one_ne_zero) ∘ ((↑) : ℝ → AddCircle L) =
      ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ fun x => x * L⁻¹ := by
    funext x
    simp [AddCircle.equivAddCircle_apply_mk]
  have hpre : (fun x : ℝ => x * L⁻¹) ⁻¹' Ioc 0 1 = Ioc 0 L := by
    ext x
    simp only [mem_preimage, mem_Ioc]
    rw [mul_inv_le_iff₀ hL, one_mul, mul_pos_iff_of_pos_right (inv_pos.2 hL)]
  have hres := Measure.restrict_map (μ := volume) (measurable_mul_const L⁻¹)
    (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
  rw [hpre, Real.map_volume_mul_right (inv_ne_zero hL.ne'), inv_inv, abs_of_pos hL,
    Measure.restrict_smul] at hres
  unfold circleVolume
  rw [Measure.map_map he (AddCircle.measurable_mk' (a := L)), hcomp,
    ← Measure.map_map (AddCircle.measurable_mk' (a := 1)) (measurable_mul_const L⁻¹), ← hres,
    Measure.map_smul]
  exact (AddCircle.measurable_mk' (a := 1)).aemeasurable

/-- **Rescaling time.** For `0 < a`, the image of Lebesgue measure on `[0, ∞)` under `s ↦ a s` is
`a⁻¹` times Lebesgue measure on `[0, ∞)`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Theorem 12. -/
private theorem map_mul_restrict_Ici {a : ℝ} (ha : 0 < a) :
    (volume.restrict (Ici (0 : ℝ))).map (fun s => a * s) =
      ENNReal.ofReal a⁻¹ • volume.restrict (Ici 0) := by
  have hpre : (fun s : ℝ => a * s) ⁻¹' Ici 0 = Ici 0 := by
    ext s
    simp [mul_nonneg_iff_of_pos_left ha]
  have hres := Measure.restrict_map (μ := volume) (measurable_const_mul a)
    (measurableSet_Ici (a := (0 : ℝ)))
  rw [hpre, Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.2 ha),
    Measure.restrict_smul] at hres
  exact hres.symm

/-- **Rescaling the space–time measure.** For `0 < L` and `0 < α`, the image of
`spaceTimeVolume L d` under `rescaleMap L hL α d` is `(L ^ (d + 1) / α) • spaceTimeVolume 1 d`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Theorem 12 (the rate `μ_i · N · N^{1/d} / α` of the rescaled
process). -/
theorem map_rescaleMap_spaceTimeVolume {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (d : ℕ) :
    (spaceTimeVolume L d).map (rescaleMap L hL.ne' α d) =
      ENNReal.ofReal (L ^ (d + 1) / α) • spaceTimeVolume 1 d := by
  have he : Measurable (AddCircle.equivAddCircle L 1 hL.ne' one_ne_zero) :=
    (AddCircle.continuous_equivAddCircle L 1 hL.ne' one_ne_zero).measurable
  have hS : Measurable (torusScale L hL.ne' d) :=
    Measurable.of_eval fun i => he.comp (measurable_pi_apply i)
  have hT : Measurable fun s : ℝ => α / L * s := measurable_const_mul _
  have hpi : (Measure.pi fun _ : Fin d => circleVolume L).map (torusScale L hL.ne' d) =
      ENNReal.ofReal L ^ d • Measure.pi fun _ : Fin d => circleVolume 1 := by
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin d => circleVolume L)
      (f := fun _ => AddCircle.equivAddCircle L 1 hL.ne' one_ne_zero) fun _ => he.aemeasurable
    rw [show (torusScale L hL.ne' d : Torus L d → Torus 1 d) =
      fun x i => AddCircle.equivAddCircle L 1 hL.ne' one_ne_zero (x i) from rfl, h1]
    exact pi_const_eq_smul (map_equivAddCircle_circleVolume hL)
  have htime : (volume.restrict (Ici (0 : ℝ))).map (fun s => α / L * s) =
      ENNReal.ofReal (L / α) • volume.restrict (Ici 0) := by
    rw [map_mul_restrict_Ici (div_pos hα hL), inv_div]
  unfold spaceTimeVolume
  rw [show rescaleMap L hL.ne' α d = Prod.map (torusScale L hL.ne' d) (fun s => α / L * s)
      from rfl, ← Measure.map_prod_map _ _ hS hT, hpi, Measure.prod_smul_left,
    prod_eq_smul_of_eq _ htime, smul_smul, ← ENNReal.ofReal_pow hL.le,
    ← ENNReal.ofReal_mul (by positivity), show L ^ d * (L / α) = L ^ (d + 1) / α by ring]

/-- **Exact rescaling to the unit torus.** Let `0 < L` and `0 < α`, and let the sets `M i` form the
model on `Torus L d` with rates `μ i` (`IsMutationModel P L d k μ M`). Then the rescaled sets
`rescaleMap L hL α d '' M i ω` form the model on the unit torus `Torus 1 d` with rates
`μ i L^{d+1} / α`, and for every `ω` the waiting time for `k` mutations of the rescaled sets with
speed `1` is `(α / L)` times the waiting time of `M` with speed `α`.

With `N = L^d` the rates are `μ_i N^{(d+1)/d} / α` and the time factor is `α / N^{1/d}`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Theorem 12. -/
theorem IsMutationModel.rescale {P : Measure Ω} {L α : ℝ} {d k : ℕ} {μ : Fin k → ℝ}
    {M : ℕ → Ω → Set (Torus L d × ℝ)} (hL : 0 < L) (hα : 0 < α)
    (h : IsMutationModel P L d k μ M) :
    IsMutationModel P 1 d k (fun i => μ i * L ^ (d + 1) / α)
        (fun i ω => rescaleMap L hL.ne' α d '' M i ω) ∧
      ∀ ω, waitingTime (torusDist 1 d) 1 (fun i => rescaleMap L hL.ne' α d '' M i ω) k =
        ENNReal.ofReal (α / L) * waitingTime (torusDist L d) α (fun i => M i ω) k := by
  refine ⟨?_, fun ω => waitingTime_rescale hL hα _ k⟩
  let g : Torus L d × ℝ ≃ᵐ Torus 1 d × ℝ :=
    MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrRight fun _ =>
        (AddCircle.homeomorphAddCircle L 1 hL.ne' one_ne_zero).toMeasurableEquiv)
      (MeasurableEquiv.mulLeft₀ (α / L) (div_pos hα hL).ne')
  have hg : (g : Torus L d × ℝ → Torus 1 d × ℝ) = rescaleMap L hL.ne' α d := rfl
  have hν : (fun i : Fin k => (ENNReal.ofReal (μ i) • spaceTimeVolume L d).map g) =
      fun i => ENNReal.ofReal (μ i * L ^ (d + 1) / α) • spaceTimeVolume 1 d := by
    funext i
    rw [Measure.map_smul, hg, map_rescaleMap_spaceTimeVolume hL hα, smul_smul,
      ← ENNReal.ofReal_mul' (by positivity), mul_div_assoc]
    exact g.measurable.aemeasurable
  have h2 := h.image g
  rw [hν] at h2
  exact h2

/-- **Rates of the two-mutation critical regime.** Let `d ≠ 0` and, along a filter, let `N > 0`,
`α ≠ 0` and `μ₁ ≠ 0`. If `μ₁ N^{(d+1)/d} / α → c₁` and `μ₂ α^d / (N μ₁)^{d+1} → c₂`, then
`μ₂ N^{(d+1)/d} / α → c₂ c₁^{d+1}`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Corollary 13. -/
theorem tendsto_rate_two {ι : Type*} {l : Filter ι} {d : ℕ} (hd : d ≠ 0) {N α μ₁ μ₂ : ι → ℝ}
    {c₁ c₂ : ℝ} (hN : ∀ n, 0 < N n) (hα : ∀ n, α n ≠ 0) (hμ : ∀ n, μ₁ n ≠ 0)
    (h₁ : Tendsto (fun n => μ₁ n * N n ^ (((d : ℝ) + 1) / d) / α n) l (𝓝 c₁))
    (h₂ : Tendsto (fun n => μ₂ n * α n ^ d / (N n * μ₁ n) ^ (d + 1)) l (𝓝 c₂)) :
    Tendsto (fun n => μ₂ n * N n ^ (((d : ℝ) + 1) / d) / α n) l (𝓝 (c₂ * c₁ ^ (d + 1))) := by
  have key : ∀ n, μ₂ n * N n ^ (((d : ℝ) + 1) / d) / α n =
      μ₂ n * α n ^ d / (N n * μ₁ n) ^ (d + 1) *
        (μ₁ n * N n ^ (((d : ℝ) + 1) / d) / α n) ^ (d + 1) := by
    intro n
    have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
    have hq0 : 0 < N n ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos (hN n) _
    have hNq : N n = (N n ^ ((1 : ℝ) / d)) ^ d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hN n).le, one_div_mul_cancel hd',
        Real.rpow_one]
    have hNq' : N n ^ (((d : ℝ) + 1) / d) = (N n ^ ((1 : ℝ) / d)) ^ (d + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hN n).le]
      congr 1
      push_cast
      field_simp
    have hαn := hα n
    have hμn := hμ n
    rw [hNq']
    generalize N n ^ ((1 : ℝ) / d) = q at hNq hq0 ⊢
    rw [hNq]
    have hq := hq0.ne'
    rw [div_pow, mul_pow, div_mul_div_comm, div_eq_div_iff hαn (by simp [hq, hμn, hαn])]
    ring
  simp_rw [key]
  exact h₂.mul (h₁.pow (d + 1))

end Poisson


/-! ### Iterated volume integrals -/

section VolumeBound

/-- **Beta integrals with natural exponents.** For natural numbers `a, b` and every real `t`,
`∫_0^t u^a (t - u)^b du = a! b! t^{a+b+1} / (a + b + 1)!`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 3 (the identity `∫_0^1 y^a (1 - y)^b dy = a! b! / (a + b + 1)!`
used for Equation (4)). -/
theorem integral_pow_mul_sub_pow (a b : ℕ) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, u ^ a * (t - u) ^ b =
      a.factorial * b.factorial * t ^ (a + b + 1) / (a + b + 1).factorial := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [Nat.factorial_succ]
    push_cast
    have h1 : ((a.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    simp [zero_pow (Nat.succ_ne_zero a)]
  | succ b ih =>
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun x => (t - x) ^ (b + 1))
        ((b + 1 : ℕ) * (t - x) ^ b * (-1)) x := fun x _ => by
      simpa using ((hasDerivAt_id x).const_sub t).fun_pow (b + 1)
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun x : ℝ => x ^ (a + 1) / (a + 1 : ℕ))
        (x ^ a) x := fun x _ => by
      have h := (hasDerivAt_pow (a + 1) x).div_const ((a + 1 : ℕ) : ℝ)
      have ha : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      convert h using 1
      field_simp
      simp
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    have hcomm : ∫ u in (0 : ℝ)..t, u ^ a * (t - u) ^ (b + 1) =
        ∫ u in (0 : ℝ)..t, (t - u) ^ (b + 1) * u ^ a :=
      intervalIntegral.integral_congr fun u _ => by ring
    have hint : ∫ u in (0 : ℝ)..t, (b + 1 : ℕ) * (t - u) ^ b * (-1) * (u ^ (a + 1) / (a + 1 : ℕ))
        = -(((b + 1 : ℕ) : ℝ) / (a + 1 : ℕ)) * ∫ u in (0 : ℝ)..t, u ^ (a + 1) * (t - u) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by ring
    rw [hcomm, hparts, hint, ih (a + 1)]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a), zero_mul,
      mul_zero, zero_div, sub_zero, zero_sub, neg_mul, neg_neg]
    rw [show a + 1 + b + 1 = a + (b + 1) + 1 by ring, Nat.factorial_succ a,
      Nat.factorial_succ b]
    push_cast
    have h1 : ((a.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- **Iterated volume bound.** For `γ : ℝ`, `d : ℕ` and rates `c : ℕ → ℝ`,
`volumeBound γ d c 0 t = 1` and `volumeBound γ d c (j + 1) t` is the interval integral
`∫_0^t c_j · volumeBound γ d c j u · γ (t - u)^d du`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 3 (the recursion (3) for `v_k`) and proof of Proposition 15
(the bound on the mean volumes `m_k`). -/
noncomputable def volumeBound (γ : ℝ) (d : ℕ) (c : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j + 1, t => ∫ u in (0 : ℝ)..t, c j * volumeBound γ d c j u * γ * (t - u) ^ d

/-- **Closed form of the iterated volume bound.** For every `γ`, `d`, rates `c`, `j` and `t`,
`volumeBound γ d c j t = (d!)^j γ^j c_0 ⋯ c_{j-1} t^{j(d+1)} / (j(d+1))!`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 3, Equation (4) with `N = α = 1`, and proof of Proposition 15,
Equation (31). -/
theorem volumeBound_eq (γ : ℝ) (d : ℕ) (c : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    volumeBound γ d c j t = (d.factorial : ℝ) ^ j * γ ^ j * (∏ i ∈ Finset.range j, c i) *
      t ^ (j * (d + 1)) / (j * (d + 1)).factorial := by
  induction j generalizing t with
  | zero => simp [volumeBound]
  | succ j ih =>
    have hK : (fun u => c j * volumeBound γ d c j u * γ * (t - u) ^ d) = fun u =>
        c j * ((d.factorial : ℝ) ^ j * γ ^ j * (∏ i ∈ Finset.range j, c i)) * γ /
          (j * (d + 1)).factorial * (u ^ (j * (d + 1)) * (t - u) ^ d) := by
      funext u
      rw [ih u]
      ring
    change ∫ u in (0 : ℝ)..t, c j * volumeBound γ d c j u * γ * (t - u) ^ d = _
    rw [hK, intervalIntegral.integral_const_mul, integral_pow_mul_sub_pow,
      show j * (d + 1) + d + 1 = (j + 1) * (d + 1) by ring, Finset.prod_range_succ]
    have h1 : (((j * (d + 1)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : (((j + 1) * (d + 1)).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- **Integrated iterated volume bound.** For every `γ`, `d`, rates `c`, `j` and `t`,
`∫_0^t c_j · volumeBound γ d c j u du = (d!)^j γ^j c_0 ⋯ c_j t^{jd + j + 1} / (jd + j + 1)!`;
for `j = k - 1` this is the bound `(d!)^{k-1} γ^{k-1} c_1 ⋯ c_k t^{(k-1)d+k} / ((k-1)d+k)!` of
the source, with the index shifted by one.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), proof of Proposition 15 (the expected number of mutations to type `k`
and Equation (32)). -/
theorem integral_volumeBound (γ : ℝ) (d : ℕ) (c : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, c j * volumeBound γ d c j u =
      (d.factorial : ℝ) ^ j * γ ^ j * (∏ i ∈ Finset.range (j + 1), c i) *
        t ^ (j * d + j + 1) / (j * d + j + 1).factorial := by
  have hK : (fun u => c j * volumeBound γ d c j u) = fun u =>
      c j * ((d.factorial : ℝ) ^ j * γ ^ j * (∏ i ∈ Finset.range j, c i)) /
        (j * (d + 1)).factorial * u ^ (j * (d + 1)) := by
    funext u
    rw [volumeBound_eq]
    ring
  rw [hK, intervalIntegral.integral_const_mul, integral_pow, Finset.prod_range_succ,
    show j * (d + 1) + 1 = j * d + j + 1 by ring, Nat.factorial_succ (j * d + j)]
  have h1 : (((j * (d + 1)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((j * d + j).factorial : ℝ) ≠ 0 := by positivity
  rw [show j * (d + 1) = j * d + j by ring]
  push_cast
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
  field_simp

end VolumeBound

end Domains.Biology.CancerGenomics.SpatialMutationWaitingTimes
