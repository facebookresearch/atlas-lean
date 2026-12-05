/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Quasispecies
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Operations

/-!
# Critical curve for the Wright–Fisher quasispecies on class-dependent landscapes

Genotypes are words of length `ℓ` over an alphabet of size `κ ≥ 2`; each offspring mutates
independently at every site with probability `q`, the new letter being uniform among the
`κ - 1` others. The fitness `A k` depends only on the Hamming class `k` (distance to a master
sequence), `A 0 > A k` for `k ≥ 1`, `A K ≠ 1` and `A k = 1` for `k > K`. A population of `m`
individuals evolves by the Wright–Fisher process, and the numbers of individuals per class form
the occupancy Markov chain (`occupancyTransition`).

In the regime `ℓ → ∞`, `m → ∞`, `q → 0`, `ℓ q → a`, `m / ℓ → α`, the first class proportions
follow the map `limitMap` (Poisson forward mutations of mean `a`, no back mutations), whose fixed
point with positive master proportion is `mainFixedPoint`. The large-deviation cost of leaving it
for the state with no individual in classes `0, …, K` gives `criticalExponent` (`ψ(a)`), and the
stationary class proportions concentrate at `0` or at the fixed point according to the side of
the critical curve `α ψ(a) = log κ`: their laws converge weakly to a Dirac mass, their stationary
means converge to the corresponding coordinate, and their stationary variances vanish.

## References

* J. Dalmau, *The Wright–Fisher model for class–dependent fitness landscapes*,
  Electron. J. Probab. 26 (2021), 1–44; preprint arXiv:1712.00279 (2017).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace WantedExt.Biology.WrightFisherClassDependent

/-- Occupancy distributions of `m` individuals among the Hamming classes `0, …, ℓ`: the ordered
partitions `(o 0, …, o ℓ)` of `m` into at most `ℓ + 1` parts. -/
abbrev Occupancy (ℓ m : ℕ) : Type := {o : Fin (ℓ + 1) → ℕ // ∑ i, o i = m}

/-- The lumped mutation matrix: the probability that the offspring of an individual in Hamming
class `b` lies in class `c`, namely `P(b - X + Y = c)` for independent `X ~ Bin(b, q/(κ-1))`
(sites reverting to the master letter) and `Y ~ Bin(ℓ - b, q)` (newly mutated sites). -/
noncomputable def lumpedMutation (κ ℓ : ℕ) (q : ℝ) (b c : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (b + 1), ∑ y ∈ Finset.range (ℓ - b + 1),
    if b - x + y = c then
      (b.choose x : ℝ) * (q / ((κ : ℝ) - 1)) ^ x * (1 - q / ((κ : ℝ) - 1)) ^ (b - x) *
        ((ℓ - b).choose y : ℝ) * q ^ y * (1 - q) ^ (ℓ - b - y)
    else 0

/-- The probability that one offspring of the population with occupancy `o` lies in class `h`:
a parent is drawn with probability proportional to fitness, and its offspring mutates. -/
noncomputable def offspringClassProb (A : ℕ → ℝ) (κ ℓ : ℕ) (q : ℝ) (o : Fin (ℓ + 1) → ℕ)
    (h : Fin (ℓ + 1)) : ℝ :=
  (∑ k, (o k : ℝ) * A k * lumpedMutation κ ℓ q k h) / ∑ k, (o k : ℝ) * A k

/-- The transition matrix of the Wright–Fisher occupancy process: given `O_n = o`, the next
occupancy `O_{n+1}` is multinomial with `m` trials and class probabilities
`offspringClassProb A κ ℓ q o`. -/
noncomputable def occupancyTransition (A : ℕ → ℝ) (κ ℓ m : ℕ) (q : ℝ)
    (o o' : Occupancy ℓ m) : ℝ :=
  (Nat.multinomial Finset.univ o'.1 : ℝ) * ∏ h, offspringClassProb A κ ℓ q o.1 h ^ o'.1 h

/-- `μ` is an invariant probability measure of the occupancy process. -/
def IsInvariantOccupancyLaw (A : ℕ → ℝ) (κ ℓ m : ℕ) (q : ℝ)
    (μ : ProbabilityMeasure (Occupancy ℓ m)) : Prop :=
  ∀ o' : Occupancy ℓ m, (μ : Measure (Occupancy ℓ m)) {o'} =
    ∑' o : Occupancy ℓ m,
      (μ : Measure (Occupancy ℓ m)) {o} * ENNReal.ofReal (occupancyTransition A κ ℓ m q o o')

/-- The first `k + 1` class proportions `(o 0, …, o k) / m` (classes beyond `ℓ` are empty). -/
noncomputable def classProportions {ℓ m : ℕ} (k : ℕ) (o : Occupancy ℓ m) : Fin (k + 1) → ℝ :=
  fun i ↦ if hi : (i : ℕ) < ℓ + 1 then (o.1 ⟨i, hi⟩ : ℝ) / m else 0

/-- The proportion `o k / m` of individuals in the Hamming class `k` (`0` for `k > ℓ`). -/
noncomputable def classProportion {ℓ m : ℕ} (k : ℕ) (o : Occupancy ℓ m) : ℝ :=
  classProportions k o (Fin.last k)

/-- `ν_k`: the image of `μ` under `o ↦ (o 0, …, o k) / m`. -/
noncomputable def classProportionLaw {ℓ m : ℕ} (μ : ProbabilityMeasure (Occupancy ℓ m))
    (k : ℕ) : ProbabilityMeasure (Fin (k + 1) → ℝ) :=
  μ.map (classProportions k)

/-- The stationary mean `E_μ[O(k) / m]` of the proportion of class `k` under the invariant law
`μ`. For the irreducible, aperiodic occupancy chain on its finite state space this equals the
long-time limit `lim_n E[O_n(k) / m]`, whatever the initial law. -/
noncomputable def stationaryMeanProportion {ℓ m : ℕ} (μ : ProbabilityMeasure (Occupancy ℓ m))
    (k : ℕ) : ℝ :=
  ∫ o, classProportion k o ∂(μ : Measure (Occupancy ℓ m))

/-- The stationary variance `Var_μ(O(k) / m)` of the proportion of class `k` under the invariant
law `μ`; it equals the long-time limit `lim_n Var(O_n(k) / m)` of the occupancy chain. -/
noncomputable def stationaryVarianceProportion {ℓ m : ℕ}
    (μ : ProbabilityMeasure (Occupancy ℓ m)) (k : ℕ) : ℝ :=
  ProbabilityTheory.variance (classProportion k) (μ : Measure (Occupancy ℓ m))

/-- The Dirac probability measure at `x`. -/
noncomputable def diracProb {E : Type*} [MeasurableSpace E] (x : E) : ProbabilityMeasure E :=
  ⟨Measure.dirac x, inferInstance⟩

/-- The mean fitness `φ(r) = 1 + ∑_{h ≤ K} r_h (A h - 1)` of the class proportions `r`. -/
noncomputable def meanFitness (A : ℕ → ℝ) (K : ℕ) (r : ℕ → ℝ) : ℝ :=
  1 + ∑ h ∈ Finset.range (K + 1), r h * (A h - 1)

/-- The limiting mean dynamics of the class proportions,
`G_i(r) = φ(r)⁻¹ ∑_{h ≤ i} r_h A(h) e^{-a} a^{i-h} / (i-h)!`. -/
noncomputable def limitMap (A : ℕ → ℝ) (K : ℕ) (a : ℝ) (r : ℕ → ℝ) (i : ℕ) : ℝ :=
  (meanFitness A K r)⁻¹ *
    ∑ h ∈ Finset.range (i + 1), r h * A h * (Real.exp (-a) * a ^ (i - h) / (i - h).factorial)

open scoped Classical in
/-- `ρ⁰`: the fixed point of `limitMap` with positive master proportion (it exists and is unique
when `A 0 * exp (-a) > 1`; junk value `0` otherwise). For the sharp peak `K = 0` its master
coordinate is `(A 0 * exp (-a) - 1) / (A 0 - 1)`. -/
noncomputable def mainFixedPoint (A : ℕ → ℝ) (K : ℕ) (a : ℝ) : ℕ → ℝ :=
  if h : ∃ ρ : ℕ → ℝ, (∀ i, limitMap A K a ρ i = ρ i) ∧ 0 < ρ 0 then h.choose else 0

/-- The set `D^K = {r ∈ ℝ^{K+1} : r ≥ 0, r_0 + ⋯ + r_K ≤ 1}`. -/
def truncatedSimplex (K : ℕ) : Set (Fin (K + 1) → ℝ) :=
  {r | (∀ i, 0 ≤ r i) ∧ ∑ i, r i ≤ 1}

/-- The relative-entropy summand `t log (t / p)`, with `0 log 0 = 0 log (0/0) = 0` and the value
`⊤` when `t ≠ 0 = p`. -/
noncomputable def entropyTerm (t p : ℝ) : EReal :=
  if t = 0 then 0 else if p = 0 then ⊤ else ((t * Real.log (t / p) : ℝ) : EReal)

/-- The multinomial rate function
`I_K(p, t) = ∑_{k ≤ K} t_k log (t_k / p_k) + (1 - |t|) log ((1 - |t|) / (1 - |p|))`. -/
noncomputable def multinomialRate (K : ℕ) (p t : Fin (K + 1) → ℝ) : EReal :=
  ∑ i, entropyTerm (t i) (p i) + entropyTerm (1 - ∑ i, t i) (1 - ∑ i, p i)

/-- The map `limitMap` restricted to the coordinates `0, …, K`. -/
noncomputable def truncatedLimitMap (A : ℕ → ℝ) (K : ℕ) (a : ℝ) (r : Fin (K + 1) → ℝ) :
    Fin (K + 1) → ℝ :=
  fun i ↦ limitMap A K a (fun h ↦ if hh : h < K + 1 then r ⟨h, hh⟩ else 0) i

/-- The one-step cost `V_1(r, t) = I_K(G(r), t)`. -/
noncomputable def oneStepCost (A : ℕ → ℝ) (K : ℕ) (a : ℝ) (r t : Fin (K + 1) → ℝ) : EReal :=
  multinomialRate K (truncatedLimitMap A K a r) t

/-- The `l`-step cost `V_l(r, t)`: the infimum of `∑ V_1(s^j, s^{j+1})` over paths
`s^0 = r, …, s^l = t` in `D^K`. -/
noncomputable def pathCost (A : ℕ → ℝ) (K : ℕ) (a : ℝ) (l : ℕ) (r t : Fin (K + 1) → ℝ) :
    EReal :=
  ⨅ (s : Fin (l + 1) → Fin (K + 1) → ℝ) (_ : s 0 = r) (_ : s (Fin.last l) = t)
    (_ : ∀ j, s j ∈ truncatedSimplex K),
    ∑ j : Fin l, oneStepCost A K a (s j.castSucc) (s j.succ)

/-- The quasipotential `V(r, t) = inf_{l ≥ 1} V_l(r, t)`. -/
noncomputable def quasipotential (A : ℕ → ℝ) (K : ℕ) (a : ℝ) (r t : Fin (K + 1) → ℝ) : EReal :=
  ⨅ l : ℕ, pathCost A K a (l + 1) r t

open MathlibExt.Biology.Dynamics.Quasispecies in
/-- `ψ(a)`: the cost `V(ρ⁰, 0)` of moving from the fixed point `ρ⁰` to the state with no
individual in classes `0, …, K` for `a < log (A 0)`, and `0` for `a ≥ log (A 0)`. The case split
is written as the error threshold `0 < masterEquilibrium (A 0) (exp (-a))` of the sharp-peak
master equilibrium `(A 0 e^{-a} - 1) / (A 0 - 1)`; for `1 < A 0` it is equivalent to
`a < log (A 0)` by `masterEquilibrium_pos_iff`. -/
noncomputable def criticalExponent (A : ℕ → ℝ) (K : ℕ) (a : ℝ) : EReal :=
  if 0 < masterEquilibrium (A 0) (Real.exp (-a)) then
    quasipotential A K a (fun i ↦ mainFixedPoint A K a i) 0
  else 0

/-- **Critical curve for the Wright–Fisher quasispecies on class-dependent landscapes**
(Dalmau 2021; Theorem 3.1 and Corollary 3.2 of arXiv:1712.00279). Let the fitness `A` be
positive, maximal exactly at the master class (`A k < A 0` for `k ≥ 1`), with `A K ≠ 1` and
`A k = 1` for `k > K`. Along any sequence of parameters `(ℓ, m, q)` with `0 < q < 1`, `ℓ → ∞`,
`m → ∞`, `q → 0`, `ℓ q → a ∈ (0, ∞)` and `m / ℓ → α ∈ (0, ∞)`, and any invariant probability
measures `μ` of the occupancy processes, for every `k`:
* if `α ψ(a) < log κ`, then `ν_k → δ_0` weakly, the stationary mean proportion
  `E_μ[O(k)/m]` tends to `0` and the stationary variance `Var_μ(O(k)/m)` tends to `0`;
* if `α ψ(a) > log κ`, then `ν_k → δ_{(ρ⁰_0, …, ρ⁰_k)}` weakly, `E_μ[O(k)/m] → ρ⁰_k` and
  `Var_μ(O(k)/m) → 0`.

Here `ψ = criticalExponent`, which vanishes off the error threshold `A 0 * exp (-a) > 1`
(`MathlibExt.Biology.Dynamics.Quasispecies.masterEquilibrium_pos_iff`). The stationary moments
are taken under `μ`; for the irreducible, aperiodic finite occupancy chain they are the
long-time limits `lim_n E[O_n(k)/m]` and `lim_n Var(O_n(k)/m)` of the page. The limiting map
includes the Poisson factor `e^{-a}` as in the published version (eq. (2.8)). Positivity of `A`
and `0 < q < 1` are the source's standing assumptions; the occupancy chain is then irreducible,
so its invariant measure is unique. -/
theorem_wanted tendsto_classProportionLaw_critical_curve
    (κ : ℕ) (hκ : 2 ≤ κ) (A : ℕ → ℝ) (K : ℕ)
    (hA_pos : ∀ k, 0 < A k) (hA_max : ∀ k, 1 ≤ k → A k < A 0)
    (hAK : A K ≠ 1) (hA_one : ∀ k, K < k → A k = 1)
    (a α : ℝ) (ha : 0 < a) (hα : 0 < α)
    (ℓ m : ℕ → ℕ) (q : ℕ → ℝ) (hℓ1 : ∀ n, 1 ≤ ℓ n) (hm1 : ∀ n, 1 ≤ m n)
    (hq : ∀ n, 0 < q n ∧ q n < 1)
    (hℓ : Tendsto ℓ atTop atTop) (hm : Tendsto m atTop atTop)
    (hq0 : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun n ↦ (ℓ n : ℝ) * q n) atTop (𝓝 a))
    (hmℓ : Tendsto (fun n ↦ (m n : ℝ) / ℓ n) atTop (𝓝 α))
    (μ : ∀ n, ProbabilityMeasure (Occupancy (ℓ n) (m n)))
    (hμ : ∀ n, IsInvariantOccupancyLaw A κ (ℓ n) (m n) (q n) (μ n)) :
    ((α : EReal) * criticalExponent A K a < (Real.log κ : EReal) →
      ∀ k : ℕ,
        Tendsto (fun n ↦ classProportionLaw (μ n) k) atTop (𝓝 (diracProb 0)) ∧
        Tendsto (fun n ↦ stationaryMeanProportion (μ n) k) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ stationaryVarianceProportion (μ n) k) atTop (𝓝 0)) ∧
    ((Real.log κ : EReal) < (α : EReal) * criticalExponent A K a →
      ∀ k : ℕ,
        Tendsto (fun n ↦ classProportionLaw (μ n) k) atTop
          (𝓝 (diracProb fun i : Fin (k + 1) ↦ mainFixedPoint A K a i)) ∧
        Tendsto (fun n ↦ stationaryMeanProportion (μ n) k) atTop
          (𝓝 (mainFixedPoint A K a k)) ∧
        Tendsto (fun n ↦ stationaryVarianceProportion (μ n) k) atTop (𝓝 0))

end WantedExt.Biology.WrightFisherClassDependent
