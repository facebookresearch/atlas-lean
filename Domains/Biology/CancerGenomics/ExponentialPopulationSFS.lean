/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Defs.Filter

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Almost-sure site frequency spectrum of an exponentially growing branching population

Gunnarsson, Leder and Zhang consider a continuous-time Galton–Watson process `(Z(t))_{t ≥ 0}`
with `Z(0) = 1`: every individual lives an `Exp(a)` time and is then replaced by `k` offspring
with probability `u_k`, where `m = ∑_k k u_k > 1` and `∑_k k³ u_k < ∞`, so the net growth rate
is `λ = a (m - 1) > 0`. Every individual accumulates neutral mutations at rate `ν > 0`, every
mutation being new (infinite sites). The site frequency spectrum `S_j(t)` is the number of
mutations carried by exactly `j` individuals alive at time `t`, `M(t)` is the number of
mutations carried by at least one, `τ_N = inf {t ≥ 0 : Z(t) ≥ N}`, `p_j(s) = P(Z(s) = j)`, `Ω_∞`
is the event of survival and `Y = lim_t e^{-λ t} Z(t)`.

This file builds the process on one probability space, as a deterministic function of
independent noise attached to the vertices of the Ulam–Harris tree of potential individuals,
and defines these random quantities. It also proves the analytic part of the source's
birth–death corollary and of its estimators. The almost-sure limit theorems themselves are
stated in `WantedExt.Biology.CancerGenomics.ExponentialPopulationSFSWanted`.

## The construction

* A potential individual is a list `c : List ℕ` of child indices read from the most recent
  birth back to the ancestor: the ancestor is `[]` and the children of `c` are `k :: c`.
* Each potential individual `c` carries noise `ω c = (U, K, V)` with `U` uniform on `[0, 1]`,
  `K ∼ u` and `V : ℕ → [0, 1]` a sequence of uniforms, independent over the coordinates and over
  all potential individuals (`noiseLaw`). It lives `-ln U / a` (`lifetime`), has `K` offspring
  (`offspring`), and its mutation number `n` (from `n = 0`) arrives at the age
  `∑_{i ≤ n} -ln V_i / ν` (`mutationAge`): these are the inverse-transform forms of `Exp(a)`
  lifetimes and of a rate-`ν` Poisson clock.
* The ancestor is born at time `0`. The individual `k :: c` is born when `c` is born and
  `k < K_c`, at the end `birthTime c + lifetime c` of the life of `c` (`IsBorn`, `birthTime`).
  An individual is alive at time `t` when `birthTime ≤ t < birthTime + lifetime` (`IsAlive`).
* A mutation of `c` that has arrived by time `t` is carried at time `t` by the individuals alive
  at time `t` that descend from `c` (`c` included), counted by `cloneSize`. So `sfs t j` adds up
  the mutation counts of the born individuals whose clone has `j` members, and
  `totalMutations t` those of the born individuals whose clone is not empty.

## Main definitions

* `noiseLaw u`, `lifetime`, `offspring`, `IsBorn`, `birthTime`, `IsAlive`: the construction.
* `popSize`, `Survives`, `cloneSize`, `mutationCount`, `sfs`, `totalMutations`, `hittingTime`:
  `Z(t)`, `Ω_∞`, clone sizes, mutation counts, `S_j(t)`, `M(t)` and `τ_N`.
* `offspringMean`, `growthRate`, `martingaleLimit`, `sizeProb`: `m`, `λ`, `Y` and `p_j(s)`.
* `sfsConstant`, `burdenConstant`: the constants `∫_0^∞ e^{-λ s} p_j(s) ds` and
  `∫_0^∞ e^{-λ s} (1 - p_0(s)) ds` of the limits.
* `bdSfsConstant`, `bdBurdenConstant`, `singletonFraction`, `extinctionEstimate`: the explicit
  birth–death constants, the singleton proportion `φ₁` and the estimator `p̂ = φ₁⁻¹`.

## Main results

* `hasSum_bdSfsConstant`: for `0 ≤ p < 1` and `j ≥ 1`,
  `∫_0^1 (1 - y) y^{j-1} / (1 - p y) dy = ∑_{k ≥ 0} p^k / ((j + k)(j + k + 1))`.
* `sfsConstant_kendall`, `burdenConstant_kendall`: for Kendall's birth–death law with birth
  rate `b` and death rate `d`, `0 ≤ d < b`, and `p = d / b`, `q = 1 - p`, `λ = b - d`,
  `∫_0^∞ e^{-λ s} p_j(s) ds = (q / λ) ∫_0^1 (1 - y) y^{j-1} / (1 - p y) dy` for `j ≥ 1` and
  `∫_0^∞ e^{-λ s} (1 - p_0(s)) ds = ψ(p) / λ` with `ψ(0) = 1`, `ψ(p) = -q ln q / p`.
* `bdSfsConstant_zero`, `bdBurdenConstant_zero`: the pure-birth (Yule) values `1 / (j (j + 1))`
  and `1`.
* `singletonFraction_eq`, `strictAntiOn_singletonFraction`, `singletonFraction_mem_Ioc`: the
  ratio of the constants of the singleton and total limits is `φ₁(p)`, strictly decreasing on
  `[0, 1]` and with values in `(0, 1/2]` on `[0, 1)`.
* `extinctionEstimate_singletonFraction`, `tendsto_extinctionEstimate`,
  `tendsto_rateEstimate`: `p̂` inverts `φ₁`, and observed proportions and burdens converging to
  the birth–death limits make `p̂` converge to `p` and the burden divided by `ψ(p̂)` converge to
  the limit's factor (`ν / λ` at a fixed size).

## Conventions

The definitions are total. With `ln 0 = 0` a coordinate `U = 0` gives lifetime `0`. The counts
use `Set.ncard` and `finsum`, which are `0` on infinite sets. `hittingTime` uses `sInf ∅ = 0`
where the source uses `inf ∅ = ∞`, and `martingaleLimit` is Lean's `limUnder`, an unspecified
value when there is no limit. Statements about the process assume `a > 0` and `ν > 0`.

## References

* E. B. Gunnarsson, K. Leder and X. Zhang, *Limit theorems for the site frequency spectrum of
  neutral mutations in an exponentially growing population*, Stochastic Processes and their
  Applications 182 (2025), 104565, <https://doi.org/10.1016/j.spa.2025.104565>;
  arXiv:2307.03346: Section 2, Theorem 1, Propositions 1–2, Corollary 1, Section 5 and
  Sections 6.8, 6.10, 6.11.
* D. G. Kendall, *On the generalized "birth-and-death" process*, Ann. Math. Statist. 19 (1948),
  1–15.
-/

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped unitInterval Interval
open MathlibExt.Probability.LinearBirthDeath

namespace Domains.Biology.CancerGenomics.ExponentialPopulationSFS

/-! ### The noise and the tree of potential individuals -/

/-- **A potential individual.** A list `c : List ℕ` of child indices read from the most recent
birth back to the ancestor: the ancestor is `[]` and the children of `c` are `k :: c`. -/
abbrev Individual := List ℕ

/-- **The noise of one potential individual.** A triple `(U, K, V)` of a lifetime coordinate
`U ∈ [0, 1]`, an offspring number `K : ℕ` and mutation coordinates `V : ℕ → [0, 1]`. -/
abbrev IndividualNoise := I × ℕ × (ℕ → I)

/-- **The noise of the tree.** A noise triple for every potential individual. -/
abbrev Noise := Individual → IndividualNoise

/-- **The law of one individual's noise.** For an offspring law `u`, the product of the uniform
law on `[0, 1]` (for `U`), of `u` (for `K`) and of the product over `ℕ` of uniform laws on
`[0, 1]` (for `V`). -/
noncomputable def individualLaw (u : PMF ℕ) : Measure IndividualNoise :=
  (volume : Measure I).prod
    (u.toMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)))

instance (u : PMF ℕ) : IsProbabilityMeasure (individualLaw u) := by
  unfold individualLaw
  infer_instance

/-- **The law of the noise.** The product of copies of `individualLaw u` over all potential
individuals. -/
noncomputable def noiseLaw (u : PMF ℕ) : Measure Noise :=
  Measure.infinitePi fun _ : Individual ↦ individualLaw u

instance (u : PMF ℕ) : IsProbabilityMeasure (noiseLaw u) := by
  unfold noiseLaw
  infer_instance

/-- **The lifetime of a potential individual.** `-ln U / a` for the lifetime coordinate `U` of
the noise of `c`; with `ln 0 = 0`, the coordinate `U = 0` gives `0`. -/
noncomputable def lifetime (a : ℝ) (ω : Noise) (c : Individual) : ℝ :=
  -Real.log ((ω c).1 : ℝ) / a

/-- **The offspring number of a potential individual.** The coordinate `K` of the noise of
`c`. -/
def offspring (ω : Noise) (c : Individual) : ℕ :=
  (ω c).2.1

/-- **Born individuals.** The ancestor `[]` is born, and `k :: c` is born when `c` is born and
`k < offspring ω c`. -/
def IsBorn (ω : Noise) : Individual → Prop
  | [] => True
  | k :: c => IsBorn ω c ∧ k < offspring ω c

/-- **The birth time of a potential individual.** `0` for the ancestor, and
`birthTime c + lifetime c` for `k :: c`. -/
noncomputable def birthTime (a : ℝ) (ω : Noise) : Individual → ℝ
  | [] => 0
  | _ :: c => birthTime a ω c + lifetime a ω c

/-- **Living individuals.** `c` is alive at time `t` when it is born and
`birthTime c ≤ t < birthTime c + lifetime c`. -/
def IsAlive (a : ℝ) (ω : Noise) (t : ℝ) (c : Individual) : Prop :=
  IsBorn ω c ∧ birthTime a ω c ≤ t ∧ t < birthTime a ω c + lifetime a ω c

/-- **The population size.** `Z(t)`, the number of individuals alive at time `t`
(`Set.ncard`, `0` for an infinite set). -/
noncomputable def popSize (a : ℝ) (ω : Noise) (t : ℝ) : ℕ :=
  {c | IsAlive a ω t c}.ncard

/-- **Survival.** The event `Ω_∞`: for every `t > 0` some individual is alive at time `t`. -/
def Survives (a : ℝ) (ω : Noise) : Prop :=
  ∀ t, 0 < t → ∃ c, IsAlive a ω t c

/-- **The clone of a potential individual.** The number of individuals `e` alive at time `t`
with `c` a suffix of `e`, that is, descending from `c` or equal to it (`Set.ncard`, `0` for an
infinite set). -/
noncomputable def cloneSize (a : ℝ) (ω : Noise) (t : ℝ) (c : Individual) : ℕ :=
  {e | IsAlive a ω t e ∧ c <:+ e}.ncard

/-- **The age at a mutation.** `∑_{i ≤ n} -ln V_i / ν` for the mutation coordinates `V` of the
noise of `c`: the age of `c` at its mutation number `n`, counted from `n = 0`. -/
noncomputable def mutationAge (ν : ℝ) (ω : Noise) (c : Individual) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), -Real.log ((ω c).2.2 i : ℝ) / ν

/-- **The mutations of a potential individual by time `t`.** The number of `n : ℕ` with
`mutationAge n < lifetime c` and `birthTime c + mutationAge n ≤ t` (`Set.ncard`, `0` for an
infinite set). -/
noncomputable def mutationCount (a ν : ℝ) (ω : Noise) (t : ℝ) (c : Individual) : ℕ :=
  {n : ℕ | mutationAge ν ω c n < lifetime a ω c ∧ birthTime a ω c + mutationAge ν ω c n ≤ t}.ncard

/-- **The site frequency spectrum.** `S_j(t)`, the sum of `mutationCount t c` over the born `c`
with `cloneSize t c = j` (`finsum`, `0` for an infinite support). For `j = 0` it counts the
mutations without a carrier alive at time `t`. -/
noncomputable def sfs (a ν : ℝ) (ω : Noise) (t : ℝ) (j : ℕ) : ℕ :=
  ∑ᶠ (c : Individual) (_ : IsBorn ω c ∧ cloneSize a ω t c = j), mutationCount a ν ω t c

/-- **The total number of mutations.** `M(t)`, the sum of `mutationCount t c` over the born `c`
with `0 < cloneSize t c` (`finsum`, `0` for an infinite support). -/
noncomputable def totalMutations (a ν : ℝ) (ω : Noise) (t : ℝ) : ℕ :=
  ∑ᶠ (c : Individual) (_ : IsBorn ω c ∧ 0 < cloneSize a ω t c), mutationCount a ν ω t c

/-- **The hitting time of a size.** `τ_N = sInf {t | 0 ≤ t ∧ N ≤ popSize t}`; for an empty set
this is Lean's `sInf ∅ = 0`. -/
noncomputable def hittingTime (a : ℝ) (ω : Noise) (N : ℕ) : ℝ :=
  sInf {t | 0 ≤ t ∧ N ≤ popSize a ω t}

/-! ### The growth rate, the martingale limit and the constants of the limits -/

/-- **The offspring mean.** `m = ∑_k k u_k` as a real `tsum` (`0` if not summable). -/
noncomputable def offspringMean (u : PMF ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * (u k).toReal

/-- **The net growth rate.** `λ = a (m - 1)` with `m = offspringMean u`. -/
noncomputable def growthRate (a : ℝ) (u : PMF ℕ) : ℝ :=
  a * (offspringMean u - 1)

/-- **The martingale limit.** `Y = limUnder atTop (t ↦ e^{-λ t} Z(t))` with
`λ = growthRate a u`; Lean's `limUnder` is an unspecified value when there is no limit. -/
noncomputable def martingaleLimit (a : ℝ) (u : PMF ℕ) (ω : Noise) : ℝ :=
  limUnder atTop fun t : ℝ ↦ exp (-(growthRate a u * t)) * popSize a ω t

/-- **The size law.** `p_j(s) = P(Z(s) = j)` under `noiseLaw u` (`Measure.real`). -/
noncomputable def sizeProb (a : ℝ) (u : PMF ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  (noiseLaw u).real {ω | popSize a ω s = j}

/-- **The spectrum constant.** For a rate `r` and a family `P s j`,
`∫_{(0, ∞)} e^{-r s} P s j ds` (Bochner integral, `0` if not integrable). -/
noncomputable def sfsConstant (r : ℝ) (P : ℝ → ℕ → ℝ) (j : ℕ) : ℝ :=
  ∫ s in Ioi 0, exp (-(r * s)) * P s j

/-- **The burden constant.** For a rate `r` and a family `P s j`,
`∫_{(0, ∞)} e^{-r s} (1 - P s 0) ds` (Bochner integral, `0` if not integrable). -/
noncomputable def burdenConstant (r : ℝ) (P : ℝ → ℕ → ℝ) : ℝ :=
  ∫ s in Ioi 0, exp (-(r * s)) * (1 - P s 0)

/-- **The birth–death spectrum series.** `∑_{k ≥ 0} p^k / ((j + k)(j + k + 1))` as a real
`tsum` (`0` if not summable). -/
noncomputable def bdSfsConstant (p : ℝ) (j : ℕ) : ℝ :=
  ∑' k : ℕ, p ^ k / ((j + k) * (j + k + 1))

/-- **The birth–death burden factor.** `ψ(0) = 1` and `ψ(p) = -(1 - p) ln(1 - p) / p` for
`p ≠ 0`. -/
noncomputable def bdBurdenConstant (p : ℝ) : ℝ :=
  if p = 0 then 1 else -((1 - p) * Real.log (1 - p)) / p

/-- **The singleton proportion function.** `φ₁(0) = 1/2` and
`φ₁(p) = -(p + (1 - p) ln(1 - p)) / (p ln(1 - p))` for `p ≠ 0`; at `p = 1`, `ln 0 = 0` and
`x / 0 = 0` give the value `0`. -/
noncomputable def singletonFraction (p : ℝ) : ℝ :=
  if p = 0 then 1 / 2 else -(p + (1 - p) * Real.log (1 - p)) / (p * Real.log (1 - p))

/-- **The extinction-probability estimate.** `p̂(x) = sSup {r ∈ [0, 1] | x ≤ φ₁(r)}` with
`φ₁ = singletonFraction`; Lean's `sSup ∅ = 0` gives `0` when no `r` qualifies. -/
noncomputable def extinctionEstimate (x : ℝ) : ℝ :=
  sSup {r ∈ Icc (0 : ℝ) 1 | x ≤ singletonFraction r}

/-! ### The birth–death constants -/

/-- **The birth–death spectrum integral as a series.** For `0 ≤ p < 1` and `j ≥ 1`,
`∑_{k ≥ 0} p^k / ((j + k)(j + k + 1)) = ∫_0^1 (1 - y) y^{j-1} / (1 - p y) dy`, by expanding
`(1 - p y)⁻¹` as a geometric series.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Corollary 1, Eq. (13), and Section 6.8. -/
theorem hasSum_bdSfsConstant {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {j : ℕ} (hj : 1 ≤ j) :
    HasSum (fun k : ℕ ↦ p ^ k / ((j + k) * (j + k + 1)))
      (∫ y in (0 : ℝ)..1, (1 - y) * y ^ (j - 1) / (1 - p * y)) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmem : ∀ y ∈ Ι (0 : ℝ) 1, 0 ≤ y ∧ y ≤ 1 := fun y hy ↦ by
    rw [uIoc_of_le zero_le_one] at hy
    exact ⟨hy.1.le, hy.2⟩
  have hF : ∀ (k : ℕ) (y : ℝ), 0 ≤ y → y ≤ 1 → 0 ≤ (1 - y) * y ^ n * (p * y) ^ k :=
    fun k y h0 h1 ↦ mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (pow_nonneg h0 n))
      (pow_nonneg (mul_nonneg hp0 h0) k)
  have hsum : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      HasSum (fun k : ℕ ↦ (1 - y) * y ^ n * (p * y) ^ k) ((1 - y) * y ^ n / (1 - p * y)) := by
    intro y h0 h1
    have hpy : p * y < 1 := by nlinarith
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (mul_nonneg hp0 h0) hpy).mul_left ((1 - y) * y ^ n)
  have hcont : ContinuousOn (fun y : ℝ ↦ (1 - y) * y ^ n / (1 - p * y)) (uIcc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    exact (by nlinarith [hy.1, hy.2] : 0 < 1 - p * y).ne'
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun (k : ℕ) (y : ℝ) ↦ (1 - y) * y ^ n * (p * y) ^ k)
    (f := fun y ↦ (1 - y) * y ^ n / (1 - p * y))
    (fun k y ↦ (1 - y) * y ^ n * (p * y) ^ k)
    (fun k ↦ (by fun_prop : Continuous fun y : ℝ ↦
      (1 - y) * y ^ n * (p * y) ^ k).aestronglyMeasurable)
    (fun k ↦ Eventually.of_forall fun y hy ↦ by
      rw [Real.norm_of_nonneg (hF k y (hmem y hy).1 (hmem y hy).2)])
    (Eventually.of_forall fun y hy ↦ (hsum y (hmem y hy).1 (hmem y hy).2).summable)
    (IntervalIntegrable.congr (fun y hy ↦
      ((hsum y (hmem y hy).1 (hmem y hy).2).tsum_eq).symm) hcont.intervalIntegrable)
    (Eventually.of_forall fun y hy ↦ hsum y (hmem y hy).1 (hmem y hy).2)
  convert key using 1
  funext k
  have e : ∀ y : ℝ, (1 - y) * y ^ n * (p * y) ^ k = p ^ k * (y ^ (n + k) - y ^ (n + k + 1)) :=
    fun y ↦ by ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((continuous_pow _).intervalIntegrable _ _) ((continuous_pow _).intervalIntegrable _ _),
    integral_pow, integral_pow]
  norm_num
  field_simp
  ring

/-- `(1 - y) y^n / (1 - p y)`, the integrand of the birth–death spectrum constant. -/
private noncomputable def kernel (p : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (1 - y) * y ^ n / (1 - p * y)

/-- A primitive of `kernel p n`. -/
private noncomputable def kernelPrimitive (p : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..y, kernel p n x

/-- Kendall's geometric ratio `b (E - 1) / (b E - d)`, `E = e^{(b-d) s}`. -/
private noncomputable def geom (b d s : ℝ) : ℝ :=
  b * (exp ((b - d) * s) - 1) / (b * exp ((b - d) * s) - d)

private lemma hasDerivAt_exp_neg_mul (r s : ℝ) :
    HasDerivAt (fun s ↦ exp (-(r * s))) (-(r * exp (-(r * s)))) s := by
  have h := ((hasDerivAt_id' s).const_mul (-r)).exp
  simp only [neg_mul, mul_one] at h
  convert h using 1
  ring

private lemma hasDerivAt_geom {b d s : ℝ} (hD : b * exp ((b - d) * s) - d ≠ 0) :
    HasDerivAt (geom b d)
      (b * (b - d) ^ 2 * exp ((b - d) * s) / (b * exp ((b - d) * s) - d) ^ 2) s := by
  have hE : HasDerivAt (fun s ↦ exp ((b - d) * s)) (exp ((b - d) * s) * ((b - d) * 1)) s :=
    ((hasDerivAt_id' s).const_mul (b - d)).exp
  have key := ((hE.sub_const 1).const_mul b).div ((hE.const_mul b).sub_const d) hD
  convert key using 1 <;> first
    | (funext x; simp only [geom, Pi.div_apply])
    | (field_simp; ring)

private lemma hasDerivAt_kernelPrimitive {p : ℝ} (hp0 : 0 ≤ p) (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : p * y < 1) : HasDerivAt (kernelPrimitive p n) (kernel p n y) y := by
  have hopen : IsOpen {y : ℝ | p * y < 1} := isOpen_lt (by fun_prop) continuous_const
  have hgc : ContinuousOn (kernel p n) {y : ℝ | p * y < 1} := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    exact (sub_pos.2 (show p * x < 1 from hx)).ne'
  have hsub : uIcc 0 y ⊆ {y : ℝ | p * y < 1} := by
    intro x hx
    rw [uIcc_of_le hy0] at hx
    change p * x < 1
    nlinarith [hx.1, hx.2]
  exact intervalIntegral.integral_hasDerivAt_right (hgc.mono hsub).intervalIntegrable
    (hgc.stronglyMeasurableAtFilter hopen y hy1) (hgc.continuousAt (hopen.mem_nhds hy1))

/-- **Kendall's law gives the birth–death spectrum constant.** For a linear birth–death process
with birth rate `b` and death rate `d`, `0 ≤ d < b`, Kendall's law `p_j(s) = prob b d s j`, net
growth rate `λ = b - d`, extinction probability `p = d / b`, `q = 1 - p`, and every `j ≥ 1`,
`∫_0^∞ e^{-λ s} p_j(s) ds = (q / λ) ∫_0^1 (1 - y) y^{j-1} / (1 - p y) dy`, by the change of
variables `y = (e^{λ s} - 1) / (e^{λ s} - p)`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Section 6.8, Eqs. (65)–(66); D. G. Kendall, Ann. Math. Statist. 19 (1948). -/
theorem sfsConstant_kendall {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) {j : ℕ} (hj : 1 ≤ j) :
    sfsConstant (b - d) (prob b d) j =
      (1 - d / b) / (b - d) * ∫ y in (0 : ℝ)..1, (1 - y) * y ^ (j - 1) / (1 - d / b * y) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hb : 0 < b := hd.trans_lt hdb
  have hr : 0 < b - d := sub_pos.2 hdb
  have hbd : b ≠ d := hdb.ne'
  have hp0 : 0 ≤ d / b := div_nonneg hd hb.le
  have hp1 : d / b < 1 := (div_lt_one hb).2 hdb
  have hE1 : ∀ s : ℝ, 0 ≤ s → 1 ≤ exp ((b - d) * s) := fun s hs ↦ one_le_exp (by positivity)
  have hD : ∀ s : ℝ, 0 ≤ s → 0 < b * exp ((b - d) * s) - d := fun s hs ↦ by
    nlinarith [hE1 s hs]
  have hg0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ geom b d s := fun s hs ↦
    div_nonneg (mul_nonneg hb.le (by linarith [hE1 s hs])) (hD s hs).le
  have hg1 : ∀ s : ℝ, 0 ≤ s → geom b d s < 1 := fun s hs ↦
    (div_lt_one (hD s hs)).2 (by linarith)
  have hpg : ∀ s : ℝ, 0 ≤ s → d / b * geom b d s < 1 := fun s hs ↦ by
    nlinarith [hg0 s hs, hg1 s hs]
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun s ↦ 1 / b * kernelPrimitive (d / b) n (geom b d s))
      (exp (-((b - d) * s)) * prob b d s (n + 1)) s := by
    intro s hs
    refine (((hasDerivAt_kernelPrimitive hp0 n (hg0 s hs) (hpg s hs)).comp s
      (hasDerivAt_geom (hD s hs).ne')).const_mul (1 / b)).congr_deriv ?_
    have hEpos := exp_pos ((b - d) * s)
    have hDs := hD s hs
    simp only [kernel, geom, prob, extinctionProb, geomRatio, hbd, ↓reduceIte, exp_neg]
    set E := exp ((b - d) * s)
    generalize (b * (E - 1) / (b * E - d)) ^ n = P
    have h1 : 1 - d / b * (b * (E - 1) / (b * E - d)) = (b - d) * E / (b * E - d) := by
      field_simp
      ring
    rw [h1]
    field_simp
    ring
  have hlim : Tendsto (fun s ↦ 1 / b * kernelPrimitive (d / b) n (geom b d s)) atTop
      (𝓝 (1 / b * kernelPrimitive (d / b) n 1)) := by
    have hx : Tendsto (fun s ↦ exp (-((b - d) * s))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
    have h := ((tendsto_const_nhds (x := b)).sub (hx.const_mul b)).div
      ((tendsto_const_nhds (x := b)).sub (hx.const_mul d)) (by simpa using hb.ne')
    rw [mul_zero, mul_zero, sub_zero, div_self hb.ne'] at h
    have hgeom : Tendsto (geom b d) atTop (𝓝 1) := by
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with s hs
      have hEpos := exp_pos ((b - d) * s)
      have hDs := (hD s hs).ne'
      rw [Pi.div_apply]
      simp only [geom, exp_neg]
      field_simp
    exact (((hasDerivAt_kernelPrimitive hp0 n zero_le_one (by linarith)).continuousAt.tendsto.comp
      hgeom).const_mul (1 / b))
  rw [sfsConstant, integral_Ioi_of_hasDerivAt_of_nonneg
    (hderiv 0 le_rfl).continuousAt.continuousWithinAt (fun s hs ↦ hderiv s (le_of_lt hs))
    (fun s hs ↦ mul_nonneg (exp_pos _).le (prob_nonneg hb.le hd (le_of_lt hs) _)) hlim]
  have hq : (1 - d / b) / (b - d) = 1 / b := by
    field_simp
  have hgeom0 : geom b d 0 = 0 := by simp [geom]
  rw [hgeom0, hq]
  simp [kernelPrimitive, kernel]

/-- **Kendall's law gives the birth–death burden constant.** For a linear birth–death process
with birth rate `b` and death rate `d`, `0 ≤ d < b`, Kendall's law `p_j(s) = prob b d s j` and
net growth rate `λ = b - d`, with `p = d / b`, `q = 1 - p` and
`ψ(p) = bdBurdenConstant p` (`ψ(0) = 1`, `ψ(p) = -q ln q / p` for `p > 0`),
`∫_0^∞ e^{-λ s} (1 - p_0(s)) ds = ψ(p) / λ`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Section 6.8, Eq. (67); D. G. Kendall, Ann. Math. Statist. 19 (1948). -/
theorem burdenConstant_kendall {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) :
    burdenConstant (b - d) (prob b d) = bdBurdenConstant (d / b) / (b - d) := by
  have hb : 0 < b := hd.trans_lt hdb
  have hr : 0 < b - d := sub_pos.2 hdb
  have hbd : b ≠ d := hdb.ne'
  have hx : Tendsto (fun s ↦ exp (-((b - d) * s))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
  rcases hd.eq_or_lt with rfl | hd0
  · have hprob : ∀ s, prob b 0 s 0 = 0 := fun s ↦ by simp [prob, extinctionProb, hb.ne']
    simp only [burdenConstant, hprob, sub_zero, mul_one, bdBurdenConstant, zero_div, ↓reduceIte]
    have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ -exp (-(b * s)) / b)
        (exp (-(b * s))) s := fun s _ ↦ by
      convert (hasDerivAt_exp_neg_mul b s).neg.div_const b using 1
      field_simp
    have hlim : Tendsto (fun s ↦ -exp (-(b * s)) / b) atTop (𝓝 0) := by
      simpa using (hx.neg.div_const b)
    rw [integral_Ioi_of_hasDerivAt_of_nonneg
      (by fun_prop : Continuous fun s : ℝ ↦ -exp (-(b * s)) / b).continuousWithinAt hderiv
      (fun s _ ↦ (exp_pos _).le) hlim]
    simp only [mul_zero, neg_zero, exp_zero]
    ring
  · have hpos : ∀ s : ℝ, 0 ≤ s → 0 < b - d * exp (-((b - d) * s)) := fun s hs ↦ by
      have : exp (-((b - d) * s)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
      nlinarith
    have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun s ↦ log (b - d * exp (-((b - d) * s))) / d)
        (exp (-((b - d) * s)) * (1 - prob b d s 0)) s := by
      intro s hs
      have h2 := ((((hasDerivAt_exp_neg_mul (b - d) s).const_mul d).const_sub b).log
        (hpos s hs).ne').div_const d
      refine h2.congr_deriv ?_
      have hEpos := exp_pos ((b - d) * s)
      have hDs := (hpos s hs).ne'
      have hD' : b * exp ((b - d) * s) - d ≠ 0 := by
        have := hpos s hs
        rw [exp_neg] at this hDs
        intro h
        apply hDs
        field_simp
        linarith
      simp only [prob, extinctionProb, hbd, ↓reduceIte, exp_neg] at hDs ⊢
      field_simp
      ring
    have hlim : Tendsto (fun s ↦ log (b - d * exp (-((b - d) * s))) / d) atTop
        (𝓝 (log b / d)) := by
      have h0 : Tendsto (fun s ↦ b - d * exp (-((b - d) * s))) atTop (𝓝 b) := by
        simpa using (tendsto_const_nhds (x := b)).sub (hx.const_mul d)
      exact ((continuousAt_log hb.ne').tendsto.comp h0).div_const d
    rw [burdenConstant, integral_Ioi_of_hasDerivAt_of_nonneg
      (hderiv 0 le_rfl).continuousAt.continuousWithinAt (fun s hs ↦ hderiv s (le_of_lt hs))
      (fun s hs ↦ mul_nonneg (exp_pos _).le (sub_nonneg.2 ?_)) hlim]
    · rw [bdBurdenConstant]
      simp only [div_ne_zero hd0.ne' hb.ne', ↓reduceIte]
      rw [show 1 - d / b = (b - d) / b by field_simp, log_div hr.ne' hb.ne']
      simp only [mul_zero, neg_zero, exp_zero, mul_one]
      field_simp
      ring
    · exact le_hasSum (hasSum_prob hb.le hd (le_of_lt hs)) 0
        fun k _ ↦ prob_nonneg hb.le hd (le_of_lt hs) k

/-- **The pure-birth spectrum constant.** For `p = 0` (the Yule process) the birth–death series
is `∑_k 0^k / ((j + k)(j + k + 1)) = 1 / (j (j + 1))`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Corollary 1, Eq. (15). -/
theorem bdSfsConstant_zero (j : ℕ) : bdSfsConstant 0 j = 1 / ((j : ℝ) * (j + 1)) := by
  rw [bdSfsConstant, tsum_eq_single 0 (fun k hk ↦ by simp [hk])]
  simp

/-- **The pure-birth burden factor.** `ψ(0) = 1`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Corollary 1, Eqs. (16)–(17). -/
theorem bdBurdenConstant_zero : bdBurdenConstant 0 = 1 := by
  simp [bdBurdenConstant]

/-- **The singleton series in closed form.** For `0 < p < 1`,
`∑_{k ≥ 0} p^k / ((1 + k)(2 + k)) = ((1 - p) ln(1 - p) + p) / p²`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Section 6.11. -/
theorem bdSfsConstant_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    bdSfsConstant p 1 = ((1 - p) * Real.log (1 - p) + p) / p ^ 2 := by
  have hp : p ≠ 0 := hp0.ne'
  have habs : |p| < 1 := by rw [abs_of_pos hp0]; exact hp1
  have h1 := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have h2 : HasSum (fun n : ℕ ↦ p ^ (n + 2) / ((n : ℝ) + 2)) (-Real.log (1 - p) - p) := by
    have := (hasSum_nat_add_iff' 1).2 h1
    convert this using 1
    · funext n
      push_cast
      ring_nf
    · simp
  have h3 := (h1.mul_left (1 / p)).sub (h2.mul_left (1 / p ^ 2))
  have h4 : HasSum (fun k : ℕ ↦ p ^ k / ((((1 : ℕ) : ℝ) + k) * (((1 : ℕ) : ℝ) + k + 1)))
      (((1 - p) * Real.log (1 - p) + p) / p ^ 2) := by
    convert h3 using 1
    · funext k
      push_cast
      field_simp
      ring
    · field_simp
      ring
  rw [bdSfsConstant]
  exact h4.tsum_eq

/-- **The long-run singleton proportion is `φ₁(p)`.** For `0 ≤ p < 1`, with `q = 1 - p` and
`ψ = bdBurdenConstant`, the ratio `q · bdSfsConstant p 1 / ψ(p)` of the constants that the
source's Corollary 1 attaches to `S_1` and to `M` is `φ₁(p)`: `1/2` for `p = 0` and
`-(p + q ln q) / (p ln q)` for `0 < p < 1`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Section 5, Eq. (36), and Section 6.11. -/
theorem singletonFraction_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (1 - p) * bdSfsConstant p 1 / bdBurdenConstant p = singletonFraction p := by
  rcases hp0.eq_or_lt with rfl | hp0'
  · rw [bdSfsConstant_zero, bdBurdenConstant_zero]
    simp [singletonFraction]
    norm_num
  · have hq : 0 < 1 - p := by linarith
    have hL : Real.log (1 - p) < 0 := log_neg hq (by linarith)
    have hp : p ≠ 0 := hp0'.ne'
    have hL' := hL.ne
    have hq' := hq.ne'
    rw [bdSfsConstant_one hp0' hp1, bdBurdenConstant, singletonFraction]
    simp only [hp, ↓reduceIte]
    field_simp
    ring

/-! ### The singleton proportion function -/

private lemma singletonFraction_eq_of_mem {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    singletonFraction p = 1 - p⁻¹ - (Real.log (1 - p))⁻¹ := by
  have hq : 0 < 1 - p := by linarith [hp.2]
  have hL : Real.log (1 - p) ≠ 0 := (log_neg hq (by linarith [hp.1])).ne
  have h0 := hp.1.ne'
  rw [singletonFraction]
  simp only [h0, ↓reduceIte]
  field_simp
  ring

private lemma sq_log_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * Real.log (1 - p) ^ 2 < p ^ 2 := by
  have hq : 0 < 1 - p := by linarith
  have hL : Real.log (1 - p) < 0 := log_neg hq (by linarith)
  set L := Real.log (1 - p) with hLdef
  set s := -L / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hexpL : exp L = 1 - p := exp_log hq
  have h1 : exp s * exp (-s) = 1 := by rw [← exp_add]; simp
  have h2 : exp (-s) * exp (-s) = 1 - p := by
    rw [← exp_add, ← hexpL]
    congr 1
    rw [hs]
    ring
  have hsinh : s < sinh s := self_lt_sinh_iff.2 hs0
  rw [sinh_eq] at hsinh
  have h3 : 2 * s * exp (-s) < p := by
    have := mul_lt_mul_of_pos_right (by linarith : 2 * s < exp s - exp (-s)) (exp_pos (-s))
    nlinarith [h1, h2]
  have h4 : 0 ≤ 2 * s * exp (-s) := by positivity
  have h5 : (2 * s * exp (-s)) ^ 2 = (1 - p) * L ^ 2 := by
    rw [mul_pow, mul_pow, sq (exp (-s)), h2, hs]
    ring
  nlinarith [h3, h4, h5]

private lemma strictAntiOn_Ioo : StrictAntiOn singletonFraction (Ioo 0 1) := by
  have hd : ∀ p ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun p : ℝ ↦ 1 - p⁻¹ - (Real.log (1 - p))⁻¹)
      ((p ^ 2)⁻¹ - ((1 - p) * Real.log (1 - p) ^ 2)⁻¹) p := by
    intro p hp
    have hq : 0 < 1 - p := by linarith [hp.2]
    have hL : Real.log (1 - p) ≠ 0 := (log_neg hq (by linarith [hp.1])).ne
    have h1 := ((hasDerivAt_id' p).const_sub 1).log hq.ne'
    have h2 := ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_inv hp.1.ne')).sub (h1.inv hL)
    convert h2 using 1
    have := hp.1.ne'
    field_simp
    ring
  have hf : StrictAntiOn (fun p : ℝ ↦ 1 - p⁻¹ - (Real.log (1 - p))⁻¹) (Ioo 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (fun p hp ↦ (hd p hp).continuousAt.continuousWithinAt) fun p hp ↦ ?_
    rw [interior_Ioo] at hp
    have hq : 0 < 1 - p := by linarith [hp.2]
    have hL : Real.log (1 - p) < 0 := log_neg hq (by linarith [hp.1])
    rw [(hd p hp).deriv, sub_neg, inv_lt_inv₀ (pow_pos hp.1 2)
      (mul_pos hq (by nlinarith))]
    exact sq_log_lt hp.1 hp.2
  intro x hx y hy hxy
  rw [singletonFraction_eq_of_mem hx, singletonFraction_eq_of_mem hy]
  exact hf hx hy hxy

private lemma hasDerivAt_aux {x : ℝ} (hx1 : x < 1) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 - x) + 2 * x * (2 - x)⁻¹)
      (-1 / (1 - x) + (2 * (2 - x)⁻¹ + 2 * x * (-(-1) / (2 - x) ^ 2))) x := by
  have h1 := ((hasDerivAt_id' x).const_sub 1).log (by linarith)
  have h2 := (((hasDerivAt_id' x).const_mul 2).fun_mul
    (((hasDerivAt_id' x).const_sub 2).inv (by linarith)))
  convert h1.add h2 using 1
  simp only [Pi.inv_apply]
  ring

private lemma log_mul_two_sub_add_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.log (1 - p) * (2 - p) + 2 * p < 0 := by
  have hanti : StrictAntiOn (fun x : ℝ ↦ Real.log (1 - x) + 2 * x * (2 - x)⁻¹) (Ico 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1)
      (fun x hx ↦ (hasDerivAt_aux hx.2).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ico] at hx
    rw [(hasDerivAt_aux hx.2).deriv]
    have h1 : 0 < 1 - x := by linarith [hx.2]
    have h2 : 0 < 2 - x := by linarith [hx.2]
    have : -1 / (1 - x) + (2 * (2 - x)⁻¹ + 2 * x * (-(-1) / (2 - x) ^ 2)) =
        -(x ^ 2) / ((1 - x) * (2 - x) ^ 2) := by
      field_simp
      ring
    rw [this]
    exact div_neg_of_neg_of_pos (by nlinarith [hx.1]) (by positivity)
  have h := hanti ⟨le_rfl, zero_lt_one⟩ ⟨hp0.le, hp1⟩ hp0
  simp only [sub_zero, log_one, mul_zero, zero_mul, add_zero] at h
  have h2 : 0 < 2 - p := by linarith
  have : (Real.log (1 - p) + 2 * p * (2 - p)⁻¹) * (2 - p) = Real.log (1 - p) * (2 - p) + 2 * p := by
    field_simp
  nlinarith [mul_neg_of_neg_of_pos h h2]

private lemma singletonFraction_lt_half {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    singletonFraction p < 1 / 2 := by
  have hq : 0 < 1 - p := by linarith
  have hL : Real.log (1 - p) < 0 := log_neg hq (by linarith)
  have key := log_mul_two_sub_add_lt hp0 hp1
  rw [singletonFraction]
  simp only [hp0.ne', ↓reduceIte]
  rw [div_lt_iff_of_neg (mul_neg_of_pos_of_neg hp0 hL)]
  nlinarith

private lemma singletonFraction_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < singletonFraction p := by
  have hq : 0 < 1 - p := by linarith
  have hL : Real.log (1 - p) < 0 := log_neg hq (by linarith)
  have h := log_lt_sub_one_of_pos (inv_pos.2 hq) (by rw [Ne, inv_eq_one]; linarith)
  rw [Real.log_inv] at h
  have h' : -((1 - p) * Real.log (1 - p)) < p := by
    have := mul_lt_mul_of_pos_left h hq
    rw [mul_sub, mul_inv_cancel₀ hq.ne', mul_one] at this
    linarith
  rw [singletonFraction]
  simp only [hp0.ne', ↓reduceIte]
  exact div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg hp0 hL)

/-- **The singleton proportion function at `p = 1`.** `φ₁(1) = 0`, from Lean's `ln 0 = 0` and
`x / 0 = 0`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Section 5, the paragraph after Eq. (37) (the extension `φ₁⁻¹(0) := 1`). -/
theorem singletonFraction_one : singletonFraction 1 = 0 := by
  simp [singletonFraction]

/-- **The singleton proportion function is strictly decreasing.** `φ₁ = singletonFraction` is
strictly decreasing on `[0, 1]`, where `φ₁(0) = 1/2` by definition and `φ₁(1) = 0`
(`singletonFraction_one`).

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Section 5 and Section 6.10. -/
theorem strictAntiOn_singletonFraction : StrictAntiOn singletonFraction (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with rfl | hx0
  · rw [(show singletonFraction 0 = 1 / 2 by simp [singletonFraction])]
    rcases hy.2.eq_or_lt with rfl | hy1
    · rw [singletonFraction_one]; norm_num
    · exact singletonFraction_lt_half hxy hy1
  · have hx1 : x < 1 := hxy.trans_le hy.2
    rcases hy.2.eq_or_lt with rfl | hy1
    · rw [singletonFraction_one]; exact singletonFraction_pos hx0 hx1
    · exact strictAntiOn_Ioo ⟨hx0, hx1⟩ ⟨hx0.trans hxy, hy1⟩ hxy

/-- **The values of the singleton proportion.** For `0 ≤ p < 1`, `φ₁(p) ∈ (0, 1/2]`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Section 5, after Eq. (36). -/
theorem singletonFraction_mem_Ioc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    singletonFraction p ∈ Ioc 0 (1 / 2) := by
  rcases hp0.eq_or_lt with rfl | hp0'
  · simp [singletonFraction]
  · exact ⟨singletonFraction_pos hp0' hp1, (singletonFraction_lt_half hp0' hp1).le⟩

/-! ### The estimators -/

/-- **The estimate inverts the singleton proportion.** For `p ∈ [0, 1]`,
`p̂(φ₁(p)) = p`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Section 5, Eq. (37). -/
theorem extinctionEstimate_singletonFraction {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    extinctionEstimate (singletonFraction p) = p := by
  refine IsGreatest.csSup_eq ⟨⟨hp, le_rfl⟩, fun r hr ↦ ?_⟩
  exact (strictAntiOn_singletonFraction.le_iff_ge hp hr.1).1 hr.2

private lemma extinctionEstimate_le_one (x : ℝ) : extinctionEstimate x ≤ 1 :=
  Real.sSup_le (fun _ hr ↦ hr.1.2) zero_le_one

private lemma extinctionEstimate_nonneg (x : ℝ) : 0 ≤ extinctionEstimate x :=
  Real.sSup_nonneg fun _ hr ↦ hr.1.1

/-- **Consistency of the extinction-probability estimate.** For `p ∈ [0, 1]` and observations
`x` that converge to `φ₁(p)` along a filter `l`, the estimates `p̂(x)` converge to `p`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Section 5, Eq. (37) and the paragraph after it. -/
theorem tendsto_extinctionEstimate {α : Type*} {l : Filter α} {x : α → ℝ} {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hx : Tendsto x l (𝓝 (singletonFraction p))) :
    Tendsto (fun i ↦ extinctionEstimate (x i)) l (𝓝 p) := by
  have hp0 := hp.1
  have hp1 := hp.2
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact Eventually.of_forall fun i ↦ ha0.trans_le (extinctionEstimate_nonneg _)
    · obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (a + p) / 2 := ⟨_, rfl⟩
      have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hp.2]⟩
      have hlt := strictAntiOn_singletonFraction hr hp (by linarith : r < p)
      filter_upwards [hx.eventually_lt_const hlt] with i hi
      exact (by linarith : a < r).trans_le
        (le_csSup ⟨1, fun s hs ↦ hs.1.2⟩ ⟨hr, hi.le⟩)
  · rcases lt_or_ge 1 c with hc1 | hc1
    · exact Eventually.of_forall fun i ↦ (extinctionEstimate_le_one _).trans_lt hc1
    · obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (p + c) / 2 := ⟨_, rfl⟩
      have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith⟩
      have hlt := strictAntiOn_singletonFraction hp hr (by linarith : p < r)
      filter_upwards [hx.eventually_const_lt hlt] with i hi
      refine (Real.sSup_le (fun s hs ↦ ?_) hr.1).trans_lt (by linarith : r < c)
      by_contra hsr
      exact absurd (hs.2.trans (strictAntiOn_singletonFraction.antitoneOn hr hs.1
        (le_of_not_ge hsr))) (not_le.2 hi)

private lemma continuousAt_bdBurdenConstant {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ContinuousAt bdBurdenConstant p := by
  rcases hp0.eq_or_lt with rfl | hp0'
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, bdBurdenConstant_zero]
    have hder : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - 0)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_sub 1).log (by norm_num)
    have hs := hasDerivAt_iff_tendsto_slope_zero.1 hder
    simp only [zero_add, sub_zero, log_one, smul_eq_mul] at hs
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ)))).mul hs
    simp only [id, sub_zero] at h
    have h2 : Tendsto (fun x : ℝ ↦ -((1 - x) * (x⁻¹ * Real.log (1 - x)))) (𝓝[≠] 0) (𝓝 1) := by
      convert h.neg using 2
      norm_num
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [bdBurdenConstant]
    simp only [ht', ↓reduceIte]
    field_simp
  · have hq : 0 < 1 - p := by linarith
    have hf : ContinuousAt (fun t : ℝ ↦ -((1 - t) * Real.log (1 - t)) / t) p :=
      ((continuousAt_const.sub continuousAt_id).mul ((continuousAt_log hq.ne').comp
        (continuousAt_const.sub continuousAt_id))).neg.div continuousAt_id hp0'.ne'
    refine hf.congr ?_
    filter_upwards [eventually_ne_nhds hp0'.ne'] with t ht
    rw [bdBurdenConstant]
    simp only [ht, ↓reduceIte]

private lemma bdBurdenConstant_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 < bdBurdenConstant p := by
  rcases hp0.eq_or_lt with rfl | hp0'
  · rw [bdBurdenConstant_zero]; exact one_pos
  · have hq : 0 < 1 - p := by linarith
    have hL : Real.log (1 - p) < 0 := log_neg hq (by linarith)
    rw [bdBurdenConstant]
    simp only [hp0'.ne', ↓reduceIte]
    exact div_pos (by nlinarith) hp0'

/-- **Consistency of the burden-based rate estimate.** Let `0 ≤ p < 1` and `κ ∈ ℝ`, and let the
observations `x` and `m` converge along a filter `l` to `φ₁(p)` and to `κ ψ(p)`, with
`ψ = bdBurdenConstant`. Then `m / ψ(p̂(x))` converges to `κ`. With `m = M(τ_N) / N`, this is
the source's estimate of `ν / λ` once `M(τ_N) / N → (ν / λ) ψ(p)`, a limit stated, not proved,
in `WantedExt.Biology.CancerGenomics.ExponentialPopulationSFSWanted.birthDeath_limits`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Section 5, with Corollary 1, Eqs. (16)–(17). -/
theorem tendsto_rateEstimate {α : Type*} {l : Filter α} {x m : α → ℝ} {p κ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hx : Tendsto x l (𝓝 (singletonFraction p)))
    (hm : Tendsto m l (𝓝 (κ * bdBurdenConstant p))) :
    Tendsto (fun i ↦ m i / bdBurdenConstant (extinctionEstimate (x i))) l (𝓝 κ) := by
  have hψ := ((continuousAt_bdBurdenConstant hp0 hp1).tendsto.comp
    (tendsto_extinctionEstimate ⟨hp0, hp1.le⟩ hx))
  have h := hm.div hψ (bdBurdenConstant_pos hp0 hp1).ne'
  rwa [mul_div_assoc, div_self (bdBurdenConstant_pos hp0 hp1).ne', mul_one] at h

end Domains.Biology.CancerGenomics.ExponentialPopulationSFS
