/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.LifeTable
public import Domains.Biology.PopulationGenetics.Selection
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Count

import MathlibExt.InformationTheory.FiniteEntropy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Fisher speed and the variance in fitness for Lotka–Volterra replicators

Populations `P_i(t) > 0` of finitely many types of replicator follow the Lotka–Volterra equations
`Ṗ_i = f_i(P) P_i` for fitness functions `f_i` of all the populations. The frequencies are
`p_i = P_i / ∑_j P_j`, the mean fitness is `f̄ = ∑_i p_i f_i(P)` and the variance in fitness is
`Var(f) = ∑_i p_i (f_i(P) - f̄)²`.

## Main results

* `replicator_partialChange`: at a time `t` at which every `P_i(t) > 0` and every `P_i` is
  differentiable with `Ṗ_i(t) = f_i(P(t)) P_i(t)`, for any fitness functions `f_i`, the
  frequencies follow the replicator equation `ṗ_i = (f_i(P) - f̄) p_i` at `t`, the frequency part
  `∑_i ṗ_i f_i(P)` of the change in mean fitness equals `Var(f)`, and `Var(f) ≥ 0`. If moreover
  every `s ↦ f_i(P(s))` is differentiable at `t`, the mean fitness has derivative
  `Var(f) + ∑_i p_i (d/ds) f_i(P(s))` at `t`, which equals `Var(f)` exactly when the second term
  is `0`. For constant `f_i` the mean fitness has derivative `Var(f)` at `t`.
* `fisherSpeed_sq_eq_fitnessVariance`: under the same hypotheses at `t`, `p(t)` lies in the
  interior of the simplex, `∑_i ṗ_i(t) = 0`, and the squared Fisher speed `∑_i ṗ_i(t)² / p_i(t)`
  equals `Var(f)`. For fitness functions continuous on `[0, ∞)ⁿ` and these hypotheses at every
  time near `t₀`, the relative information `I(s)` of `p(s)` to `p(t₀)` is
  `∑_i p_i(s) log (p_i(s) / p_i(t₀))` for `s` near `t₀`, has derivative `0` at `t₀`, and its
  derivative has derivative `∑_i ṗ_i(t₀)² / p_i(t₀) = Var(f)` at `t₀`. For an autonomous system
  `Ṗ_i = F_i(P)`, at a time where every `P_i > 0` and `P` is differentiable, the speed identity
  holds with `f_i = F_i / P_i`.

## Implementation notes

Frequencies are `populationShare` of the life-table module, and the mean fitness and the variance
in fitness are `meanFitness` and `fitnessVariance` of the selection module. The relative
information `I(s)` is Mathlib's Kullback–Leibler divergence `klDiv`, as a real number, of the
counting measure with density `max (p_i(s), 0)` against the one with density `p_i(t₀)`; on a
finite type it is `∑_i p_i(s) log (p_i(s) / p_i(t₀))` wherever the frequencies are positive and
sum to `1` (`InformationTheory.toReal_klDiv_eq_sum`).

Baez states Theorems 1 and 2 for positive functions `P_i(t)` obeying the Lotka–Volterra
equations for continuous fitness functions `f_i : [0, ∞)ⁿ → ℝ`. The identities here hold
pointwise and for any fitness functions. Continuity is used only for the second derivative of the
relative information, which Baez states for smooth curves in the interior of the simplex: under
continuous fitness, `ṗ` is continuous at `t₀`, and a product `g h` with `h(t₀) = 0`, `h`
differentiable at `t₀` and `g` continuous at `t₀` has derivative `g(t₀) h'(t₀)` there. The total
rate of change of the mean fitness, Baez's Equation (5), is stated here under differentiability
of every `s ↦ f_i(P(s))` at `t`; Baez's introduction assumes differentiable fitness functions for
it.

## References

* J. C. Baez, *The fundamental theorem of natural selection*, Entropy 23 (2021) 1436; the PMC copy
  PMC8624378 (the version read): Section 2, Equations (1)–(8) and Theorem 1; Section 3, Theorem 2.
-/

@[expose] public section

open Filter Topology MeasureTheory InformationTheory
open MathlibExt.Biology.Demography.LifeTable (populationShare sum_populationShare)
open MathlibExt.Biology.PopulationGenetics.Selection (meanFitness fitnessVariance)

namespace Domains.Biology.PopulationGenetics.FisherSpeed

variable {ι : Type*} [Fintype ι]

/-! ### Frequencies of Lotka–Volterra populations -/

-- The frequencies of populations following the Lotka–Volterra equations at `t` follow the
-- replicator equation at `t`.
private theorem hasDerivAt_populationShare {f : (ι → ℝ) → ι → ℝ} {P : ℝ → ι → ℝ} {t : ℝ}
    (hpos : ∀ i, 0 < P t i) (hLV : ∀ i, HasDerivAt (fun s => P s i) (f (P t) i * P t i) t)
    (i : ι) :
    HasDerivAt (fun s => populationShare (P s) i)
      ((f (P t) i - meanFitness (populationShare (P t)) (f (P t))) * populationShare (P t) i)
        t := by
  have hS : (∑ j, P t j) ≠ 0 :=
    (Finset.sum_pos (fun j _ => hpos j) ⟨i, Finset.mem_univ i⟩).ne'
  have hsum : HasDerivAt (fun s => ∑ j, P s j) (∑ j, f (P t) j * P t j) t :=
    HasDerivAt.fun_sum fun j _ => hLV j
  have hm : meanFitness (populationShare (P t)) (f (P t)) =
      (∑ j, f (P t) j * P t j) / ∑ j, P t j := by
    simp only [meanFitness, populationShare]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h := (hLV i).fun_div hsum hS
  have hfun : (fun s => populationShare (P s) i) = fun y => P y i / ∑ j, P y j := rfl
  rw [hfun]
  convert h using 1
  rw [hm]
  simp only [populationShare]
  field_simp

-- With frequencies summing to one, `∑_i (w_i - w̄) p_i w_i` is the variance of `w`.
private theorem sum_sub_meanFitness_mul_mul_eq_fitnessVariance {p w : ι → ℝ}
    (hp : ∑ i, p i = 1) :
    ∑ i, (w i - meanFitness p w) * p i * w i = fitnessVariance p w := by
  have h0 : ∑ i, p i * (w i - meanFitness p w) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    exact sub_self _
  have hterm : ∀ i, p i * (w i - meanFitness p w) ^ 2 =
      (w i - meanFitness p w) * p i * w i - meanFitness p w * (p i * (w i - meanFitness p w)) :=
    fun i => by ring
  unfold fitnessVariance
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero]

-- With frequencies summing to one, the replicator velocities sum to zero.
private theorem sum_sub_meanFitness_mul_eq_zero {p w : ι → ℝ} (hp : ∑ i, p i = 1) :
    ∑ i, (w i - meanFitness p w) * p i = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, mul_one]
  simp only [meanFitness, mul_comm]
  exact sub_self _

-- With positive frequencies, `∑_i ((w_i - w̄) p_i)² / p_i` is the variance of `w`.
private theorem sum_sq_div_eq_fitnessVariance {p w : ι → ℝ} (hpos : ∀ i, 0 < p i) :
    ∑ i, ((w i - meanFitness p w) * p i) ^ 2 / p i = fitnessVariance p w := by
  unfold fitnessVariance
  exact Finset.sum_congr rfl fun i _ => by
    have := (hpos i).ne'
    field_simp

/-! ### A product with a vanishing factor -/

-- If `h` vanishes at `t₀` with derivative `h'` there and `g` is continuous at `t₀`, then
-- `g * h` has derivative `g t₀ * h'` at `t₀`.
private theorem hasDerivAt_mul_of_continuousAt_of_eq_zero {g h : ℝ → ℝ} {h' t₀ : ℝ}
    (hg : ContinuousAt g t₀) (hh : HasDerivAt h h' t₀) (h0 : h t₀ = 0) :
    HasDerivAt (fun t => g t * h t) (g t₀ * h') t₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hh ⊢
  have hg' : Tendsto g (𝓝[≠] t₀) (𝓝 (g t₀)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  refine (hg'.mul hh).congr' (Eventually.of_forall fun t => ?_)
  simp only [slope_def_field, h0, mul_zero, sub_zero]
  ring

/-! ### Relative information of frequency vectors -/

-- For `q ≥ 0`, `r > 0` and `∑ q = ∑ r`, Mathlib's Kullback–Leibler divergence of the measures
-- with masses `q_i` and `r_i` is the finite sum `∑_i q_i log (q_i / r_i)`.
private theorem toReal_klDiv_withDensity_eq_sum [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {q r : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 < r i)
    (hqr : ∑ i, q i = ∑ i, r i) :
    (klDiv (Measure.count.withDensity fun i => ENNReal.ofReal (q i))
        (Measure.count.withDensity fun i => ENNReal.ofReal (r i))).toReal =
      ∑ i, q i * Real.log (q i / r i) := by
  have hfin : ∀ u : ι → ℝ,
      IsFiniteMeasure (Measure.count.withDensity fun i => ENNReal.ofReal (u i)) :=
    fun u => isFiniteMeasure_withDensity (by
      rw [lintegral_count, tsum_fintype]
      exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top)
  have hsingle : ∀ (u : ι → ℝ) (a : ι),
      (Measure.count.withDensity fun i => ENNReal.ofReal (u i)) {a} = ENNReal.ofReal (u a) :=
    fun u a => by
      rw [withDensity_apply _ (measurableSet_singleton a), lintegral_singleton,
        Measure.count_singleton, mul_one]
  have huniv : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) →
      (Measure.count.withDensity fun i => ENNReal.ofReal (u i)) Set.univ =
        ENNReal.ofReal (∑ i, u i) := fun u hu => by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun i _ => hu i]
  have hac : (Measure.count.withDensity fun i => ENNReal.ofReal (q i)) ≪
      (Measure.count.withDensity fun i => ENNReal.ofReal (r i)) :=
    (withDensity_absolutelyContinuous _ _).trans
      (withDensity_absolutelyContinuous' (measurable_of_finite _).aemeasurable
        (ae_of_all _ fun i => (ENNReal.ofReal_pos.2 (hr i)).ne'))
  rw [toReal_klDiv_eq_sum hac (by rw [huniv q hq, huniv r fun i => (hr i).le, hqr])]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [measureReal_def, hsingle, ENNReal.toReal_ofReal (hq a),
    ENNReal.toReal_ofReal (hr a).le]

/-! ### The partial-change theorem -/

-- The frequency part of the change in mean fitness is the variance in fitness.
private theorem sum_deriv_populationShare_mul_eq_fitnessVariance {f : (ι → ℝ) → ι → ℝ}
    {P : ℝ → ι → ℝ} {t : ℝ} (hpos : ∀ i, 0 < P t i)
    (hLV : ∀ i, HasDerivAt (fun s => P s i) (f (P t) i * P t i) t) :
    ∑ i, deriv (fun s => populationShare (P s) i) t * f (P t) i =
      fitnessVariance (populationShare (P t)) (f (P t)) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp [fitnessVariance, Finset.univ_eq_empty]
  have hS : (∑ j, P t j) ≠ 0 :=
    (Finset.sum_pos (fun j _ => hpos j) ⟨i₀, Finset.mem_univ i₀⟩).ne'
  simp only [fun i => (hasDerivAt_populationShare hpos hLV i).deriv]
  exact sum_sub_meanFitness_mul_mul_eq_fitnessVariance (sum_populationShare hS)

/-- **Replicator equation and partial change of mean fitness for Lotka–Volterra populations.**
Let finitely many types of replicator have populations $P_i(s)$, and let $f_i$ be any real
functions of the population vector. Let $t$ be a time at which every $P_i(t) > 0$ and every
$P_i$ is differentiable at $t$ with $\dot P_i(t) = f_i(P(t))\,P_i(t)$. Write
$p_i = P_i/\sum_j P_j$ for the frequencies, $\bar f(s) = \sum_i p_i(s)\, f_i(P(s))$ for the mean
fitness and $\operatorname{Var}(f)(s) = \sum_i p_i(s)\,(f_i(P(s)) - \bar f(s))^2$ for the
variance in fitness. Then:

1. every $p_i$ is differentiable at $t$ with $\dot p_i(t) = (f_i(P(t)) - \bar f(t))\,p_i(t)$;
2. $\sum_i \dot p_i(t)\, f_i(P(t)) = \operatorname{Var}(f)(t)$;
3. if every $s \mapsto f_i(P(s))$ is differentiable at $t$, then $\bar f$ is differentiable at
   $t$ with $\dot{\bar f}(t) = \operatorname{Var}(f)(t) + \sum_i p_i(t)\, \frac{d}{ds} f_i(P(s))$
   at $s = t$;
4. $\operatorname{Var}(f)(t) \ge 0$;
5. if every $s \mapsto f_i(P(s))$ is differentiable at $t$, then
   $\dot{\bar f}(t) = \operatorname{Var}(f)(t)$ if and only if
   $\sum_i p_i(t)\, \frac{d}{ds} f_i(P(s)) = 0$ at $s = t$;
6. if the $f_i$ are constant, then $\bar f$ is differentiable at $t$ with
   $\dot{\bar f}(t) = \operatorname{Var}(f)(t)$.

Source: derived here, for Theorem 1 of J. C. Baez, *The fundamental theorem of natural
selection*, Entropy 23 (2021) 1436 (the PMC copy PMC8624378, the version read), Section 2, which
is stated there for positive functions $P_i(t)$ obeying the Lotka–Volterra equations with
continuous $f_i : [0, \infty)^n \to \mathbb{R}$, and for the replicator equation (6) in its
proof, Equation (5), whose formula Section 1 states for differentiable $f_i$, and the remark after
Theorem 1 on constant $f_i$. -/
theorem replicator_partialChange (f : (ι → ℝ) → ι → ℝ) (P : ℝ → ι → ℝ) (t : ℝ)
    (hpos : ∀ i, 0 < P t i) (hLV : ∀ i, HasDerivAt (fun s => P s i) (f (P t) i * P t i) t) :
    (∀ i, HasDerivAt (fun s => populationShare (P s) i)
      ((f (P t) i - meanFitness (populationShare (P t)) (f (P t))) * populationShare (P t) i)
        t) ∧
    ∑ i, deriv (fun s => populationShare (P s) i) t * f (P t) i =
      fitnessVariance (populationShare (P t)) (f (P t)) ∧
    ((∀ i, DifferentiableAt ℝ (fun s => f (P s) i) t) →
      HasDerivAt (fun s => meanFitness (populationShare (P s)) (f (P s)))
        (fitnessVariance (populationShare (P t)) (f (P t)) +
          ∑ i, populationShare (P t) i * deriv (fun s => f (P s) i) t) t) ∧
    0 ≤ fitnessVariance (populationShare (P t)) (f (P t)) ∧
    ((∀ i, DifferentiableAt ℝ (fun s => f (P s) i) t) →
      (deriv (fun s => meanFitness (populationShare (P s)) (f (P s))) t =
          fitnessVariance (populationShare (P t)) (f (P t)) ↔
        ∑ i, populationShare (P t) i * deriv (fun s => f (P s) i) t = 0)) ∧
    ((∀ x y, f x = f y) →
      HasDerivAt (fun s => meanFitness (populationShare (P s)) (f (P s)))
        (fitnessVariance (populationShare (P t)) (f (P t))) t) := by
  have hrep := hasDerivAt_populationShare hpos hLV
  have hpart := sum_deriv_populationShare_mul_eq_fitnessVariance hpos hLV
  have htotal : (∀ i, DifferentiableAt ℝ (fun s => f (P s) i) t) →
      HasDerivAt (fun s => meanFitness (populationShare (P s)) (f (P s)))
        (fitnessVariance (populationShare (P t)) (f (P t)) +
          ∑ i, populationShare (P t) i * deriv (fun s => f (P s) i) t) t := by
    intro hf
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hrep i).mul (hf i).hasDerivAt
    have hfun : (fun s => meanFitness (populationShare (P s)) (f (P s))) =
        fun s => ∑ i, populationShare (P s) i * f (P s) i := rfl
    rw [hfun, ← hpart, ← Finset.sum_add_distrib]
    convert h using 1
    exact Finset.sum_congr rfl fun i _ => by rw [(hrep i).deriv]
  have hvar : 0 ≤ fitnessVariance (populationShare (P t)) (f (P t)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg
      (div_nonneg (hpos i).le (Finset.sum_nonneg fun j _ => (hpos j).le)) (sq_nonneg _)
  refine ⟨hrep, hpart, htotal, hvar, fun hf => ?_, fun hconst => ?_⟩
  · rw [(htotal hf).deriv]
    constructor
    · intro h
      linarith
    · intro h
      rw [h, add_zero]
  · have hc : ∀ i, HasDerivAt (fun s => f (P s) i) 0 t := fun i => by
      have : (fun s => f (P s) i) = fun _ => f (P t) i :=
        funext fun s => by rw [hconst (P s) (P t)]
      rw [this]
      exact hasDerivAt_const _ _
    have h := htotal fun i => (hc i).differentiableAt
    simp only [fun i => (hc i).deriv, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact h

/-! ### The Fisher speed -/

-- Near a time where the frequencies are those of a Lotka–Volterra solution, the finite sum
-- `∑_i p_i(s) log (p_i(s) / p_i(t₀))` has derivative `∑_i ṗ_i(s) log (p_i(s) / p_i(t₀))`.
private theorem hasDerivAt_sum_mul_log {f : (ι → ℝ) → ι → ℝ} {P : ℝ → ι → ℝ} {t t₀ : ℝ}
    (hpos : ∀ i, 0 < P t i) (hLV : ∀ i, HasDerivAt (fun s => P s i) (f (P t) i * P t i) t)
    (hpos₀ : ∀ i, 0 < populationShare (P t₀) i) :
    HasDerivAt (fun s => ∑ i, populationShare (P s) i *
        Real.log (populationShare (P s) i / populationShare (P t₀) i))
      (∑ i, (f (P t) i - meanFitness (populationShare (P t)) (f (P t))) * populationShare (P t) i *
        Real.log (populationShare (P t) i / populationShare (P t₀) i)) t := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simpa [Finset.univ_eq_empty] using hasDerivAt_const t (0 : ℝ)
  have hS : 0 < ∑ j, P t j := Finset.sum_pos (fun j _ => hpos j) ⟨i₀, Finset.mem_univ i₀⟩
  have hp : ∀ i, 0 < populationShare (P t) i := fun i => div_pos (hpos i) hS
  have hrep := (replicator_partialChange f P t hpos hLV).1
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hrep i).mul (((hrep i).div_const (populationShare (P t₀) i)).log
      (div_pos (hp i) (hpos₀ i)).ne')
  have hzero := sum_sub_meanFitness_mul_eq_zero (w := f (P t)) (sum_populationShare hS.ne')
  convert h using 1
  rw [Finset.sum_add_distrib]
  have hterm : ∀ i, populationShare (P t) i *
      ((f (P t) i - meanFitness (populationShare (P t)) (f (P t))) * populationShare (P t) i /
        populationShare (P t₀) i / (populationShare (P t) i / populationShare (P t₀) i)) =
      (f (P t) i - meanFitness (populationShare (P t)) (f (P t))) * populationShare (P t) i :=
    fun i => by
      have := (hp i).ne'
      have := (hpos₀ i).ne'
      field_simp
  rw [Finset.sum_congr rfl fun i _ => hterm i, hzero, add_zero]

/-- **Fisher speed and relative information of Lotka–Volterra frequencies.** Let finitely many
types of replicator, at least one, have populations $P_i(s)$, with frequencies
$p_i = P_i/\sum_j P_j$, mean fitness $\bar f = \sum_i p_i\, f_i(P)$ and variance in fitness
$\operatorname{Var}(f) = \sum_i p_i\,(f_i(P) - \bar f)^2$.

1. For any real functions $f_i$ of the population vector and any time $t$ at which every
   $P_i(t) > 0$ and every $P_i$ is differentiable at $t$ with
   $\dot P_i(t) = f_i(P(t))\,P_i(t)$: every $p_i(t) > 0$, $\sum_i p_i(t) = 1$,
   $\sum_i \dot p_i(t) = 0$, and the squared Fisher speed
   $g_{p(t)}(\dot p(t), \dot p(t)) = \sum_i \dot p_i(t)^2/p_i(t)$, for the Fisher metric
   $g_p(v, w) = \sum_i v_i w_i/p_i$, equals $\operatorname{Var}(f)(t)$.
2. Let the $f_i$ be continuous on $[0, \infty)^n$, and let the hypotheses of item 1 hold at every
   time near $t_0$. Let $I(s)$ be the relative information of $p(s)$ to $p(t_0)$: the
   Kullback–Leibler divergence, as a real number, of the measure on the types with masses
   $\max(p_i(s), 0)$ from the measure with masses $p_i(t_0)$. Then
   $I(s) = \sum_i p_i(s) \ln (p_i(s)/p_i(t_0))$ for $s$ near $t_0$, $I$ is differentiable near
   $t_0$ with $\dot I(t_0) = 0$, and $\dot I$ has derivative $\sum_i \dot p_i(t_0)^2/p_i(t_0)$ at
   $t_0$, which equals $\operatorname{Var}(f)(t_0)$.
3. For any real functions $F_i$ of the population vector and any time $t$ at which every
   $P_i(t) > 0$ and every $P_i$ is differentiable at $t$ with $\dot P_i(t) = F_i(P(t))$:
   $\sum_i \dot p_i(t)^2/p_i(t) = \operatorname{Var}(f)(t)$ for $f_i = F_i/P_i$.

Source: derived here, for Theorem 2 of J. C. Baez, *The fundamental theorem of natural
selection*, Entropy 23 (2021) 1436 (the PMC copy PMC8624378, the version read), Section 3, which
is stated there for positive functions $P_i(t)$ obeying the Lotka–Volterra equations with
continuous $f_i : [0, \infty)^n \to \mathbb{R}$, for the derivatives of the relative information
in Section 3, stated there for smooth curves in the interior of the simplex, and for the
rewriting of an autonomous system after Theorem 2. -/
theorem fisherSpeed_sq_eq_fitnessVariance [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] :
    (∀ (f : (ι → ℝ) → ι → ℝ) (P : ℝ → ι → ℝ) (t : ℝ), (∀ i, 0 < P t i) →
      (∀ i, HasDerivAt (fun s => P s i) (f (P t) i * P t i) t) →
      (∀ i, 0 < populationShare (P t) i) ∧ ∑ i, populationShare (P t) i = 1 ∧
        ∑ i, deriv (fun s => populationShare (P s) i) t = 0 ∧
        ∑ i, deriv (fun s => populationShare (P s) i) t ^ 2 / populationShare (P t) i =
          fitnessVariance (populationShare (P t)) (f (P t))) ∧
    (∀ (f : (ι → ℝ) → ι → ℝ) (P : ℝ → ι → ℝ) (t₀ : ℝ),
      (∀ i, ContinuousOn (fun x => f x i) {x | ∀ j, 0 ≤ x j}) →
      (∀ᶠ t in 𝓝 t₀, (∀ i, 0 < P t i) ∧
        ∀ i, HasDerivAt (fun s => P s i) (f (P t) i * P t i) t) →
      let I : ℝ → ℝ := fun s => (klDiv
        (Measure.count.withDensity fun i => ENNReal.ofReal (populationShare (P s) i))
        (Measure.count.withDensity fun i => ENNReal.ofReal (populationShare (P t₀) i))).toReal
      (∀ᶠ s in 𝓝 t₀, I s = ∑ i, populationShare (P s) i *
          Real.log (populationShare (P s) i / populationShare (P t₀) i)) ∧
        (∀ᶠ s in 𝓝 t₀, DifferentiableAt ℝ I s) ∧ HasDerivAt I 0 t₀ ∧
        HasDerivAt (deriv I)
          (∑ i, deriv (fun s => populationShare (P s) i) t₀ ^ 2 / populationShare (P t₀) i) t₀ ∧
        HasDerivAt (deriv I) (fitnessVariance (populationShare (P t₀)) (f (P t₀))) t₀) ∧
    (∀ (F : (ι → ℝ) → ι → ℝ) (P : ℝ → ι → ℝ) (t : ℝ), (∀ i, 0 < P t i) →
      (∀ i, HasDerivAt (fun s => P s i) (F (P t) i) t) →
      ∑ i, deriv (fun s => populationShare (P s) i) t ^ 2 / populationShare (P t) i =
        fitnessVariance (populationShare (P t)) (fun i => F (P t) i / P t i)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  -- Item 1, pointwise.
  have speed : ∀ (f : (ι → ℝ) → ι → ℝ) (P : ℝ → ι → ℝ) (t : ℝ), (∀ i, 0 < P t i) →
      (∀ i, HasDerivAt (fun s => P s i) (f (P t) i * P t i) t) →
      (∀ i, 0 < populationShare (P t) i) ∧ ∑ i, populationShare (P t) i = 1 ∧
        ∑ i, deriv (fun s => populationShare (P s) i) t = 0 ∧
        ∑ i, deriv (fun s => populationShare (P s) i) t ^ 2 / populationShare (P t) i =
          fitnessVariance (populationShare (P t)) (f (P t)) := by
    intro f P t hpos hLV
    have hS : 0 < ∑ j, P t j := Finset.sum_pos (fun j _ => hpos j) ⟨i₀, Finset.mem_univ i₀⟩
    have hp : ∀ i, 0 < populationShare (P t) i := fun i => div_pos (hpos i) hS
    have hsum := sum_populationShare hS.ne'
    have hrep := (replicator_partialChange f P t hpos hLV).1
    simp only [fun i => (hrep i).deriv]
    exact ⟨hp, hsum, sum_sub_meanFitness_mul_eq_zero hsum, sum_sq_div_eq_fitnessVariance hp⟩
  refine ⟨speed, ?_, ?_⟩
  · intro f P t₀ hcont hev I
    obtain ⟨hpos₀, hLV₀⟩ := hev.self_of_nhds
    have hS₀ : 0 < ∑ j, P t₀ j := Finset.sum_pos (fun j _ => hpos₀ j) ⟨i₀, Finset.mem_univ i₀⟩
    have hp₀ : ∀ i, 0 < populationShare (P t₀) i := fun i => div_pos (hpos₀ i) hS₀
    have hrep₀ := (replicator_partialChange f P t₀ hpos₀ hLV₀).1
    -- The relative information is the finite sum wherever the hypotheses hold.
    have hIJ : ∀ s, ((∀ i, 0 < P s i) ∧
        ∀ i, HasDerivAt (fun r => P r i) (f (P s) i * P s i) s) →
        I s = ∑ i, populationShare (P s) i *
          Real.log (populationShare (P s) i / populationShare (P t₀) i) := by
      rintro s ⟨hps, -⟩
      have hSs : 0 < ∑ j, P s j := Finset.sum_pos (fun j _ => hps j) ⟨i₀, Finset.mem_univ i₀⟩
      exact toReal_klDiv_withDensity_eq_sum (fun i => (div_pos (hps i) hSs).le) hp₀
        (by rw [sum_populationShare hSs.ne', sum_populationShare hS₀.ne'])
    have hev2 := eventually_eventually_nhds.2 hev
    -- The derivative of the relative information near `t₀`.
    have hderI : ∀ᶠ t in 𝓝 t₀, HasDerivAt I
        (∑ i, (f (P t) i - meanFitness (populationShare (P t)) (f (P t))) *
          populationShare (P t) i *
          Real.log (populationShare (P t) i / populationShare (P t₀) i)) t := by
      filter_upwards [hev2] with t ht
      obtain ⟨hpt, hLVt⟩ := ht.self_of_nhds
      exact (hasDerivAt_sum_mul_log hpt hLVt hp₀).congr_of_eventuallyEq
        (ht.mono fun s hs => hIJ s hs)
    -- Continuity of the replicator velocities at `t₀`.
    have hPc : ContinuousAt P t₀ := continuousAt_pi.2 fun j => (hLV₀ j).continuousAt
    have hopen : IsOpen {x : ι → ℝ | ∀ j, 0 < x j} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
    have hmem : {x : ι → ℝ | ∀ j, 0 ≤ x j} ∈ 𝓝 (P t₀) :=
      Filter.mem_of_superset (hopen.mem_nhds hpos₀) fun x hx j => (hx j).le
    have hfc : ∀ j, ContinuousAt (fun t => f (P t) j) t₀ := fun j =>
      ((hcont j).continuousAt hmem).comp hPc
    have hpc : ∀ j, ContinuousAt (fun t => populationShare (P t) j) t₀ := fun j =>
      (hrep₀ j).continuousAt
    have hmc : ContinuousAt (fun t => meanFitness (populationShare (P t)) (f (P t))) t₀ := by
      have hfun : (fun t => meanFitness (populationShare (P t)) (f (P t))) =
          fun t => ∑ j, populationShare (P t) j * f (P t) j := rfl
      rw [hfun]
      exact tendsto_finsetSum _ fun j _ => (hpc j).mul (hfc j)
    have hRc : ∀ i, ContinuousAt (fun t => (f (P t) i -
        meanFitness (populationShare (P t)) (f (P t))) * populationShare (P t) i) t₀ :=
      fun i => ((hfc i).sub hmc).mul (hpc i)
    -- The derivative of the derivative at `t₀`.
    have hK : HasDerivAt (fun t => ∑ i, (f (P t) i -
          meanFitness (populationShare (P t)) (f (P t))) * populationShare (P t) i *
          Real.log (populationShare (P t) i / populationShare (P t₀) i))
        (∑ i, (f (P t₀) i - meanFitness (populationShare (P t₀)) (f (P t₀))) *
          populationShare (P t₀) i * ((f (P t₀) i - meanFitness (populationShare (P t₀))
            (f (P t₀))) * populationShare (P t₀) i / populationShare (P t₀) i)) t₀ := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hne : populationShare (P t₀) i ≠ 0 := (hp₀ i).ne'
      have hlog : HasDerivAt (fun t => Real.log (populationShare (P t) i /
          populationShare (P t₀) i)) ((f (P t₀) i - meanFitness (populationShare (P t₀))
            (f (P t₀))) * populationShare (P t₀) i / populationShare (P t₀) i) t₀ := by
        have h := ((hrep₀ i).div_const (populationShare (P t₀) i)).log
          (by rw [div_self hne]; exact one_ne_zero)
        convert h using 1
        rw [div_self hne, div_one]
      exact hasDerivAt_mul_of_continuousAt_of_eq_zero (hRc i) hlog
        (by rw [div_self hne, Real.log_one])
    have h2 := hK.congr_of_eventuallyEq (hderI.mono fun t ht => ht.deriv)
    have hval : ∀ i, (f (P t₀) i - meanFitness (populationShare (P t₀)) (f (P t₀))) *
        populationShare (P t₀) i * ((f (P t₀) i - meanFitness (populationShare (P t₀))
          (f (P t₀))) * populationShare (P t₀) i / populationShare (P t₀) i) =
        deriv (fun s => populationShare (P s) i) t₀ ^ 2 / populationShare (P t₀) i := fun i => by
      rw [(hrep₀ i).deriv]
      ring
    simp only [hval] at h2
    refine ⟨hev.mono fun s hs => hIJ s hs, hderI.mono fun t ht => ht.differentiableAt, ?_, h2,
      ?_⟩
    · have h0 := hderI.self_of_nhds
      have hsum0 : (∑ i, (f (P t₀) i - meanFitness (populationShare (P t₀)) (f (P t₀))) *
          populationShare (P t₀) i *
          Real.log (populationShare (P t₀) i / populationShare (P t₀) i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [div_self (hp₀ i).ne', Real.log_one, mul_zero]
      rwa [hsum0] at h0
    · rw [← (speed f P t₀ hpos₀ hLV₀).2.2.2]
      exact h2
  · intro F P t hpos hd
    have hLV : ∀ i, HasDerivAt (fun s => P s i) ((fun x j => F x j / x j) (P t) i * P t i) t :=
      fun i => by
        convert hd i using 1
        exact div_mul_cancel₀ _ (hpos i).ne'
    exact (speed (fun x j => F x j / x j) P t hpos hLV).2.2.2

end Domains.Biology.PopulationGenetics.FisherSpeed
