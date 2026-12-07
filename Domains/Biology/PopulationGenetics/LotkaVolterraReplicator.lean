/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.FitnessClassDynamics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The partial-change theorem for Lotka–Volterra replicators

A nonempty finite set `ι` of types of replicator have densities `P_k(t)` that solve the
Lotka–Volterra equations `dP_k/dt = f_k(P) P_k` for arbitrary fitness functions `f_k`, which may
depend on all the densities. The frequencies are `p_k = P_k / ∑_j P_j` (`frequency`), the mean
fitness is `f̄ = ∑_j p_j f_j(P)` (`Selection.meanFitness`) and the variance in fitness is
`Var(f) = ∑_j p_j (f_j(P) - f̄)^2` (`Selection.fitnessVariance`).

`lotkaVolterra_replicator_partial_change` states, at a time `t` at which every density is positive
and the densities solve the Lotka–Volterra equations, that the frequencies obey the replicator
equation `ṗ_k = (f_k(P) - f̄) p_k`, that the part of the change in mean fitness due to the changing
frequencies is the variance in fitness, `∑_k ṗ_k f_k(P(t)) = Var(f) ≥ 0`, and that, when every
`s ↦ f_k(P(s))` is differentiable at `t`, the mean fitness changes at the rate
`Var(f) + ∑_k p_k d/dt f_k(P(t))`, which is `Var(f)` exactly when the second (environmental) term
vanishes, as it does for constant fitnesses. This is the reading of Fisher's fundamental theorem of
natural selection that Baez (2021, Section 2) attributes to Price, Ewens and Edwards: only the part
of the change in mean fitness due to the changing frequencies equals the variance.

## Implementation notes

The replicator equation follows from the quotient rule. Substituting it, `∑_k ṗ_k f_k` is
`∑_k (f_k - f̄) p_k f_k`, and subtracting `f̄ ∑_k (f_k - f̄) p_k = 0` leaves
`∑_k p_k (f_k - f̄)^2`. All statements are at a single time `t`, from the densities and their
derivatives there.

## References

* J. C. Baez, "The fundamental theorem of natural selection", Entropy 23 (2021) 1436,
  Section 2, Equations (1)–(8) and Theorem 1.
-/

@[expose] public section

open Finset
open MathlibExt.Biology.PopulationGenetics.Selection (meanFitness fitnessVariance)
open Domains.Biology.PopulationGenetics.FitnessClassDynamics (frequency
  fitnessVariance_frequency_nonneg)

namespace Domains.Biology.PopulationGenetics.LotkaVolterraReplicator

variable {ι : Type*} [Fintype ι]

-- The frequencies of positive densities sum to `1`.
private theorem sum_frequency [Nonempty ι] {P : ι → ℝ} (hP : ∀ k, 0 < P k) :
    ∑ k, frequency P k = 1 := by
  have hS : 0 < ∑ j, P j := Finset.sum_pos (fun j _ => hP j) Finset.univ_nonempty
  simp only [frequency]
  rw [← Finset.sum_div, div_self hS.ne']

-- The frequencies of densities solving the Lotka–Volterra equations at `t` solve the replicator
-- equation there.
private theorem hasDerivAt_frequency [Nonempty ι] {f : (ι → ℝ) → ι → ℝ} {P : ℝ → ι → ℝ}
    {t : ℝ} (hpos : ∀ k, 0 < P t k)
    (hP : ∀ k, HasDerivAt (fun s => P s k) (f (P t) k * P t k) t) (k : ι) :
    HasDerivAt (fun s => frequency (P s) k)
      ((f (P t) k - meanFitness (frequency (P t)) (f (P t))) * frequency (P t) k) t := by
  have hS : HasDerivAt (fun s => ∑ j, P s j) (∑ j, f (P t) j * P t j) t :=
    HasDerivAt.fun_sum fun j _ => hP j
  have hS0 : (∑ j, P t j) ≠ 0 :=
    (Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty).ne'
  change HasDerivAt (fun s => P s k / ∑ j, P s j)
    ((f (P t) k - meanFitness (frequency (P t)) (f (P t))) * (P t k / ∑ j, P t j)) t
  convert (hP k).div hS hS0 using 1
  simp only [meanFitness, frequency, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp
  rw [show (∑ x, P t x * f (P t) x) = ∑ x, f (P t) x * P t x from
    Finset.sum_congr rfl fun x _ => mul_comm _ _]
  ring

-- The partial change is the variance: `∑_k (φ_k - φ̄) p_k φ_k = ∑_k p_k (φ_k - φ̄)^2`, since
-- `∑_k (φ_k - φ̄) p_k = 0`.
private theorem sum_mul_sub_meanFitness {p φ : ι → ℝ} (hp : ∑ k, p k = 1) :
    ∑ k, (φ k - meanFitness p φ) * p k * φ k = fitnessVariance p φ := by
  set m := meanFitness p φ
  have h0 : ∑ k, (φ k - m) * p k = 0 := by
    have : ∑ k, (φ k - m) * p k = m - m * ∑ k, p k := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, m, meanFitness]
      congr 1
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [this, hp, mul_one, sub_self]
  calc ∑ k, (φ k - m) * p k * φ k = ∑ k, (p k * (φ k - m) ^ 2 + m * ((φ k - m) * p k)) :=
        Finset.sum_congr rfl fun k _ => by ring
    _ = fitnessVariance p φ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero]
        rfl

/-- **Partial-change theorem for Lotka–Volterra replicators.** Let `ι` be a nonempty finite set of
types of replicator, with densities `P s k` at time `s` and fitness functions `f`, the fitness
`f P k` of type `k` depending on all the densities `P`. Let `t` be a time at which every density is
positive and the densities solve the Lotka–Volterra equations `d P_k / dt = f_k(P) P_k`. Put
`p_k = P_k / ∑_j P_j`, the mean fitness `f̄ = ∑_j p_j f_j(P)` and the variance in fitness
`Var(f) = ∑_j p_j (f_j(P) - f̄)^2`. Then at `t` the frequencies obey the replicator equation
`ṗ_k = (f_k(P) - f̄) p_k`; the part of the change in mean fitness due to the changing frequencies
is the variance in fitness, `∑_k ṗ_k f_k(P(t)) = Var(f)`, and `Var(f) ≥ 0`; and when every
`s ↦ f_k(P(s))` is differentiable at `t`, with derivative `g_k`, the mean fitness has the
derivative `Var(f) + ∑_k p_k g_k` at `t`, which equals `Var(f)` exactly when the second
(environmental) term `∑_k p_k g_k` vanishes, as it does when the fitnesses are constant.

Source's version: Baez's Theorem 1 states, for positive real-valued functions `P_i(t)` obeying
the Lotka–Volterra equations `dP_i/dt = f_i(P_1, …, P_n) P_i` for some continuous functions
`f_i : [0, ∞)^n → ℝ`, that `∑_i ṗ_i f_i(P_1(t), …, P_n(t)) = Var(f)`; its proof derives the
replicator equation (6); Equation (5) writes `df̄/dt` as the sum of this term and
`∑_i p_i d/dt f_i(P_1(t), …, P_n(t))`; and the text after the proof notes that the second term
vanishes, for example, when the fitness functions are constant, and then `df̄/dt = Var(f)`.

Source: J. C. Baez, "The fundamental theorem of natural selection", Entropy 23 (2021) 1436,
Section 2, Theorem 1 and Equations (5)–(6). -/
theorem lotkaVolterra_replicator_partial_change [Nonempty ι] (f : (ι → ℝ) → ι → ℝ)
    (P : ℝ → ι → ℝ) (t : ℝ) (hpos : ∀ k, 0 < P t k)
    (hP : ∀ k, HasDerivAt (fun s => P s k) (f (P t) k * P t k) t) :
    let p : ℝ → ι → ℝ := fun s => frequency (P s)
    (∀ k, HasDerivAt (fun s => p s k) ((f (P t) k - meanFitness (p t) (f (P t))) * p t k) t) ∧
    ∑ k, deriv (fun s => p s k) t * f (P t) k = fitnessVariance (p t) (f (P t)) ∧
    0 ≤ fitnessVariance (p t) (f (P t)) ∧
    ∀ g : ι → ℝ, (∀ k, HasDerivAt (fun s => f (P s) k) (g k) t) →
      HasDerivAt (fun s => meanFitness (p s) (f (P s)))
        (fitnessVariance (p t) (f (P t)) + ∑ k, p t k * g k) t ∧
      (deriv (fun s => meanFitness (p s) (f (P s))) t = fitnessVariance (p t) (f (P t)) ↔
        ∑ k, p t k * g k = 0) := by
  intro p
  have hrep : ∀ k, HasDerivAt (fun s => p s k)
      ((f (P t) k - meanFitness (p t) (f (P t))) * p t k) t :=
    hasDerivAt_frequency hpos hP
  have hsum : ∑ k, p t k = 1 := sum_frequency hpos
  have hpartial : ∑ k, deriv (fun s => p s k) t * f (P t) k =
      fitnessVariance (p t) (f (P t)) := by
    simp_rw [fun k => (hrep k).deriv]
    exact sum_mul_sub_meanFitness hsum
  have hmean : ∀ g : ι → ℝ, (∀ k, HasDerivAt (fun s => f (P s) k) (g k) t) →
      HasDerivAt (fun s => meanFitness (p s) (f (P s)))
        (fitnessVariance (p t) (f (P t)) + ∑ k, p t k * g k) t := by
    intro g hg
    have h : HasDerivAt (fun s => ∑ k, p s k * f (P s) k)
        (∑ k, (deriv (fun s => p s k) t * f (P t) k + p t k * g k)) t :=
      HasDerivAt.fun_sum fun k _ => by
        rw [(hrep k).deriv]
        exact (hrep k).mul (hg k)
    rw [Finset.sum_add_distrib, hpartial] at h
    exact h
  refine ⟨hrep, hpartial, fitnessVariance_frequency_nonneg (fun k => (hpos k).le) _,
    fun g hg => ⟨hmean g hg, ?_⟩⟩
  rw [(hmean g hg).deriv]
  constructor <;> intro h <;> linarith

end Domains.Biology.PopulationGenetics.LotkaVolterraReplicator
