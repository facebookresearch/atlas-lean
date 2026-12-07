/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.ReplicatorLotkaVolterra
public import Domains.Biology.PopulationGenetics.Selection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The partial-change theorem for Lotka–Volterra replicators

`n ≥ 1` types of replicator, indexed by `Option ι` with `none` as reference type (every nonempty
finite set of types has this form), have positive densities `P_k(t)` that solve the Lotka–Volterra
equations `dP_k/dt = f_k(P) P_k` for arbitrary fitness functions `f_k`, which may depend on all the
densities. The frequencies are `p_k = P_k / ∑_j P_j`, the mean fitness is `f̄ = ∑_j p_j f_j(P)`
(`Selection.meanFitness`) and the variance in fitness is `Var(f) = ∑_j p_j (f_j(P) - f̄)^2`
(`Selection.fitnessVariance`).

`lotkaVolterra_replicator_partial_change` states, at a time `t` at which every density is positive
and the densities solve the Lotka–Volterra equations, that the frequencies obey the replicator
equation `ṗ_k = (f_k(P) - f̄) p_k`, that the part of the change in mean fitness due to the changing
frequencies is the variance in fitness, `∑_k ṗ_k f_k(P(t)) = Var(f) ≥ 0`, and that, when every
`s ↦ f_k(P(s))` is differentiable at `t`, the mean fitness changes at the rate
`Var(f) + ∑_k p_k d/dt f_k(P(t))`, which is `Var(f)` exactly when the second (environmental) term
vanishes. `hasDerivAt_meanFitness_of_const` is the case of constant fitnesses, where the mean
fitness grows at the rate `Var(f) ≥ 0`. This is the reading of Fisher's fundamental theorem of
natural selection that Baez (2021, Section 2) attributes to Price, Ewens and Edwards: only the part
of the change in mean fitness due to the changing frequencies equals the variance.

## Implementation notes

The frequencies of positive densities are the replicator coordinates `ofLV (toLV P)` of the
densities relative to the reference type, which lie in the interior of the simplex (`sum_ofLV`,
`ofLV_pos`). The replicator equation follows from the quotient rule. Its velocity
`ṗ_k = (f_k - f̄) p_k` is the change `p'_k - p_k` over one generation of haploid selection
(`Selection.select`) with the relative fitnesses `w_k = 1 + f_k - f̄`, whose mean is `1`, so the
partial change `∑_k ṗ_k f_k` is the change in the mean of `w` over that generation, which Fisher's
discrete-generation theorem `Selection.meanFitness_select_sub` computes as `Var(w) = Var(f)`. All
statements are at a single time `t`, from the densities and their derivatives there.

## References

* J. C. Baez, "The fundamental theorem of natural selection", Entropy 23 (2021) 1436,
  Section 2, Equations (1)–(8) and Theorem 1.
-/

@[expose] public section

open Finset
open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra (ofLV toLV ofLV_none ofLV_some sum_ofLV
  ofLV_pos toLV_pos)
open MathlibExt.Biology.PopulationGenetics.Selection (meanFitness fitnessVariance select
  meanFitness_select_sub sum_select)

namespace Domains.Biology.PopulationGenetics.LotkaVolterraReplicator

variable {ι : Type*} [Fintype ι]

-- The frequencies of positive densities are the replicator coordinates of the densities
-- relative to the reference type `none`.
private theorem frequencies_eq_ofLV {P : Option ι → ℝ} (hP : ∀ k, 0 < P k) :
    (fun k => P k / ∑ j, P j) = ofLV (toLV P) := by
  have h0 : P none ≠ 0 := (hP none).ne'
  have hS : 1 + ∑ j, toLV P j = (∑ k, P k) / P none := by
    rw [Fintype.sum_option]
    simp only [toLV, ← Finset.sum_div]
    field_simp
  funext k
  cases k with
  | none =>
    rw [ofLV_none, hS]
    field_simp
  | some i =>
    rw [ofLV_some, hS]
    simp only [toLV]
    field_simp

private theorem sum_density_pos {P : Option ι → ℝ} (hP : ∀ k, 0 < P k) : 0 < ∑ j, P j :=
  Finset.sum_pos (fun j _ => hP j) Finset.univ_nonempty

-- The frequencies lie in the interior of the simplex.
private theorem sum_frequencies {P : Option ι → ℝ} (hP : ∀ k, 0 < P k) :
    ∑ k, P k / ∑ j, P j = 1 := by
  have h1 : 1 + ∑ j, toLV P j ≠ 0 := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (toLV_pos hP j).le
    linarith
  have h := sum_ofLV h1
  rw [← frequencies_eq_ofLV hP] at h
  exact h

private theorem frequencies_pos {P : Option ι → ℝ} (hP : ∀ k, 0 < P k) (k : Option ι) :
    0 < P k / ∑ j, P j := by
  rw [show P k / ∑ j, P j = ofLV (toLV P) k from congrFun (frequencies_eq_ofLV hP) k]
  exact ofLV_pos (toLV_pos hP) k

-- The frequencies of densities solving the Lotka–Volterra equations at `t` solve the replicator
-- equation there.
private theorem hasDerivAt_frequency {f : (Option ι → ℝ) → Option ι → ℝ} {P : ℝ → Option ι → ℝ}
    {t : ℝ} (hpos : ∀ k, 0 < P t k)
    (hP : ∀ k, HasDerivAt (fun s => P s k) (f (P t) k * P t k) t) (k : Option ι) :
    HasDerivAt (fun s => P s k / ∑ j, P s j)
      ((f (P t) k - meanFitness (fun j => P t j / ∑ i, P t i) (f (P t))) *
        (P t k / ∑ j, P t j)) t := by
  have hS : HasDerivAt (fun s => ∑ j, P s j) (∑ j, f (P t) j * P t j) t :=
    HasDerivAt.fun_sum fun j _ => hP j
  have hS0 : (∑ j, P t j) ≠ 0 := (sum_density_pos hpos).ne'
  convert (hP k).div hS hS0 using 1
  simp only [meanFitness, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp
  rw [show (∑ x, P t x * f (P t) x) = ∑ x, f (P t) x * P t x from
    Finset.sum_congr rfl fun x _ => mul_comm _ _]
  ring

-- The partial change is the variance in fitness: the frequency velocity is one generation of
-- haploid selection with the relative fitnesses `1 + f_k - f̄`, whose mean is `1`, and Fisher's
-- discrete-generation theorem gives the change in their mean over that generation.
private theorem sum_mul_sub_meanFitness {p φ : Option ι → ℝ} (hp : ∑ k, p k = 1) :
    ∑ k, (φ k - meanFitness p φ) * p k * φ k = fitnessVariance p φ := by
  set m := meanFitness p φ with hm
  set w : Option ι → ℝ := fun k => φ k - m + 1 with hwdef
  have hw : meanFitness p w = 1 := by
    simp only [meanFitness, hwdef, mul_add, mul_sub, mul_one, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    rw [← meanFitness, ← hm]
    ring
  have hw0 : meanFitness p w ≠ 0 := by rw [hw]; exact one_ne_zero
  have hsel : ∀ k, select p w k - p k = (φ k - m) * p k := fun k => by
    simp only [select]
    rw [hw, div_one]
    simp only [hwdef]
    ring
  have hfisher := meanFitness_select_sub hp hw0
  rw [hw, div_one] at hfisher
  have hvar : fitnessVariance p w = fitnessVariance p φ := by
    rw [fitnessVariance, fitnessVariance, hw]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hwdef]
    ring
  have hselsum := sum_select hw0
  calc ∑ k, (φ k - m) * p k * φ k
      = ∑ k, (select p w k - p k) * (w k + (m - 1)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hsel k, hwdef]
        ring
    _ = ∑ k, (select p w k * w k - p k * w k) + (m - 1) * ∑ k, (select p w k - p k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = (meanFitness (select p w) w - meanFitness p w) +
        (m - 1) * (∑ k, select p w k - ∑ k, p k) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        rfl
    _ = fitnessVariance p φ := by
        rw [hw, hfisher, hselsum, hp, hvar]
        ring

/-- **Partial-change theorem for Lotka–Volterra replicators.** Let `n ≥ 1` types of replicator
be indexed by `Option ι` (a finite type `ι` and the reference type `none`), with densities
`P s k` at time `s` and fitness functions `f`, the fitness `f P k` of type `k` depending on all
the densities `P`. Let `t` be a time at which every density is positive and the densities solve
the Lotka–Volterra equations `d P_k / dt = f_k(P) P_k`. Put `p_k = P_k / ∑_j P_j`, the mean
fitness `f̄ = ∑_j p_j f_j(P)` and the variance in fitness `Var(f) = ∑_j p_j (f_j(P) - f̄)^2`. Then
at `t` the frequencies obey the replicator equation `ṗ_k = (f_k(P) - f̄) p_k`; the part of the
change in mean fitness due to the changing frequencies is the variance in fitness,
`∑_k ṗ_k f_k(P(t)) = Var(f)`, and `Var(f) ≥ 0`; and when every `s ↦ f_k(P(s))` is differentiable
at `t`, with derivative `g_k`, the mean fitness has the derivative `Var(f) + ∑_k p_k g_k` at `t`,
which equals `Var(f)` exactly when the second (environmental) term `∑_k p_k g_k` vanishes.

Source's version: J. C. Baez, "The fundamental theorem of natural selection", Entropy 23 (2021)
1436, Section 2, Theorem 1: if positive real-valued functions `P_i(t)` obey the Lotka–Volterra
equations `dP_i/dt = f_i(P_1, …, P_n) P_i` for some continuous functions
`f_i : [0, ∞)^n → ℝ`, then `∑_i ṗ_i f_i(P_1(t), …, P_n(t)) = Var(f)`; its proof derives the
replicator equation (6), and Equation (5) writes `df̄/dt` as the sum of this term and
`∑_i p_i d/dt f_i(P_1(t), …, P_n(t))`. -/
theorem lotkaVolterra_replicator_partial_change (f : (Option ι → ℝ) → Option ι → ℝ)
    (P : ℝ → Option ι → ℝ) (t : ℝ) (hpos : ∀ k, 0 < P t k)
    (hP : ∀ k, HasDerivAt (fun s => P s k) (f (P t) k * P t k) t) :
    let p : ℝ → Option ι → ℝ := fun s k => P s k / ∑ j, P s j
    (∀ k, HasDerivAt (fun s => p s k) ((f (P t) k - meanFitness (p t) (f (P t))) * p t k) t) ∧
    ∑ k, deriv (fun s => p s k) t * f (P t) k = fitnessVariance (p t) (f (P t)) ∧
    0 ≤ fitnessVariance (p t) (f (P t)) ∧
    ∀ g : Option ι → ℝ, (∀ k, HasDerivAt (fun s => f (P s) k) (g k) t) →
      HasDerivAt (fun s => meanFitness (p s) (f (P s)))
        (fitnessVariance (p t) (f (P t)) + ∑ k, p t k * g k) t ∧
      (deriv (fun s => meanFitness (p s) (f (P s))) t = fitnessVariance (p t) (f (P t)) ↔
        ∑ k, p t k * g k = 0) := by
  intro p
  have hrep : ∀ k, HasDerivAt (fun s => p s k)
      ((f (P t) k - meanFitness (p t) (f (P t))) * p t k) t :=
    hasDerivAt_frequency hpos hP
  have hsum : ∑ k, p t k = 1 := sum_frequencies hpos
  have hpartial : ∑ k, deriv (fun s => p s k) t * f (P t) k = fitnessVariance (p t) (f (P t)) := by
    simp_rw [fun k => (hrep k).deriv]
    exact sum_mul_sub_meanFitness hsum
  have hmean : ∀ g : Option ι → ℝ, (∀ k, HasDerivAt (fun s => f (P s) k) (g k) t) →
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
  refine ⟨hrep, hpartial, Finset.sum_nonneg fun k _ =>
    mul_nonneg (frequencies_pos hpos k).le (sq_nonneg _), fun g hg => ⟨hmean g hg, ?_⟩⟩
  rw [(hmean g hg).deriv]
  constructor <;> intro h <;> linarith

/-- **Constant fitnesses: the mean fitness grows at the rate of the variance in fitness.** Let
`n ≥ 1` types of replicator be indexed by `Option ι`, with densities `P s k` at time `s` and
constant fitnesses `c k`. Let `t` be a time at which every density is positive and
`d P_k / dt = c_k P_k`. With the frequencies `p_k = P_k / ∑_j P_j`, the mean fitness
`f̄ = ∑_j p_j c_j` has at `t` the derivative `Var(c) = ∑_j p_j (c_j - f̄)^2`, which is
nonnegative.

Source's version: J. C. Baez, "The fundamental theorem of natural selection", Entropy 23 (2021)
1436, Section 2, after Theorem 1: the second term of Equation (5) vanishes when the fitness
functions `f_i` are constant, and then `df̄/dt = Var(f)`, so the mean fitness does not decrease. -/
theorem hasDerivAt_meanFitness_of_const (c : Option ι → ℝ) (P : ℝ → Option ι → ℝ) (t : ℝ)
    (hpos : ∀ k, 0 < P t k) (hP : ∀ k, HasDerivAt (fun s => P s k) (c k * P t k) t) :
    let p : ℝ → Option ι → ℝ := fun s k => P s k / ∑ j, P s j
    HasDerivAt (fun s => meanFitness (p s) c) (fitnessVariance (p t) c) t ∧
      0 ≤ fitnessVariance (p t) c := by
  intro p
  obtain ⟨-, -, hnonneg, hmean⟩ := lotkaVolterra_replicator_partial_change (fun _ => c) P t hpos hP
  refine ⟨?_, hnonneg⟩
  have h := (hmean 0 fun k => hasDerivAt_const t (c k)).1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
  exact h

end Domains.Biology.PopulationGenetics.LotkaVolterraReplicator
