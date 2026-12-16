/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingChainTransferMatrix
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-field susceptibility of the Ising chain

The magnetic response and integrated zero-field spin correlations of the periodic Ising chain.

## i. Overview

Magnetic moments are one and susceptibility is per spin. The magnetization is
`m(h) = sinh(βh) / √(sinh(βh)² + exp(-4βJ))`, and its zero-field derivative is
`χ = β exp(2βJ)`. With `t = tanh(βJ)`, the infinite-chain correlation sum is defined by
`β (1 + 2 ∑_{r ≥ 1} t^r)`. The function `t^r` is the zero-field infinite-volume two-point
function in the limit clause of `ising_chain_transfer_matrix_solution`.

For `N ≥ 1` and `β > 0`, the sum of the Gibbs two-point averages on a ring is
`β ∑_{r=0}^{N-1} ⟨σ₀σᵣ⟩_N = χ (1-t^N)/(1+t^N)`. The ring convention includes
the self-bond at one site and the doubled bond at two sites. At fixed inverse temperature
the finite correlation sums tend to `χ` as the number of sites tends to infinity.

## ii. Key results

* `hasDerivAt_magnetization_zero`: the field derivative `β exp(2βJ)` at zero.
* `infiniteCorrelationSusceptibility_eq`: `β (1 + 2 ∑_{r ≥ 1} t^r) = χ`.
* `ringCorrelationSusceptibility_eq`: the exact finite-ring Gibbs correlation sum.
* `ringCorrelationSusceptibility_limit`: its fixed-temperature volume limit.

## iii. Table of contents

* A. Thermodynamic magnetic response.
* B. Finite-ring integrated correlations.
* C. Infinite-chain response and correlation sum.
* D. Exact finite-ring correlations and fixed-temperature volume limit.

## iv. References

* [Michael E. Peskin, *Solution of the 1-Dimensional Ising Model*, Physics 212,
  equations (32)–(36), page 5][peskinIsingChain].
* [James H. Taylor, *Susceptibility of the one-dimensional Ising model: is the singularity at
  T = 0 an essential one?* (equations (4), (6), (9), (15)–(17), pp. 3–5)]
  [taylor2020IsingSusceptibility]. The finite correlation-sum form is derived here from
  `ising_chain_transfer_matrix_solution`. Taylor's size-dependent low-temperature regime
  is distinct from the fixed-temperature volume limit.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace StatMech.IsingChain

open WantedExt.Analysis.IsingChainTransferMatrixWanted

/-! ## A. Thermodynamic magnetic response -/

/-- **Thermodynamic zero-field susceptibility per spin.** `χ = ∂m/∂h|_{h=0}` for
`m(h) = sinh(βh) / √(sinh(βh)² + exp(-4βJ))`, at fixed real `β` and `J`. -/
noncomputable def zeroFieldSusceptibility (J β : ℝ) : ℝ :=
  deriv (magnetization J β) 0

/-! ## B. Finite-ring integrated correlations -/

/-- **Finite-ring integrated zero-field correlations per spin.**
`β ∑_{r=0}^{N-1} ⟨σ₀σᵣ⟩_N` for a ring of `N ≥ 1` sites with Gibbs weights
`exp(-β H_N)`, including the one-site self-bond and two-site doubled bond. -/
noncomputable def ringCorrelationSusceptibility (N : ℕ) [NeZero N] (J β : ℝ) : ℝ :=
  β * ∑ r ∈ Finset.range N, gibbsAvg N J β 0
    (fun σ => StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ (r : ZMod N))

/-- **Infinite-chain correlation sum per spin.** `β (1 + 2 ∑_{r ≥ 1} tanh(βJ)^r)`.
The terms use the closed form `tanh(βJ)^r`, which is the zero-field infinite-volume
two-point function at separation `r` in the limit clause of
`ising_chain_transfer_matrix_solution`. The origin contributes one; positive separations
occur on each side of the origin.

Source: [Michael E. Peskin, *Solution of the 1-Dimensional Ising Model*
(equation (36), p. 5)][peskinIsingChain]. -/
noncomputable def infiniteCorrelationSusceptibility (J β : ℝ) : ℝ :=
  β * (1 + 2 * ∑' r : ℕ, reducedCoupling J β ^ (r + 1))

/-- The magnetization per spin `m(h) = sinh(βh) / √(sinh(βh)² + exp(-4βJ))` has
field derivative `β exp(2βJ)` at `h = 0`, for all real `J` and `β`. -/
lemma hasDerivAt_magnetization_zero (J β : ℝ) :
    HasDerivAt (magnetization J β) (β * Real.exp (2 * β * J)) 0 := by
  have hs : HasDerivAt (fun h : ℝ => Real.sinh (β * h)) β 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul β).sinh
  have hrad : HasDerivAt
      (fun h : ℝ => Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J)) 0 0 := by
    simpa using (hs.pow 2).add_const (Real.exp (-4 * β * J))
  have hd : HasDerivAt (fun h : ℝ => Real.sqrt
      (Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J))) 0 0 := by
    simpa using hrad.sqrt (by simp)
  have hroot : Real.sqrt (Real.exp (-4 * β * J)) = Real.exp (-2 * β * J) := by
    have he : Real.exp (-4 * β * J) = Real.exp (-2 * β * J) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [he, Real.sqrt_sq (Real.exp_pos _).le]
  have hden : Real.sqrt (Real.exp (-4 * β * J)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (Real.exp_pos _))
  have h := hs.div hd (by simpa using hden)
  change HasDerivAt (magnetization J β) _ 0 at h
  refine h.congr_deriv ?_
  simp only [mul_zero, Real.sinh_zero, zero_pow (by decide : 2 ≠ 0),
    zero_add, sub_zero]
  rw [hroot]
  calc
    (β * Real.exp (-2 * β * J)) / Real.exp (-2 * β * J) ^ 2 =
        β / Real.exp (-2 * β * J) := by
      field_simp [ne_of_gt (Real.exp_pos (-2 * β * J))]
    _ = β * Real.exp (2 * β * J) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring

/-- The chain's thermodynamic susceptibility per spin is `χ = β exp(2βJ)`.

Source: [James H. Taylor, *Susceptibility of the one-dimensional Ising model: is the
singularity at T = 0 an essential one?* (equation (17), p. 5)]
[taylor2020IsingSusceptibility], with magnetic moment one; the identity for all real
`J` and `β` is derived here from the explicit magnetization. -/
theorem zeroFieldSusceptibility_eq (J β : ℝ) :
    zeroFieldSusceptibility J β = β * Real.exp (2 * β * J) :=
  (hasDerivAt_magnetization_zero J β).deriv

/-- At `β > 0`, the thermodynamic free energy per spin has second field derivative
`-β exp(2βJ)` at `h = 0`, since `∂f/∂h = -m`. -/
lemma hasDerivAt_freeEnergy_fieldDeriv_zero (J β : ℝ) (hβ : 0 < β) :
    HasDerivAt (fun h => deriv (fun h' => freeEnergy J (β, h')) h)
      (-(β * Real.exp (2 * β * J))) 0 := by
  have heq : (fun h => deriv (fun h' => freeEnergy J (β, h')) h) =
      fun h => -magnetization J β h := by
    funext h
    exact ((ising_chain_transfer_matrix_solution.2.2 J h β hβ).2.2.1).deriv
  rw [heq]
  exact (hasDerivAt_magnetization_zero J β).neg

/-- For `t = tanh(βJ)`, the response factor satisfies `(1+t)/(1-t) = exp(2βJ)`. -/
lemma reducedCoupling_response (J β : ℝ) :
    (1 + reducedCoupling J β) / (1 - reducedCoupling J β) = Real.exp (2 * β * J) := by
  have hc := ne_of_gt (Real.cosh_pos (β * J))
  have hcs : Real.cosh (β * J) - Real.sinh (β * J) ≠ 0 := by
    rw [Real.cosh_sub_sinh]
    exact ne_of_gt (Real.exp_pos _)
  have ht : reducedCoupling J β < 1 :=
    lt_of_le_of_lt (le_abs_self _) (Real.abs_tanh_lt_one _)
  have hn := sub_ne_zero.mpr (ne_of_gt ht)
  change (1 + Real.tanh (β * J)) / (1 - Real.tanh (β * J)) = _
  rw [Real.tanh_eq_sinh_div_cosh]
  calc
    (1 + Real.sinh (β * J) / Real.cosh (β * J)) /
        (1 - Real.sinh (β * J) / Real.cosh (β * J)) =
        (Real.cosh (β * J) + Real.sinh (β * J)) /
          (Real.cosh (β * J) - Real.sinh (β * J)) := by
      apply (div_eq_div_iff (by simpa [reducedCoupling, Real.tanh_eq_sinh_div_cosh]
        using hn) hcs).2
      field_simp [hc]
    _ = Real.exp (2 * β * J) := by
      rw [Real.cosh_add_sinh, Real.cosh_sub_sinh, ← Real.exp_sub]
      congr 1
      ring

/-! ## C. Infinite-chain response and correlation sum -/

/-- The geometric series `∑_{r ≥ 1} t^r` has sum `t/(1-t)` for `t = tanh(βJ)`;
it converges absolutely since `|t| < 1` for all real `J` and `β`. -/
lemma hasSum_positive_correlations (J β : ℝ) :
    HasSum (fun r : ℕ => reducedCoupling J β ^ (r + 1))
      (reducedCoupling J β / (1 - reducedCoupling J β)) := by
  have h := (hasSum_geometric_of_abs_lt_one (Real.abs_tanh_lt_one (β * J))).mul_left
    (reducedCoupling J β)
  simpa only [reducedCoupling, pow_succ, div_eq_mul_inv, mul_comm] using h

/-- The closed-form correlation sum `β (1 + 2 ∑_{r ≥ 1} tanh(βJ)^r)` equals
`zeroFieldSusceptibility J β`. The summands are the zero-field infinite-volume two-point
function from the limit clause of `ising_chain_transfer_matrix_solution`.

Source: [James H. Taylor, *Susceptibility of the one-dimensional Ising model: is the
singularity at T = 0 an essential one?* (equations (6), (9), p. 3)]
[taylor2020IsingSusceptibility], per spin with magnetic moment one. The equality for
all real `J` and `β` is derived here by the absolutely convergent geometric series. -/
lemma infiniteCorrelationSusceptibility_eq (J β : ℝ) :
    infiniteCorrelationSusceptibility J β = zeroFieldSusceptibility J β := by
  rw [infiniteCorrelationSusceptibility, (hasSum_positive_correlations J β).tsum_eq,
    zeroFieldSusceptibility_eq]
  have ht : reducedCoupling J β < 1 :=
    lt_of_le_of_lt (le_abs_self _) (Real.abs_tanh_lt_one _)
  have he : 1 + 2 * (reducedCoupling J β / (1 - reducedCoupling J β)) =
      (1 + reducedCoupling J β) / (1 - reducedCoupling J β) := by
    field_simp [sub_ne_zero.mpr (ne_of_gt ht)]
    ring
  rw [he, reducedCoupling_response]

private lemma sum_reversed_powers (t : ℝ) (N : ℕ) :
    ∑ r ∈ Finset.range N, t ^ (N - r) = t * ∑ r ∈ Finset.range N, t ^ r := by
  calc
    ∑ r ∈ Finset.range N, t ^ (N - r) =
        ∑ r ∈ Finset.range N, t ^ ((N - 1 - r) + 1) := by
      apply Finset.sum_congr rfl
      intro r hr
      congr 1
      have := Finset.mem_range.mp hr
      omega
    _ = ∑ r ∈ Finset.range N, t ^ (r + 1) :=
      Finset.sum_range_reflect (fun r => t ^ (r + 1)) N
    _ = t * ∑ r ∈ Finset.range N, t ^ r := by
      simp only [pow_succ, Finset.mul_sum, mul_comm]

private lemma sum_paired_powers (t : ℝ) (ht : t ≠ 1) (N : ℕ) :
    ∑ r ∈ Finset.range N, (t ^ r + t ^ (N - r)) =
      (1 + t) * (1 - t ^ N) / (1 - t) := by
  apply (eq_div_iff (sub_ne_zero.mpr ht.symm)).2
  rw [Finset.sum_add_distrib, sum_reversed_powers, add_mul, mul_assoc]
  simp only [geom_sum_mul_neg]
  ring

/-! ## D. Exact finite-ring correlations and fixed-temperature volume limit -/

/-- **Exact finite-ring integrated correlations.** For `N ≥ 1` and `β > 0`,
`β ∑_{r=0}^{N-1} ⟨σ₀σᵣ⟩_N = β exp(2βJ) (1-t^N)/(1+t^N)` with `t = tanh(βJ)`.
The Gibbs averages include the one-site self-bond and two-site doubled bond.

Source: [James H. Taylor, *Susceptibility of the one-dimensional Ising model: is the
singularity at T = 0 an essential one?* (equations (4), (15)–(16), pp. 3–5)]
[taylor2020IsingSusceptibility], per spin with magnetic moment one. The source computes
the field derivative of the partition function; the correlation-sum form is derived here
from `ising_chain_transfer_matrix_solution`. -/
theorem ringCorrelationSusceptibility_eq (N : ℕ) [NeZero N] (J β : ℝ) (hβ : 0 < β) :
    ringCorrelationSusceptibility N J β = β * Real.exp (2 * β * J) *
      (1 - reducedCoupling J β ^ N) / (1 + reducedCoupling J β ^ N) := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hc := (ising_chain_transfer_matrix_solution.1 N hN J 0 β hβ).2.2.2.2.2
  have ht : reducedCoupling J β ≠ 1 :=
    ne_of_lt (lt_of_le_of_lt (le_abs_self _) (Real.abs_tanh_lt_one _))
  unfold ringCorrelationSusceptibility
  have hsum : (∑ r ∈ Finset.range N, gibbsAvg N J β 0
      (fun σ => StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ (r : ZMod N))) =
      (∑ r ∈ Finset.range N, (reducedCoupling J β ^ r +
        reducedCoupling J β ^ (N - r))) / (1 + reducedCoupling J β ^ N) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    simpa only [zero_add] using hc 0 r (Finset.mem_range.mp hr).le
  rw [hsum, sum_paired_powers _ ht]
  calc
    β * (((1 + reducedCoupling J β) * (1 - reducedCoupling J β ^ N) /
        (1 - reducedCoupling J β)) / (1 + reducedCoupling J β ^ N)) =
        β * ((1 + reducedCoupling J β) / (1 - reducedCoupling J β)) *
          (1 - reducedCoupling J β ^ N) / (1 + reducedCoupling J β ^ N) := by ring
    _ = _ := by rw [reducedCoupling_response]

/-- **Fixed-temperature thermodynamic response limit.** For fixed `J` and `β > 0`,
`β ∑_{r=0}^{N-1} ⟨σ₀σᵣ⟩_N` tends to `χ = β exp(2βJ)` as `N → ∞` through positive
ring sizes.

Source: [Michael E. Peskin, *Solution of the 1-Dimensional Ising Model*
(equations (32)–(36), p. 5)][peskinIsingChain]. The integrated-response limit is derived
here from the finite two-point formula in `ising_chain_transfer_matrix_solution`. -/
theorem ringCorrelationSusceptibility_limit (J β : ℝ) (hβ : 0 < β) :
    Tendsto (fun n : ℕ => ringCorrelationSusceptibility (n + 1) J β)
      atTop (𝓝 (zeroFieldSusceptibility J β)) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (Real.abs_tanh_lt_one (β * J))
  have hp' : Tendsto (fun n : ℕ => reducedCoupling J β ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [reducedCoupling, pow_succ, zero_mul] using hp.mul_const (reducedCoupling J β)
  have hlim : Tendsto (fun n : ℕ => β * Real.exp (2 * β * J) *
      (1 - reducedCoupling J β ^ (n + 1)) / (1 + reducedCoupling J β ^ (n + 1)))
      atTop (𝓝 (β * Real.exp (2 * β * J))) := by
    have hconst : Tendsto (fun _ : ℕ => β * Real.exp (2 * β * J))
        atTop (𝓝 (β * Real.exp (2 * β * J))) := tendsto_const_nhds
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds
    have hraw := (hconst.mul (hone.sub hp')).div (hone.add hp')
      (by norm_num : (1 : ℝ) + 0 ≠ 0)
    change Tendsto (fun n : ℕ => β * Real.exp (2 * β * J) *
      (1 - reducedCoupling J β ^ (n + 1)) / (1 + reducedCoupling J β ^ (n + 1)))
      atTop _ at hraw
    simpa only [sub_zero, add_zero, div_one, mul_one] using hraw
  simpa only [ringCorrelationSusceptibility_eq _ _ _ hβ,
    zeroFieldSusceptibility_eq, sub_zero, add_zero, div_one] using hlim

/-- For every real `J` and `β > 0`, the susceptibility `χ = β exp(2βJ)` is positive. -/
lemma zeroFieldSusceptibility_pos (J β : ℝ) (hβ : 0 < β) :
    0 < zeroFieldSusceptibility J β := by
  rw [zeroFieldSusceptibility_eq]
  exact mul_pos hβ (Real.exp_pos _)

end StatMech.IsingChain
