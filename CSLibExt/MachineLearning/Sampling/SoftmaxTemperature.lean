/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sampling.GibbsZeroTemperature
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Temperature limits of the softmax

For real scores `q` on a finite nonempty type `ι` and an inverse temperature `β`, the softmax
weights `exp (β q i) / ∑ j, exp (β q j)` (`Real.softmax`) are the point probabilities of the Gibbs
law of the energy `-q` at temperature `1 / β`.

## Main results

* `tendsto_softmax_mul_atTop`: as `β → ∞` the weights tend to the uniform weights on the maximizers
  of `q`: to `1 / m` at each of the `m` maximizers and to `0` elsewhere.
* `tendsto_softmax_mul_nhds_zero`: as `β → 0` the weights tend to the uniform weights `1 / |ι|`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Sampling

open Filter Topology
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Softmax weights at a large inverse temperature are uniform on the maximizers.** Let `q` be
real scores on a finite nonempty type, let `m` be the number of maximizers of `q`, and let `i` be
a point. As the inverse temperature `β` tends to `∞`, the softmax weight
`exp (β q i) / ∑ j, exp (β q j)` (`Real.softmax`) tends to `1 / m` if `i` maximizes `q`, and to
`0` otherwise.

Source: derived here. -/
theorem tendsto_softmax_mul_atTop (q : ι → ℝ) (i : ι) :
    Tendsto (fun β => Real.softmax (fun j => β * q j) i) atTop
      (𝓝 (if ∀ j, q j ≤ q i then
        ((Finset.univ.filter fun k => ∀ j, q j ≤ q k).card : ℝ)⁻¹ else 0)) := by
  classical
  set V : ι → ℝ := fun j => -q j with hV
  have hmem : ∀ k, k ∈ SimulatedAnnealing.globalMinSet V ↔ ∀ j, q j ≤ q k := fun k => by
    simp only [SimulatedAnnealing.globalMinSet, Set.mem_ofPred_eq, hV, neg_le_neg_iff]
  have hset : SimulatedAnnealing.globalMinSet V =
      ↑(Finset.univ.filter fun k => ∀ j, q j ≤ q k) := by
    ext k
    simp [hmem k]
  -- the Gibbs law of `-q` at temperature `1 / β`
  have hgibbs : ∀ β : ℝ, (SimulatedAnnealing.gibbs V β⁻¹ i).toReal =
      Real.softmax (fun j => β * q j) i := by
    intro β
    have hfun : (fun y => -V y / β⁻¹) = fun j => β * q j := by
      funext y
      simp only [hV, neg_neg, div_inv_eq_mul, mul_comm]
    simp only [SimulatedAnnealing.gibbs, PMF.ofFintype_apply, hfun]
    exact ENNReal.toReal_ofReal (Real.softmax_pos _ _).le
  set L := (SimulatedAnnealing.globalMinSet V).indicator
    (fun _ => ((SimulatedAnnealing.globalMinSet V).ncard : ℝ≥0∞)⁻¹) i with hL
  have hLtop : L ≠ ⊤ := by
    simp only [hL, Set.indicator_apply]
    split_ifs with hi
    · rw [ne_eq, ENNReal.inv_eq_top, Nat.cast_eq_zero]
      exact Set.ncard_ne_zero_of_mem hi
    · exact ENNReal.zero_ne_top
  have hLreal : L.toReal = if ∀ j, q j ≤ q i then
      ((Finset.univ.filter fun k => ∀ j, q j ≤ q k).card : ℝ)⁻¹ else 0 := by
    simp only [hL, Set.indicator_apply, hmem i]
    split_ifs
    · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, hset, Set.ncard_coe_finset]
    · rfl
  have hlim := (ENNReal.tendsto_toReal hLtop).comp
    ((SimulatedAnnealing.tendsto_gibbs_apply V i).comp tendsto_inv_atTop_nhdsGT_zero)
  rw [hLreal] at hlim
  exact hlim.congr fun β => hgibbs β

/-- **Softmax weights at a small inverse temperature are uniform.** Let `q` be real scores on a
finite nonempty type `ι` and let `i` be a point. As the inverse temperature `β` tends to `0`, the
softmax weight `exp (β q i) / ∑ j, exp (β q j)` (`Real.softmax`) tends to `1 / |ι|`.

Source: derived here. -/
theorem tendsto_softmax_mul_nhds_zero (q : ι → ℝ) (i : ι) :
    Tendsto (fun β => Real.softmax (fun j => β * q j) i) (𝓝 0) (𝓝 (Fintype.card ι : ℝ)⁻¹) := by
  have hcont : Continuous fun β : ℝ => Real.softmax (fun j => β * q j) i := by
    simp only [Real.softmax]
    exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).div
      (continuous_finsetSum _ fun j _ => Real.continuous_exp.comp
        (continuous_id.mul continuous_const))
      fun β => (Real.sum_exp_pos _).ne'
  have h0 : Real.softmax (fun j => (0 : ℝ) * q j) i = (Fintype.card ι : ℝ)⁻¹ := by
    simp [Real.softmax]
  rw [← h0]
  exact hcont.tendsto 0

end Cslib.MachineLearning.Sampling
