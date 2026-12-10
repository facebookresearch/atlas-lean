/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import MathlibExt.Combinatorics.FixedPointFreeInvolutionWeights
import MathlibExt.Combinatorics.UniformCycleLengthSeries

/-!
# Excedance generating function of fixed-point-free involutions

The weighted exponential generating function for permutations whose cycles all have
length two is the formal exponential of `q * x * u^2 / 2`.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 41.
-/

namespace MetaMathlibExt

private theorem coeff_exp_quadratic {R : Type*} [CommRing R] [Algebra ℚ R]
    (a : R) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.subst (PowerSeries.C a * PowerSeries.X ^ 2) (PowerSeries.exp R)) =
      if 2 ∣ n then ((n / 2).factorial : ℚ)⁻¹ • a ^ (n / 2) else 0 := by
  have hseries :
      PowerSeries.subst (PowerSeries.C a * PowerSeries.X ^ 2) (PowerSeries.exp R) =
        PowerSeries.subst (PowerSeries.X ^ 2) (PowerSeries.rescale a (PowerSeries.exp R)) := by
    rw [PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' a)
        (PowerSeries.HasSubst.X_pow (by decide)),
      PowerSeries.subst_smul (PowerSeries.HasSubst.X_pow (by decide)),
      PowerSeries.subst_X (PowerSeries.HasSubst.X_pow (by decide)),
      PowerSeries.smul_eq_C_mul]
  rw [hseries, PowerSeries.coeff_subst_X_pow (by decide)]
  simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.smul_def, mul_comm]

/-- **Excedance generating function of fixed-point-free involutions.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and $x, q \in R$. For a permutation $\sigma$ write $e(\sigma)$ for the number
of $i$ with $\sigma(i) > i$ and $c(\sigma)$ for its number of cycles, fixed points included.
Summing over the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles have length
exactly $2$, the following identity of formal power series in $u$ over $R$ holds:
$$\sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} \frac{u^n}{n!} = \exp(q x u^2/2).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 41 (`jis-2025-25.5.7-cor-41`). -/
public theorem fixedPointFreeInvolutionEGF_q_eq_exp {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) :
    permExcedanceCycleEGF (IsRCyclePerm 2) x q =
      PowerSeries.subst (PowerSeries.C ((2 : ℚ)⁻¹ • (q * x)) * PowerSeries.X ^ 2)
        (PowerSeries.exp R) := by
  classical
  ext n
  rw [coeff_permExcedanceCycleEGF, coeff_exp_quadratic]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    rw [fixedPointFreeInvolution_excedance_cycle_sum, smul_smul]
    simp only [Nat.mul_div_right k (by decide : 0 < 2), smul_pow, mul_pow, smul_smul]
    congr 1
    · have hf : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
      have hk : (k.factorial : ℚ) ≠ 0 := by positivity
      simp only [inv_pow]
      field_simp
  · have hcount := congrArg (PowerSeries.coeff n) (rCyclePermCountEGF_eq_exp 2 (by decide))
    rw [PowerSeries.coeff_mk, coeff_exp_quadratic, ite_eq_right hd] at hcount
    have he : Finset.univ.filter (IsRCyclePerm 2 n) = ∅ := by
      apply Finset.card_eq_zero.mp
      have hc : ((Finset.univ.filter (IsRCyclePerm 2 n)).card : ℚ) = 0 :=
        (div_eq_zero_iff.mp hcount).resolve_right (by positivity)
      exact_mod_cast hc
    simp [he]

end MetaMathlibExt
