/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Variance-to-mean ratio and autoregulation of a single gene

For an autonomously expressed gene modelled as a birth-death chain with birth rates `f`
and per-molecule degradation rates `g`, assume `g n > 0` and `f n ≥ 0` for all levels
`n ≥ 1`, and `f 1 > 0`. Write `h = relGrowth f g`, and let `P` be a nonnegative,
normalized stationary distribution with finite mean and variance satisfying the balance
relation `P (n + 1) = P n * h (n + 1) / (n + 1)`. The variance-to-mean ratio `vmr P` is
at least `1` when `h` is nondecreasing on the levels `n ≥ 1` and at most `1` when it is
nonincreasing there; in either case equality holds if and only if `h` is constant on the
levels `n ≥ 1`. Hence `vmr P > 1` forces positive autoregulation at some positive level,
`vmr P < 1` forces negative autoregulation at some positive level, and `vmr P = 1` forces
either constant `h` on the levels `n ≥ 1` or both signs at different positive levels.
All monotonicity, constancy and autoregulation conditions refer only to the levels `n ≥ 1`.

Source: Y. Wang and S. He, "Inference on autoregulation in gene expression with
variance-to-mean ratio", Journal of Mathematical Biology (2023), single-gene
setup (Eq. (1)), Example 1, Lemma 1, Proposition 1 and the proof of Lemma 1,
https://doi.org/10.1007/s00285-023-01924-6, PMCID PMC10154285.
-/

@[expose] public section

namespace WantedExt.Biology.VarianceMeanAutoregulationWanted

open scoped BigOperators

/-- The relative growth rate $h_n = f_n / g_n$ of a single gene, read as $0$ when $g_n = 0$:
$f_n$ is the birth rate from $n - 1$ to $n$ and $g_n$ the per-molecule degradation rate, so
the death rate from $n$ to $n - 1$ is $n g_n$. Only the values at $n \ge 1$ carry the
biological meaning. -/
noncomputable def relGrowth (f g : ℕ → ℝ) : ℕ → ℝ := fun n => f n / g n

/-- The mean $\sum_n n P_n$ of a real sequence $P_n$ on the counts $n = 0, 1, 2, \dots$, such
as the stationary distribution of the mRNA (or protein) count; the series is taken to be $0$
when it does not converge absolutely. -/
noncomputable def statMean (P : ℕ → ℝ) : ℝ := ∑' (n : ℕ), (n : ℝ) * P n

/-- The variance $\sum_n (n - \mu)^2 P_n$ of a real sequence $P_n$ on the counts, where
$\mu = \sum_n n P_n$ is its mean; the series is taken to be $0$ when it does not converge
absolutely. -/
noncomputable def statVariance (P : ℕ → ℝ) : ℝ :=
  ∑' (n : ℕ), (((n : ℝ) - statMean P) ^ 2 * P n)

/-- The variance-to-mean ratio $\mathrm{VMR} = \mathrm{Var} / \mathbb E$ of a real sequence
$P_n$ on the counts, its variance divided by its mean, read as $0$ when the mean is $0$. -/
noncomputable def vmr (P : ℕ → ℝ) : ℝ := statVariance P / statMean P

/-- The relative growth rate is nonnegative on positive levels. -/
private theorem growth_nonneg (f g : ℕ → ℝ) (hg : ∀ n, 0 < g (n + 1))
    (hf : ∀ n, 0 ≤ f (n + 1)) (n : ℕ) : 0 ≤ relGrowth f g (n + 1) :=
  div_nonneg (hf n) (hg n).le

/-- The relative growth rate is positive at level one. -/
private theorem growth_one_pos (f g : ℕ → ℝ) (hg : ∀ n, 0 < g (n + 1))
    (hf1 : 0 < f 1) : 0 < relGrowth f g 1 :=
  div_pos hf1 (hg 0)

/-- The stationary mass at zero is positive, since otherwise every mass vanishes. -/
private theorem statP0_pos (f g P : ℕ → ℝ) (hP_nonneg : ∀ n, 0 ≤ P n)
    (hP_sum : ∑' n, P n = 1)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ)) :
    0 < P 0 := by
  by_contra h
  push Not at h
  have hP0 : P 0 = 0 := le_antisymm h (hP_nonneg 0)
  have hall : ∀ n, P n = 0 := by
    intro n
    induction n with
    | zero => exact hP0
    | succ n ih => rw [hP_bal n, ih, zero_mul, zero_div]
  have hsum : (∑' n, P n) = ∑' (_ : ℕ), (0 : ℝ) := tsum_congr hall
  rw [hsum, tsum_zero] at hP_sum
  exact zero_ne_one hP_sum

/-- The stationary mass at one is positive. -/
private theorem statP1_pos (f g P : ℕ → ℝ) (hg : ∀ n, 0 < g (n + 1))
    (hf1 : 0 < f 1) (hP0 : 0 < P 0)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ)) :
    0 < P 1 := by
  have h1p : 0 < relGrowth f g (0 + 1) := growth_one_pos f g hg hf1
  have hcast : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos 0
  change 0 < P (0 + 1)
  rw [hP_bal 0]
  exact div_pos (mul_pos hP0 h1p) hcast

/-- The stationary distribution is summable, dominated by the summable mean series. -/
private theorem summable_statP (P : ℕ → ℝ) (hP_nonneg : ∀ n, 0 ≤ P n)
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n)) : Summable P := by
  have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * P (n + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) * P n) 1).mpr hMean
  have htail : Summable (fun n : ℕ => P (n + 1)) := by
    apply Summable.of_nonneg_of_le (fun n => hP_nonneg (n + 1)) _ hshift
    intro n
    apply le_mul_of_one_le_left (hP_nonneg (n + 1)) _
    exact_mod_cast Nat.le_add_left 1 n
  exact (summable_nat_add_iff (f := P) 1).mp htail

/-- The balance relation cleared of denominators. -/
private theorem balance_mul (f g P : ℕ → ℝ)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (n : ℕ) : ((n + 1 : ℕ) : ℝ) * P (n + 1) = relGrowth f g (n + 1) * P n := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have h := (eq_div_iff hpos.ne').mp (hP_bal n)
  rw [mul_comm (((n + 1 : ℕ)) : ℝ) (P (n + 1)), mul_comm (relGrowth f g (n + 1)) (P n)]
  exact h

/-- The expected relative growth rate series is summable. -/
private theorem summable_growthP (f g P : ℕ → ℝ)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n)) :
    Summable (fun n : ℕ => relGrowth f g (n + 1) * P n) := by
  have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * P (n + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) * P n) 1).mpr hMean
  exact (summable_congr (fun n => balance_mul f g P hP_bal n)).mp hshift

/-- The mean equals the expected relative growth rate. -/
private theorem mean_eq (f g P : ℕ → ℝ)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n)) :
    statMean P = ∑' n, relGrowth f g (n + 1) * P n := by
  have h2 := hMean.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_mul, zero_add] at h2
  have h3 : (∑' b, (((b + 1 : ℕ)) : ℝ) * P (b + 1))
      = ∑' n, relGrowth f g (n + 1) * P n :=
    tsum_congr (fun n => balance_mul f g P hP_bal n)
  calc statMean P = ∑' (b : ℕ), (b : ℝ) * P b := rfl
    _ = ∑' b, (((b + 1 : ℕ)) : ℝ) * P (b + 1) := h2
    _ = ∑' n, relGrowth f g (n + 1) * P n := h3

/-- The falling-factorial moment series is summable. -/
private theorem xm1_summable (P : ℕ → ℝ)
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n))
    (hSecond : Summable (fun n : ℕ => (n : ℝ) ^ 2 * P n)) :
    Summable (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * P n) := by
  have hcongr : (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * P n)
      = (fun n : ℕ => (n : ℝ) ^ 2 * P n - (n : ℝ) * P n) := by
    funext n
    ring
  rw [hcongr]
  exact hSecond.sub hMean

/-- The shifted falling-factorial term in terms of the relative growth rate. -/
private theorem shiftXM1_term (f g P : ℕ → ℝ)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (n : ℕ) : ((n + 1 : ℕ) : ℝ) * ((((n + 1 : ℕ)) : ℝ) - 1) * P (n + 1)
    = relGrowth f g (n + 1) * (n : ℝ) * P n := by
  have hbal := balance_mul f g P hP_bal n
  have hcast : ((((n + 1 : ℕ)) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
  calc (((n + 1 : ℕ)) : ℝ) * ((((n + 1 : ℕ)) : ℝ) - 1) * P (n + 1)
      = ((((n + 1 : ℕ)) : ℝ) - 1) * ((((n + 1 : ℕ)) : ℝ) * P (n + 1)) := by ring
    _ = (n : ℝ) * (relGrowth f g (n + 1) * P n) := by rw [hcast, hbal]
    _ = relGrowth f g (n + 1) * (n : ℝ) * P n := by ring

/-- The growth-weighted first-moment series is summable. -/
private theorem summable_growthNP (f g P : ℕ → ℝ)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n))
    (hSecond : Summable (fun n : ℕ => (n : ℝ) ^ 2 * P n)) :
    Summable (fun n : ℕ => relGrowth f g (n + 1) * (n : ℝ) * P n) := by
  have hE := xm1_summable P hMean hSecond
  have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ)
      * ((((n + 1 : ℕ)) : ℝ) - 1) * P (n + 1)) :=
    (summable_nat_add_iff
      (f := fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * P n) 1).mpr hE
  exact (summable_congr (fun n => shiftXM1_term f g P hP_bal n)).mp hshift

/-- The falling-factorial moment equals the growth-weighted first moment. -/
private theorem xm1_eq (f g P : ℕ → ℝ)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n))
    (hSecond : Summable (fun n : ℕ => (n : ℝ) ^ 2 * P n)) :
    (∑' (n : ℕ), (n : ℝ) * ((n : ℝ) - 1) * P n)
      = ∑' n, relGrowth f g (n + 1) * (n : ℝ) * P n := by
  have hE := xm1_summable P hMean hSecond
  have hshift := hE.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_mul, zero_add] at hshift
  rw [hshift]
  exact tsum_congr (fun n => shiftXM1_term f g P hP_bal n)

/-- The stationary mean is positive. -/
private theorem mean_pos (f g P : ℕ → ℝ) (hg : ∀ n, 0 < g (n + 1))
    (hf1 : 0 < f 1) (hP_nonneg : ∀ n, 0 ≤ P n) (hP_sum : ∑' n, P n = 1)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n)) : 0 < statMean P := by
  have hP0 : 0 < P 0 := statP0_pos f g P hP_nonneg hP_sum hP_bal
  have hP1 : 0 < P 1 := statP1_pos f g P hg hf1 hP0 hP_bal
  have hnonneg : ∀ n : ℕ, 0 ≤ (n : ℝ) * P n :=
    fun n => mul_nonneg (Nat.cast_nonneg n) (hP_nonneg n)
  have hle : ((1 : ℕ) : ℝ) * P 1 ≤ ∑' (n : ℕ), (n : ℝ) * P n :=
    hMean.le_tsum 1 (fun j _ => hnonneg j)
  have h1pos : (0 : ℝ) < ((1 : ℕ) : ℝ) * P 1 := by
    rw [Nat.cast_one, one_mul]
    exact hP1
  calc (0 : ℝ) < ((1 : ℕ) : ℝ) * P 1 := h1pos
    _ ≤ ∑' (n : ℕ), (n : ℝ) * P n := hle
    _ = statMean P := rfl

/-- The variance in terms of the second moment and the mean. -/
private theorem var_eq (P : ℕ → ℝ) (hP_nonneg : ∀ n, 0 ≤ P n)
    (hP_sum : ∑' n, P n = 1) (hMean : Summable (fun n : ℕ => (n : ℝ) * P n))
    (hSecond : Summable (fun n : ℕ => (n : ℝ) ^ 2 * P n)) :
    statVariance P = (∑' (n : ℕ), (n : ℝ) ^ 2 * P n) - (statMean P) ^ 2 := by
  have hPsum : Summable P := summable_statP P hP_nonneg hMean
  have hexp : ∀ n : ℕ, (((n : ℝ) - statMean P) ^ 2 * P n)
      = ((n : ℝ) ^ 2 * P n - (2 * statMean P) * ((n : ℝ) * P n)
        + (statMean P) ^ 2 * P n) := by
    intro n
    ring
  have h2μ : Summable (fun n : ℕ => (2 * statMean P) * ((n : ℝ) * P n)) :=
    Summable.mul_left (2 * statMean P) hMean
  have hμ2 : Summable (fun n : ℕ => (statMean P) ^ 2 * P n) :=
    Summable.mul_left ((statMean P) ^ 2) hPsum
  have hsub := hSecond.sub h2μ
  have e2 : (∑' (n : ℕ), ((n : ℝ) ^ 2 * P n - (2 * statMean P) * ((n : ℝ) * P n)))
      = (∑' (n : ℕ), (n : ℝ) ^ 2 * P n) - (2 * statMean P) * (∑' (n : ℕ), (n : ℝ) * P n) := by
    have h := hSecond.tsum_sub h2μ
    rw [tsum_mul_left] at h
    exact h
  have e3 : (∑' n, (statMean P) ^ 2 * P n) = (statMean P) ^ 2 * 1 := by
    rw [tsum_mul_left, hP_sum]
  have e1 : (∑' (n : ℕ), ((n : ℝ) ^ 2 * P n - (2 * statMean P) * ((n : ℝ) * P n)
      + (statMean P) ^ 2 * P n))
      = (∑' (n : ℕ), ((n : ℝ) ^ 2 * P n - (2 * statMean P) * ((n : ℝ) * P n)))
        + (∑' n, (statMean P) ^ 2 * P n) :=
    hsub.tsum_add hμ2
  have h0 : statVariance P
      = ∑' (n : ℕ), ((n : ℝ) ^ 2 * P n - (2 * statMean P) * ((n : ℝ) * P n)
        + (statMean P) ^ 2 * P n) :=
    tsum_congr hexp
  rw [h0, e1, e2, e3]
  have hμ : (∑' (n : ℕ), (n : ℝ) * P n) = statMean P := rfl
  rw [hμ]
  ring

/-- The second moment in terms of the growth-weighted first moment and the mean. -/
private theorem sqmean_eq (f g P : ℕ → ℝ)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n))
    (hSecond : Summable (fun n : ℕ => (n : ℝ) ^ 2 * P n)) :
    (∑' (n : ℕ), (n : ℝ) ^ 2 * P n)
      = (∑' n, relGrowth f g (n + 1) * (n : ℝ) * P n) + statMean P := by
  have hE : (∑' (n : ℕ), (n : ℝ) * ((n : ℝ) - 1) * P n)
      = (∑' (n : ℕ), (n : ℝ) ^ 2 * P n) - statMean P := by
    have hsub := hSecond.tsum_sub hMean
    have hcongr : (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * P n)
        = (fun n : ℕ => (n : ℝ) ^ 2 * P n - (n : ℝ) * P n) := by
      funext n
      ring
    rw [hcongr]
    exact hsub
  have hS := xm1_eq f g P hP_bal hMean hSecond
  linarith [hE, hS]

/-- The symmetrized pair sum is summable and equals twice the covariance term. -/
private theorem pair_master (f g P : ℕ → ℝ) (hg : ∀ n, 0 < g (n + 1))
    (hf : ∀ n, 0 ≤ f (n + 1)) (hP_nonneg : ∀ n, 0 ≤ P n) (hP_sum : ∑' n, P n = 1)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n))
    (hSecond : Summable (fun n : ℕ => (n : ℝ) ^ 2 * P n)) :
    Summable (fun p : ℕ × ℕ => P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
      - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ)))) ∧
    (∑' (p : ℕ × ℕ), P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
      - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ))))
      = 2 * ((∑' n, relGrowth f g (n + 1) * (n : ℝ) * P n) - (statMean P) ^ 2) := by
  have hnn := growth_nonneg f g hg hf
  have hPsum := summable_statP P hP_nonneg hMean
  have hA := summable_growthP f g P hP_bal hMean
  have hS := summable_growthNP f g P hP_bal hMean hSecond
  have s1 : Summable (fun p : ℕ × ℕ =>
      (relGrowth f g (p.1 + 1) * (p.1 : ℝ) * P p.1) * P p.2) :=
    hS.mul_of_nonneg hPsum
      (fun n => mul_nonneg (mul_nonneg (hnn n) (Nat.cast_nonneg n)) (hP_nonneg n))
      hP_nonneg
  have s2 : Summable (fun p : ℕ × ℕ =>
      (relGrowth f g (p.1 + 1) * P p.1) * ((p.2 : ℝ) * P p.2)) :=
    hA.mul_of_nonneg hMean (fun n => mul_nonneg (hnn n) (hP_nonneg n))
      (fun n => mul_nonneg (Nat.cast_nonneg n) (hP_nonneg n))
  have s3 : Summable (fun p : ℕ × ℕ =>
      ((p.1 : ℝ) * P p.1) * (relGrowth f g (p.2 + 1) * P p.2)) :=
    hMean.mul_of_nonneg hA (fun n => mul_nonneg (Nat.cast_nonneg n) (hP_nonneg n))
      (fun n => mul_nonneg (hnn n) (hP_nonneg n))
  have s4 : Summable (fun p : ℕ × ℕ =>
      P p.1 * (relGrowth f g (p.2 + 1) * (p.2 : ℝ) * P p.2)) :=
    hPsum.mul_of_nonneg hS hP_nonneg
      (fun n => mul_nonneg (mul_nonneg (hnn n) (Nat.cast_nonneg n)) (hP_nonneg n))
  have v1 : (∑' (p : ℕ × ℕ), (relGrowth f g (p.1 + 1) * (p.1 : ℝ) * P p.1) * P p.2)
      = (∑' n, relGrowth f g (n + 1) * (n : ℝ) * P n) * 1 := by
    have t := hS.tsum_mul_tsum hPsum s1
    rw [hP_sum] at t
    exact t.symm
  have mA : (∑' n, relGrowth f g (n + 1) * P n) = statMean P :=
    (mean_eq f g P hP_bal hMean).symm
  have mμ : (∑' (n : ℕ), (n : ℝ) * P n) = statMean P := rfl
  have v2 : (∑' (p : ℕ × ℕ), (relGrowth f g (p.1 + 1) * P p.1) * ((p.2 : ℝ) * P p.2))
      = statMean P * statMean P := by
    have t := hA.tsum_mul_tsum hMean s2
    rw [mA, mμ] at t
    exact t.symm
  have v3 : (∑' (p : ℕ × ℕ), ((p.1 : ℝ) * P p.1) * (relGrowth f g (p.2 + 1) * P p.2))
      = statMean P * statMean P := by
    have t := hMean.tsum_mul_tsum hA s3
    rw [mμ, mA] at t
    exact t.symm
  have v4 : (∑' (p : ℕ × ℕ), P p.1 * (relGrowth f g (p.2 + 1) * (p.2 : ℝ) * P p.2))
      = 1 * (∑' n, relGrowth f g (n + 1) * (n : ℝ) * P n) := by
    have t := hPsum.tsum_mul_tsum hS s4
    rw [hP_sum] at t
    exact t.symm
  have hFterm : ∀ p : ℕ × ℕ, P p.1 * P p.2
      * ((relGrowth f g (p.1 + 1) - relGrowth f g (p.2 + 1))
        * ((p.1 : ℝ) - (p.2 : ℝ)))
      = (relGrowth f g (p.1 + 1) * (p.1 : ℝ) * P p.1) * P p.2
        - (relGrowth f g (p.1 + 1) * P p.1) * ((p.2 : ℝ) * P p.2)
        - ((p.1 : ℝ) * P p.1) * (relGrowth f g (p.2 + 1) * P p.2)
        + P p.1 * (relGrowth f g (p.2 + 1) * (p.2 : ℝ) * P p.2) := by
    intro p
    ring
  have g3 : (∑' (p : ℕ × ℕ), ((relGrowth f g (p.1 + 1) * (p.1 : ℝ) * P p.1) * P p.2
      - (relGrowth f g (p.1 + 1) * P p.1) * ((p.2 : ℝ) * P p.2)))
      = (∑' (p : ℕ × ℕ), (relGrowth f g (p.1 + 1) * (p.1 : ℝ) * P p.1) * P p.2)
        - (∑' (p : ℕ × ℕ), (relGrowth f g (p.1 + 1) * P p.1) * ((p.2 : ℝ) * P p.2)) :=
    s1.tsum_sub s2
  have g2 : (∑' (p : ℕ × ℕ), ((relGrowth f g (p.1 + 1) * (p.1 : ℝ) * P p.1) * P p.2
      - (relGrowth f g (p.1 + 1) * P p.1) * ((p.2 : ℝ) * P p.2)
      - ((p.1 : ℝ) * P p.1) * (relGrowth f g (p.2 + 1) * P p.2)))
      = (∑' (p : ℕ × ℕ), ((relGrowth f g (p.1 + 1) * (p.1 : ℝ) * P p.1) * P p.2
        - (relGrowth f g (p.1 + 1) * P p.1) * ((p.2 : ℝ) * P p.2)))
        - (∑' (p : ℕ × ℕ), ((p.1 : ℝ) * P p.1) * (relGrowth f g (p.2 + 1) * P p.2)) :=
    (s1.sub s2).tsum_sub s3
  have g1 : (∑' (p : ℕ × ℕ), ((relGrowth f g (p.1 + 1) * (p.1 : ℝ) * P p.1) * P p.2
      - (relGrowth f g (p.1 + 1) * P p.1) * ((p.2 : ℝ) * P p.2)
      - ((p.1 : ℝ) * P p.1) * (relGrowth f g (p.2 + 1) * P p.2)
      + P p.1 * (relGrowth f g (p.2 + 1) * (p.2 : ℝ) * P p.2)))
      = (∑' (p : ℕ × ℕ), ((relGrowth f g (p.1 + 1) * (p.1 : ℝ) * P p.1) * P p.2
        - (relGrowth f g (p.1 + 1) * P p.1) * ((p.2 : ℝ) * P p.2)
        - ((p.1 : ℝ) * P p.1) * (relGrowth f g (p.2 + 1) * P p.2)))
        + (∑' (p : ℕ × ℕ), P p.1 * (relGrowth f g (p.2 + 1) * (p.2 : ℝ) * P p.2)) :=
    ((s1.sub s2).sub s3).tsum_add s4
  refine ⟨?_, ?_⟩
  · have h := ((s1.sub s2).sub s3).add s4
    exact (summable_congr hFterm).mpr h
  · calc (∑' (p : ℕ × ℕ), P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
        - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ))))
        = (∑' (p : ℕ × ℕ), ((relGrowth f g (p.1 + 1) * (p.1 : ℝ) * P p.1) * P p.2
          - (relGrowth f g (p.1 + 1) * P p.1) * ((p.2 : ℝ) * P p.2)
          - ((p.1 : ℝ) * P p.1) * (relGrowth f g (p.2 + 1) * P p.2)
          + P p.1 * (relGrowth f g (p.2 + 1) * (p.2 : ℝ) * P p.2))) :=
        tsum_congr hFterm
      _ = (∑' (p : ℕ × ℕ), (relGrowth f g (p.1 + 1) * (p.1 : ℝ) * P p.1) * P p.2)
          - (∑' (p : ℕ × ℕ), (relGrowth f g (p.1 + 1) * P p.1) * ((p.2 : ℝ) * P p.2))
          - (∑' (p : ℕ × ℕ), ((p.1 : ℝ) * P p.1) * (relGrowth f g (p.2 + 1) * P p.2))
          + (∑' (p : ℕ × ℕ), P p.1 * (relGrowth f g (p.2 + 1) * (p.2 : ℝ) * P p.2)) := by
        rw [g1, g2, g3]
      _ = 2 * ((∑' n, relGrowth f g (n + 1) * (n : ℝ) * P n)
          - (statMean P) ^ 2) := by
        rw [v1, v2, v3, v4]
        ring

/-- Each pair term is nonnegative when the relative growth rate is nondecreasing. -/
private theorem pair_nonneg (f g P : ℕ → ℝ) (hP_nonneg : ∀ n, 0 ≤ P n)
    (hmono : ∀ n, relGrowth f g (n + 1) ≤ relGrowth f g (n + 2))
    (p : ℕ × ℕ) : 0 ≤ P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
      - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ))) := by
  have hmono' : Monotone (fun n => relGrowth f g (n + 1)) :=
    monotone_nat_of_le_succ (f := fun n => relGrowth f g (n + 1)) hmono
  have hPP : 0 ≤ P p.1 * P p.2 := mul_nonneg (hP_nonneg p.1) (hP_nonneg p.2)
  apply mul_nonneg hPP _
  by_cases hle : p.1 ≤ p.2
  · have ha : relGrowth f g (p.1 + 1) ≤ relGrowth f g (p.2 + 1) := hmono' hle
    have hc : (p.1 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_le.mpr hle
    have h1 : relGrowth f g (p.1 + 1) - relGrowth f g (p.2 + 1) ≤ 0 :=
      sub_nonpos.mpr ha
    have h2 : (p.1 : ℝ) - (p.2 : ℝ) ≤ 0 := sub_nonpos.mpr hc
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  · have hlt : p.2 < p.1 := lt_of_not_ge hle
    have ha : relGrowth f g (p.2 + 1) ≤ relGrowth f g (p.1 + 1) := hmono' hlt.le
    have hc : (p.2 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_le.mpr hlt.le
    have h1 : 0 ≤ relGrowth f g (p.1 + 1) - relGrowth f g (p.2 + 1) :=
      sub_nonneg.mpr ha
    have h2 : 0 ≤ (p.1 : ℝ) - (p.2 : ℝ) := sub_nonneg.mpr hc
    exact mul_nonneg h1 h2

/-- Each pair term is nonpositive when the relative growth rate is nonincreasing. -/
private theorem pair_nonpos (f g P : ℕ → ℝ) (hP_nonneg : ∀ n, 0 ≤ P n)
    (hmono : ∀ n, relGrowth f g (n + 2) ≤ relGrowth f g (n + 1))
    (p : ℕ × ℕ) : P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
      - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ))) ≤ 0 := by
  have hanti : Antitone (fun n => relGrowth f g (n + 1)) :=
    antitone_nat_of_succ_le (f := fun n => relGrowth f g (n + 1)) hmono
  have hPP : 0 ≤ P p.1 * P p.2 := mul_nonneg (hP_nonneg p.1) (hP_nonneg p.2)
  apply mul_nonpos_of_nonneg_of_nonpos hPP _
  by_cases hle : p.1 ≤ p.2
  · have ha : relGrowth f g (p.2 + 1) ≤ relGrowth f g (p.1 + 1) := hanti hle
    have hc : (p.1 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_le.mpr hle
    have h1 : 0 ≤ relGrowth f g (p.1 + 1) - relGrowth f g (p.2 + 1) :=
      sub_nonneg.mpr ha
    have h2 : (p.1 : ℝ) - (p.2 : ℝ) ≤ 0 := sub_nonpos.mpr hc
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  · have hlt : p.2 < p.1 := lt_of_not_ge hle
    have ha : relGrowth f g (p.1 + 1) ≤ relGrowth f g (p.2 + 1) := hanti hlt.le
    have hc : (p.2 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_le.mpr hlt.le
    have h1 : relGrowth f g (p.1 + 1) - relGrowth f g (p.2 + 1) ≤ 0 :=
      sub_nonpos.mpr ha
    have h2 : 0 ≤ (p.1 : ℝ) - (p.2 : ℝ) := sub_nonneg.mpr hc
    exact mul_nonpos_of_nonpos_of_nonneg h1 h2

/-- A summable nonnegative family summing to zero vanishes everywhere. -/
private theorem allzero_of_nonneg (F : ℕ × ℕ → ℝ) (sF : Summable F)
    (hsign : ∀ p, 0 ≤ F p) (hT : ∑' p, F p = 0) : ∀ p, F p = 0 :=
  fun p => congrFun ((hasSum_zero_iff_of_nonneg hsign).mp (hT ▸ sF.hasSum)) p

/-- A summable nonpositive family summing to zero vanishes everywhere. -/
private theorem allzero_of_nonpos (F : ℕ × ℕ → ℝ) (sF : Summable F)
    (hsign : ∀ p, F p ≤ 0) (hT : ∑' p, F p = 0) : ∀ p, F p = 0 := by
  have hN : Summable (fun p => -F p) := sF.neg
  have hsignN : ∀ p, 0 ≤ -F p := fun p => neg_nonneg.mpr (hsign p)
  have hTN : (∑' p, -F p) = 0 := by rw [tsum_neg, hT, neg_zero]
  have h := allzero_of_nonneg (fun p => -F p) hN hsignN hTN
  intro p
  have hp := h p
  simpa using hp

/-- Vanishing pair terms force every stationary mass positive and growth constant. -/
private theorem const_of_pair_zero (f g P : ℕ → ℝ) (hg : ∀ n, 0 < g (n + 1))
    (hf1 : 0 < f 1) (hP_nonneg : ∀ n, 0 ≤ P n) (hP_sum : ∑' n, P n = 1)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hall0 : ∀ p : ℕ × ℕ, P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
      - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ))) = 0) :
    ∃ c, ∀ n, relGrowth f g (n + 1) = c := by
  have hP0 : 0 < P 0 := statP0_pos f g P hP_nonneg hP_sum hP_bal
  have hP1 : 0 < P 1 := statP1_pos f g P hg hf1 hP0 hP_bal
  have h1p : 0 < relGrowth f g 1 := growth_one_pos f g hg hf1
  have hPs : ∀ n, 0 < P (n + 1) := by
    intro n
    induction n with
    | zero => exact hP1
    | succ n ih =>
      have hpair : P 0 * P (n + 1)
          * ((relGrowth f g (0 + 1) - relGrowth f g ((n + 1) + 1))
            * ((((0 : ℕ)) : ℝ) - (((n + 1 : ℕ)) : ℝ))) = 0 :=
        hall0 (0, n + 1)
      have hPP : P 0 * P (n + 1) ≠ 0 := (mul_pos hP0 ih).ne'
      have hpos : (0 : ℝ) < (((n + 1 : ℕ)) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hcast : ((((0 : ℕ)) : ℝ) - (((n + 1 : ℕ)) : ℝ)) ≠ 0 := by
        rw [Nat.cast_zero, zero_sub]
        exact neg_ne_zero.mpr hpos.ne'
      have h1 : (relGrowth f g (0 + 1) - relGrowth f g ((n + 1) + 1))
          * ((((0 : ℕ)) : ℝ) - (((n + 1 : ℕ)) : ℝ)) = 0 :=
        (mul_eq_zero.mp hpair).resolve_left hPP
      have h2 : relGrowth f g (0 + 1) - relGrowth f g ((n + 1) + 1) = 0 :=
        (mul_eq_zero.mp h1).resolve_right hcast
      have hh : 0 < relGrowth f g ((n + 1) + 1) := by
        have e : relGrowth f g ((n + 1) + 1) = relGrowth f g 1 :=
          (sub_eq_zero.mp h2).symm
        rw [e]
        exact h1p
      have hbal := hP_bal (n + 1)
      rw [hbal]
      exact div_pos (mul_pos ih hh) (by exact_mod_cast Nat.succ_pos (n + 1))
  have hPpos : ∀ n, 0 < P n := by
    intro n
    cases n with
    | zero => exact hP0
    | succ n => exact hPs n
  refine ⟨relGrowth f g 1, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    rfl
  · have hpair : P 0 * P n
        * ((relGrowth f g (0 + 1) - relGrowth f g (n + 1))
          * ((((0 : ℕ)) : ℝ) - (((n : ℕ)) : ℝ))) = 0 :=
      hall0 (0, n)
    have hPP : P 0 * P n ≠ 0 := (mul_pos hP0 (hPpos n)).ne'
    have hpos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hcast : ((((0 : ℕ)) : ℝ) - (((n : ℕ)) : ℝ)) ≠ 0 := by
      rw [Nat.cast_zero, zero_sub]
      exact neg_ne_zero.mpr hpos.ne'
    have h1 : (relGrowth f g (0 + 1) - relGrowth f g (n + 1))
        * ((((0 : ℕ)) : ℝ) - (((n : ℕ)) : ℝ)) = 0 :=
      (mul_eq_zero.mp hpair).resolve_left hPP
    have h2 : relGrowth f g (0 + 1) - relGrowth f g (n + 1) = 0 :=
      (mul_eq_zero.mp h1).resolve_right hcast
    exact (sub_eq_zero.mp h2).symm

/-- **Variance-to-mean ratio and autoregulation of a single gene.**
Let `X` be the mRNA (or protein) count of an autonomously expressed gene,
modelled as a birth-death chain with birth rates `f n ≥ 0` (from `n - 1` to `n`)
and per-molecule degradation rates `g n > 0`, with `f 1 > 0`, and let
`P` be a stationary distribution with finite mean and variance, so
`P n = P (n - 1) * h n / n` with `h = relGrowth f g`.
The gene has positive (negative) autoregulation if `h (n+1) > h n`
(`h (n+1) < h n`) for some `n ≥ 1`.

*Lemma.* If `h` is nondecreasing on positive levels then `VMR ≥ 1`; if `h` is
nonincreasing then `VMR ≤ 1`; in either case equality holds iff `h` is constant.
*Proposition.* Hence `VMR > 1` implies positive autoregulation at some level,
`VMR < 1` implies negative autoregulation at some level, and `VMR = 1` means
either no autoregulation or both signs at different levels. Only positivity of
`g` is used; no shape assumption on the degradation rates is needed.
For constant `h` the stationary law is Poisson (background fact, not stated).

Finite mean and variance are rendered as summability of `n * P n` and
`n^2 * P n`; monotonicity, constancy and autoregulation are indexed by
`∀/∃ n, ... (n+1) ... (n+2)` so only positive levels are constrained.

Source: Y. Wang and S. He, "Inference on autoregulation in gene expression with
variance-to-mean ratio", Journal of Mathematical Biology (2023), single-gene
setup (Eq. (1)), Example 1, Lemma 1, Proposition 1 and the proof of Lemma 1,
https://doi.org/10.1007/s00285-023-01924-6, PMCID PMC10154285. -/
public theorem vmr_autoregulation (f g P : ℕ → ℝ)
    (hg : ∀ n, 0 < g (n + 1))
    (hf : ∀ n, 0 ≤ f (n + 1))
    (hf1 : 0 < f 1)
    (hP_nonneg : ∀ n, 0 ≤ P n)
    (hP_sum : ∑' n, P n = 1)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n))
    (hSecond : Summable (fun n : ℕ => (n : ℝ) ^ 2 * P n)) :
    ((∀ n, relGrowth f g (n + 1) ≤ relGrowth f g (n + 2)) → 1 ≤ vmr P) ∧
    ((∀ n, relGrowth f g (n + 2) ≤ relGrowth f g (n + 1)) → vmr P ≤ 1) ∧
    ((∀ n, relGrowth f g (n + 1) ≤ relGrowth f g (n + 2)) →
      (vmr P = 1 ↔ ∃ c, ∀ n, relGrowth f g (n + 1) = c)) ∧
    ((∀ n, relGrowth f g (n + 2) ≤ relGrowth f g (n + 1)) →
      (vmr P = 1 ↔ ∃ c, ∀ n, relGrowth f g (n + 1) = c)) ∧
    (1 < vmr P → ∃ n, relGrowth f g (n + 1) < relGrowth f g (n + 2)) ∧
    (vmr P < 1 → ∃ n, relGrowth f g (n + 2) < relGrowth f g (n + 1)) ∧
    (vmr P = 1 → (∃ c, ∀ n, relGrowth f g (n + 1) = c) ∨
      ((∃ n, relGrowth f g (n + 1) < relGrowth f g (n + 2)) ∧
        (∃ n, relGrowth f g (n + 2) < relGrowth f g (n + 1)))) := by
  have hμpos : 0 < statMean P := mean_pos f g P hg hf1 hP_nonneg hP_sum hP_bal hMean
  have hvar := var_eq P hP_nonneg hP_sum hMean hSecond
  have hE2 := sqmean_eq f g P hP_bal hMean hSecond
  obtain ⟨sF, master⟩ := pair_master f g P hg hf hP_nonneg hP_sum hP_bal hMean hSecond
  have hVar : statVariance P
      = (∑' n, relGrowth f g (n + 1) * (n : ℝ) * P n) + statMean P - (statMean P) ^ 2 := by
    rw [hvar, hE2]
  have part1 : (∀ n, relGrowth f g (n + 1) ≤ relGrowth f g (n + 2)) → 1 ≤ vmr P := by
    intro hmono
    have hsign : ∀ p : ℕ × ℕ, 0 ≤ P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
      - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ))) :=
      fun p => pair_nonneg f g P hP_nonneg hmono p
    have hT : 0 ≤ ∑' (p : ℕ × ℕ), P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
      - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ))) :=
      tsum_nonneg hsign
    rw [master] at hT
    have hS : (statMean P) ^ 2 ≤ (∑' n, relGrowth f g (n + 1) * (n : ℝ) * P n) := by
      linarith [hT]
    have hV : statMean P ≤ statVariance P := by
      rw [hVar]
      linarith [hS]
    have h : 1 ≤ statVariance P / statMean P :=
      (le_div_iff₀ hμpos).mpr (by rw [one_mul]; exact hV)
    exact h
  have part2 : (∀ n, relGrowth f g (n + 2) ≤ relGrowth f g (n + 1)) → vmr P ≤ 1 := by
    intro hmono
    have hsign : ∀ p : ℕ × ℕ, P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
      - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ))) ≤ 0 :=
      fun p => pair_nonpos f g P hP_nonneg hmono p
    have hT : (∑' (p : ℕ × ℕ), P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
      - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ)))) ≤ 0 := by
      have h : 0 ≤ ∑' (p : ℕ × ℕ), -(P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
        - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ)))) :=
        tsum_nonneg (fun p => neg_nonneg.mpr (hsign p))
      rw [tsum_neg] at h
      linarith [h]
    rw [master] at hT
    have hS : (∑' n, relGrowth f g (n + 1) * (n : ℝ) * P n) ≤ (statMean P) ^ 2 := by
      linarith [hT]
    have hV : statVariance P ≤ statMean P := by
      rw [hVar]
      linarith [hS]
    have h : statVariance P / statMean P ≤ 1 :=
      (div_le_iff₀ hμpos).mpr (by rw [one_mul]; exact hV)
    exact h
  have const_imp : (∃ c, ∀ n, relGrowth f g (n + 1) = c) → vmr P = 1 := by
    intro ⟨c, hc⟩
    have hall0 : ∀ p : ℕ × ℕ, P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
      - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ))) = 0 := by
      intro p
      rw [hc p.1, hc p.2, sub_self, zero_mul, mul_zero]
    have hT0 : (∑' (p : ℕ × ℕ), P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
      - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ)))) = 0 :=
      (tsum_congr hall0).trans tsum_zero
    have hS : (∑' n, relGrowth f g (n + 1) * (n : ℝ) * P n) = (statMean P) ^ 2 := by
      have h := master
      rw [hT0] at h
      linarith [h]
    have hV : statVariance P = statMean P := by
      rw [hVar, hS]
      ring
    have h : statVariance P / statMean P = 1 := (div_eq_one_iff_eq hμpos.ne').mpr hV
    exact h
  have part3 : (∀ n, relGrowth f g (n + 1) ≤ relGrowth f g (n + 2)) →
      (vmr P = 1 ↔ ∃ c, ∀ n, relGrowth f g (n + 1) = c) := by
    intro hmono
    constructor
    · intro heq
      have hV : statVariance P = statMean P := (div_eq_one_iff_eq hμpos.ne').mp heq
      have hS : (∑' n, relGrowth f g (n + 1) * (n : ℝ) * P n) = (statMean P) ^ 2 := by
        rw [hVar] at hV
        linarith [hV]
      have hT0 : (∑' (p : ℕ × ℕ), P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
        - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ)))) = 0 := by
        rw [master, hS]
        ring
      have hsign : ∀ p : ℕ × ℕ, 0 ≤ P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
        - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ))) :=
        fun p => pair_nonneg f g P hP_nonneg hmono p
      have hall0 := allzero_of_nonneg _ sF hsign hT0
      exact const_of_pair_zero f g P hg hf1 hP_nonneg hP_sum hP_bal hall0
    · exact const_imp
  have part4 : (∀ n, relGrowth f g (n + 2) ≤ relGrowth f g (n + 1)) →
      (vmr P = 1 ↔ ∃ c, ∀ n, relGrowth f g (n + 1) = c) := by
    intro hmono
    constructor
    · intro heq
      have hV : statVariance P = statMean P := (div_eq_one_iff_eq hμpos.ne').mp heq
      have hS : (∑' n, relGrowth f g (n + 1) * (n : ℝ) * P n) = (statMean P) ^ 2 := by
        rw [hVar] at hV
        linarith [hV]
      have hT0 : (∑' (p : ℕ × ℕ), P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
        - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ)))) = 0 := by
        rw [master, hS]
        ring
      have hsign : ∀ p : ℕ × ℕ, P p.1 * P p.2 * ((relGrowth f g (p.1 + 1)
        - relGrowth f g (p.2 + 1)) * ((p.1 : ℝ) - (p.2 : ℝ))) ≤ 0 :=
        fun p => pair_nonpos f g P hP_nonneg hmono p
      have hall0 := allzero_of_nonpos _ sF hsign hT0
      exact const_of_pair_zero f g P hg hf1 hP_nonneg hP_sum hP_bal hall0
    · exact const_imp
  have part5 : 1 < vmr P → ∃ n, relGrowth f g (n + 1) < relGrowth f g (n + 2) := by
    intro hlt
    by_contra hcon
    push Not at hcon
    have hle := part2 hcon
    linarith [hlt, hle]
  have part6 : vmr P < 1 → ∃ n, relGrowth f g (n + 2) < relGrowth f g (n + 1) := by
    intro hlt
    by_contra hcon
    push Not at hcon
    have hle := part1 hcon
    linarith [hlt, hle]
  have part7 : vmr P = 1 → (∃ c, ∀ n, relGrowth f g (n + 1) = c) ∨
      ((∃ n, relGrowth f g (n + 1) < relGrowth f g (n + 2)) ∧
        (∃ n, relGrowth f g (n + 2) < relGrowth f g (n + 1))) := by
    intro heq
    by_cases hc : ∃ c, ∀ n, relGrowth f g (n + 1) = c
    · exact Or.inl hc
    · right
      have hinc : ∃ n, relGrowth f g (n + 1) < relGrowth f g (n + 2) := by
        by_contra hcon
        push Not at hcon
        exact hc ((part4 hcon).mp heq)
      have hdec : ∃ n, relGrowth f g (n + 2) < relGrowth f g (n + 1) := by
        by_contra hcon
        push Not at hcon
        exact hc ((part3 hcon).mp heq)
      exact ⟨hinc, hdec⟩
  exact ⟨part1, part2, part3, part4, part5, part6, part7⟩

end WantedExt.Biology.VarianceMeanAutoregulationWanted
