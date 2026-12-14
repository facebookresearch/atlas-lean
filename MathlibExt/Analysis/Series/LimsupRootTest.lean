/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Series.RiemannRearrangement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Cauchy's root test with the extended limit superior

Jiří Lebl, *Basic Analysis I*, v6.3, §2.6.1, Proposition 2.6.1, p. 100. The index $n$ starts
at zero here: the term $a_n$ is paired with its $(n+1)$st root $|a_n|^{1/(n+1)}$. Neither a root
limit nor a bound on the sequence of roots is required.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal
open MathlibExt.Analysis.Series.RiemannRearrangementWanted

namespace RealSeries

/-- **Limit superior of the termwise roots.** For real terms $a_0,a_1,\ldots$, this is
$\limsup_{n\to\infty}|a_n|^{1/(n+1)}$, taken in $[0,+\infty]$. The term indexed by $n$ is
the $(n+1)$st term of the series.

Source: Jiří Lebl, [*Basic Analysis I*, v6.3](https://www.jirka.org/ra/), §2.6.1,
Proposition 2.6.1, defining formula, p. 100; the index is shifted by one. -/
noncomputable def rootLimsup (a : ℕ → ℝ) : ℝ≥0∞ :=
  limsup (fun n => ENNReal.ofReal (|a n| ^ ((n + 1 : ℕ) : ℝ)⁻¹)) atTop

/-- **Absolute convergence below the root-test threshold.** For a real series with terms $a_n$
indexed from zero, if $\limsup_{n\to\infty}|a_n|^{1/(n+1)}<1$, then $\sum_{n\ge 0}|a_n|$
converges. The limit superior is taken in $[0,+\infty]$.

Source: Jiří Lebl, [*Basic Analysis I*, v6.3](https://www.jirka.org/ra/), §2.6.1,
Proposition 2.6.1(i), p. 100. -/
theorem summable_abs_of_rootLimsup_lt_one {a : ℕ → ℝ} (h : rootLimsup a < 1) :
    Summable fun n => |a n| := by
  obtain ⟨r, hL, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hr0 : 0 < (r : ℝ) := by
    have : 0 < (r : ℝ≥0∞) := zero_le.trans_lt hL
    exact_mod_cast ENNReal.coe_pos.mp this
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
  have hgeom := summable_geometric_of_lt_one r.coe_nonneg hr1
  apply Summable.of_norm_bounded_eventually_nat ((summable_nat_add_iff 1).mpr hgeom)
  filter_upwards [eventually_lt_of_limsup_lt hL] with n hn
  have hroot : |a n| ^ ((n + 1 : ℕ) : ℝ)⁻¹ < r :=
    (ENNReal.ofReal_lt_ofReal_iff hr0).mp (by simpa [ENNReal.ofReal_coe_nnreal] using hn)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) hroot.le (n + 1)
  rw [Real.rpow_inv_natCast_pow (abs_nonneg _) (Nat.succ_ne_zero n)] at hpow
  simpa only [Real.norm_eq_abs, abs_abs] using hpow

/-- **Divergence above the root-test threshold.** For real terms $a_n$ indexed from zero, if
$\limsup_{n\to\infty}|a_n|^{1/(n+1)}>1$, allowing the value $+\infty$, then the ordered partial
sums $\sum_{n=0}^{N-1}a_n$ have no finite limit as $N\to\infty$.

Source: Jiří Lebl, [*Basic Analysis I*, v6.3](https://www.jirka.org/ra/), §2.6.1,
Proposition 2.6.1(ii), including the footnote on a limit superior equal to $+\infty$, p. 100. -/
theorem not_orderedHasSum_of_one_lt_rootLimsup {a : ℕ → ℝ} (h : 1 < rootLimsup a) (s : ℝ) :
    ¬ OrderedHasSum a s := by
  intro hs
  have hsmall : ∀ᶠ n in atTop, |a n| < 1 :=
    (orderedHasSum_tendsto_zero _ _ hs).abs.eventually_lt_const (by simp)
  have hlarge : ∃ᶠ n in atTop, 1 < ENNReal.ofReal (|a n| ^ ((n + 1 : ℕ) : ℝ)⁻¹) :=
    frequently_lt_of_lt_limsup (h := h)
  obtain ⟨n, hn, hsmall⟩ := (hlarge.and_eventually hsmall).exists
  have hle : |a n| ^ ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) hsmall.le (by positivity)
  exact hn.not_ge (by simpa using ENNReal.ofReal_le_ofReal hle)

end RealSeries
