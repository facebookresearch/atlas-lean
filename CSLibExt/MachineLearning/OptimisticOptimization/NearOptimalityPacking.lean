/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.NoisyEvaluations
public import MathlibExt.Topology.MetricSpace.DissimilarityPacking
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The near-optimality dimension through packing numbers

For noisy evaluations on a nonempty measurable space `X`, with mean-payoff function `f` and best
mean payoff `f*`, a dissimilarity `ℓ` on `X` and `c > 0`, the `c`-near-optimality dimension of `f`
with respect to `ℓ` is the growth rate, as `ε → 0⁺`, of the `ε`-packing numbers of the sets
`X_{cε} = {x : f(x) ≥ f* - cε}`, measured against `1/ε`: the lim sup of
`log N(X_{cε}, ℓ, ε) / log (1/ε)`, with `log 0 = -∞`, or `0` if it is negative. It is the dimension
in the regret
bound of the HOO algorithm (Bubeck, Munos, Stoltz and Szepesvári, Definition 5).

## Main definitions

* `NoisyEvaluations.IsNearOptimalityDimension ν ℓ c d`: `d ∈ [0, ∞]` is the `c`-near-optimality
  dimension of the mean-payoff function of `ν` with respect to `ℓ`.

## Main statements

* `NoisyEvaluations.IsNearOptimalityDimension.unique`: the dimension is unique.
* `NoisyEvaluations.IsNearOptimalityDimension.le_rpow_neg`: for every real `d'` larger than the
  dimension, `N(X_{cε}, ℓ, ε) ≤ ε ^ (-d')` for every small enough `ε > 0`, the form in which the
  dimension is used.

## Implementation notes

The packing number is a predicate (`Dissimilarity.IsPackingNumber`), since the largest packing need
not exist, so the dimension is a predicate too: `IsNearOptimalityDimension ν ℓ c d` says that the
packing numbers are defined for every `ε` in some interval `(0, ε₁)`, given by some function `N`,
and that `d` is the value of the formula with this `N`. The packing numbers are unique, and the lim
sup depends only on the values for small `ε`, so `d` is unique. The dimension lies in `[0, ∞]`; it
is taken in `EReal`, in which every lim sup exists. The logarithm is Lean's `Real.log`, with
`Real.log 0 = 0`, where the page reads `log 0 = -∞`; any value in `[-∞, 0]` gives the same
dimension (see the docstring of `NoisyEvaluations.IsNearOptimalityDimension`).

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Section 4.2, Definition 5 and Example 3, and the second
  step of the proof of Theorem 6 (Appendix A.1).
-/

@[expose] public section

open Filter Topology Set

namespace Cslib.MachineLearning.OptimisticOptimization

namespace NoisyEvaluations

variable {X : Type*} [MeasurableSpace X] [Nonempty X]

/-- **Near-optimality dimension through packing numbers.** Let $\ell$ be a dissimilarity on a
nonempty measurable space $\mathcal X$ and $f$ the mean-payoff function of a Markov kernel from
$\mathcal X$ to $[0, 1]$ (see mean-payoff function), with best mean payoff
$f^* = \sup_{\mathcal X} f$ and, for $\varepsilon > 0$,
$\mathcal X_\varepsilon = \{x \in \mathcal X : f(x) \ge f^* - \varepsilon\}$. Let $c > 0$.
Whenever the packing numbers $N(\mathcal X_{c\varepsilon}, \ell, \varepsilon)$ are defined for
all small $\varepsilon > 0$, the *$c$-near-optimality dimension* of $f$ with respect to $\ell$ is

$$d = \max\Big\{0, \
  \limsup_{\varepsilon \to 0^+}
    \frac{\log N(\mathcal X_{c\varepsilon}, \ell, \varepsilon)}{\log(1/\varepsilon)}\Big\}
  \in [0, \infty],$$

with $\log 0 = -\infty$ (any value in $[-\infty, 0]$ gives the same $d$; see below).

If $d < \infty$, then for every real $d' > d$ there is $\varepsilon_{d'} \in (0, 1)$ such that
$N(\mathcal X_{c\varepsilon}, \ell, \varepsilon) \le \varepsilon^{-d'}$ for every
$0 < \varepsilon \le \varepsilon_{d'}$; this is the form in which the dimension is used.

This dimension differs from the near-optimality dimension of the deterministic case: it counts
balls contained in $\mathcal X_{c\varepsilon}$ rather than centered in it, and it takes the growth
rate of that count instead of a pair $(d, C)$.

In Lean, the Markov kernel is `ν : NoisyEvaluations X`, `f` is `meanPayoff ν` and `f*` is
`bestMeanPayoff ν`, so that `X_{cε}` is `{x | bestMeanPayoff ν - c * ε ≤ meanPayoff ν x}`; the
packing number is the predicate `ℓ.IsPackingNumber A ε m`. `ν.IsNearOptimalityDimension ℓ c d` says
that there are `ε₁ ∈ (0, 1)` and `N : ℝ → ℕ` such that `N ε` is the packing number of `X_{cε}` for
every `ε ∈ (0, ε₁)`, and that `d : EReal` is the maximum of `0` and of the lim sup along `𝓝[>] 0` of
`log (N ε) / log (1 / ε)`, with Lean's `Real.log 0 = 0`, a value in `[-∞, 0]`. It gives the same `d`
as `log 0 = -∞`, by the argument of the page's Expansion: for `ε ∈ (0, 1)`, `log (1 / ε) > 0`, so
the value of `log 0` changes only the quotients where `N ε = 0`, and keeps them nonpositive, which
the maximum with `0` discards. As the packing numbers are unique, so is `d`
(`IsNearOptimalityDimension.unique`); the property of the second paragraph is
`IsNearOptimalityDimension.le_rpow_neg`, for which `d < d'` with `d'` real implies `d < ∞`. The
dimension is defined for `c > 0`; this definition is stated for every real `c`, as an extension.

The comparison with the deterministic case in the third paragraph is clarified here: the
deterministic near-optimality dimension is the least exponent `d` for which some `C` bounds the
count by `C ε ^ (-d)`, the pair `(d, C)` witnessing that bound.
-/
def IsNearOptimalityDimension (ν : NoisyEvaluations X) (ℓ : Dissimilarity X) (c : ℝ)
    (d : EReal) : Prop :=
  ∃ ε₁ ∈ Ioo (0 : ℝ) 1, ∃ N : ℝ → ℕ,
    (∀ ε ∈ Ioo 0 ε₁,
      ℓ.IsPackingNumber {x | bestMeanPayoff ν - c * ε ≤ meanPayoff ν x} ε (N ε)) ∧
    d = max 0 (limsup (fun ε ↦ ((Real.log (N ε) / Real.log (1 / ε) : ℝ) : EReal)) (𝓝[>] 0))

variable {ν : NoisyEvaluations X} {ℓ : Dissimilarity X} {c : ℝ}

/- The near-optimality dimension through packing numbers is unique. -/
theorem IsNearOptimalityDimension.unique {d d' : EReal} (h : ν.IsNearOptimalityDimension ℓ c d)
    (h' : ν.IsNearOptimalityDimension ℓ c d') : d = d' := by
  obtain ⟨ε₁, hε₁, N, hN, rfl⟩ := h
  obtain ⟨ε₁', hε₁', N', hN', rfl⟩ := h'
  congr 1
  refine limsup_congr ?_
  have hmem : Ioo (0 : ℝ) (min ε₁ ε₁') ∈ 𝓝[>] 0 :=
    Ioo_mem_nhdsGT (lt_min hε₁.1 hε₁'.1)
  filter_upwards [hmem] with ε hε
  rw [(hN ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩).unique
    (hN' ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩)]

/- For every real `d'` larger than the near-optimality dimension `d` (so `d < ∞`), there is
`ε_{d'} ∈ (0, 1)` such that the packing number of `X_{cε}` is at most `ε ^ (-d')` for every
`0 < ε ≤ ε_{d'}`, a real power. -/
theorem IsNearOptimalityDimension.le_rpow_neg {d : EReal} (h : ν.IsNearOptimalityDimension ℓ c d)
    {d' : ℝ} (hd' : d < d') :
    ∃ εd ∈ Ioo (0 : ℝ) 1, ∀ ε, 0 < ε → ε ≤ εd → ∀ m : ℕ,
      ℓ.IsPackingNumber {x | bestMeanPayoff ν - c * ε ≤ meanPayoff ν x} ε m →
        (m : ℝ) ≤ ε ^ (-d') := by
  obtain ⟨ε₁, hε₁, N, hN, rfl⟩ := h
  have hlt : limsup (fun ε ↦ ((Real.log (N ε) / Real.log (1 / ε) : ℝ) : EReal)) (𝓝[>] 0) <
      (d' : EReal) := (le_max_right _ _).trans_lt hd'
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_lt_of_limsup_lt hlt)
  set εd := min (u / 2) (ε₁ / 2)
  have hu0 : (0 : ℝ) < u := hu
  have hεd0 : 0 < εd := lt_min (by positivity) (by linarith [hε₁.1])
  have hεdu : εd < u := (min_le_left _ _).trans_lt (by linarith)
  have hεd₁ : εd < ε₁ := (min_le_right _ _).trans_lt (by linarith [hε₁.1])
  refine ⟨εd, ⟨hεd0, hεd₁.trans hε₁.2⟩, fun ε hε hεε m hm ↦ ?_⟩
  have hεu : ε ∈ Ioo 0 u := ⟨hε, hεε.trans_lt hεdu⟩
  have hε₁' : ε ∈ Ioo 0 ε₁ := ⟨hε, hεε.trans_lt hεd₁⟩
  rw [hm.unique (hN ε hε₁')]
  rcases Nat.eq_zero_or_pos (N ε) with h0 | hN1
  · rw [h0, Nat.cast_zero]
    exact (Real.rpow_pos_of_pos hε _).le
  have hratio : Real.log (N ε) / Real.log (1 / ε) < d' := EReal.coe_lt_coe_iff.1 (hsub hεu)
  have hlog : 0 < Real.log (1 / ε) :=
    Real.log_pos (by rw [lt_one_div one_pos hε, div_one]; exact hεε.trans_lt hεd₁ |>.trans hε₁.2)
  have hNpos : (0 : ℝ) < N ε := by exact_mod_cast hN1
  have hpow : Real.log (ε ^ (-d')) = d' * Real.log (1 / ε) := by
    rw [Real.log_rpow hε, one_div, Real.log_inv]
    ring
  have : Real.log (N ε) < Real.log (ε ^ (-d')) := by
    rw [hpow]
    exact (div_lt_iff₀ hlog).1 hratio
  exact ((Real.log_lt_log_iff hNpos (Real.rpow_pos_of_pos hε _)).1 this).le

end NoisyEvaluations

end Cslib.MachineLearning.OptimisticOptimization
