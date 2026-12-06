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

For a family of reward laws on `[0, 1]` indexed by a nonempty set `X`, with mean-payoff function `f`
and best mean payoff `f*`, a dissimilarity `ℓ` on `X` and `c > 0`, the `c`-near-optimality dimension
of `f` with respect to `ℓ` is the growth rate, as `ε → 0⁺`, of the `ε`-packing numbers of the sets
`X_{cε} = {x : f(x) ≥ f* - cε}`, measured against `1/ε`: the lim sup of
`log N(X_{cε}, ℓ, ε) / log (1/ε)`, with `log 0 = -∞`, or `0` if it is negative. It is the dimension
in the regret bound of the HOO algorithm (Bubeck, Munos, Stoltz and Szepesvári, Definition 5). Noisy
evaluations, a Markov kernel, are such a family through the coercion of `NoisyEvaluations`.

## Main definitions

* `IsPackingNearOptimalityDimension ν ℓ c d`: `d ∈ [0, ∞]` is the `c`-near-optimality dimension
  of the mean-payoff function of the family `ν` with respect to `ℓ`.

## Main statements

* `IsPackingNearOptimalityDimension.unique`: the dimension is unique.
* `IsPackingNearOptimalityDimension.le_rpow_neg`: for every real `d'` larger than the
  dimension, `N(X_{cε}, ℓ, ε) ≤ ε ^ (-d')` for every small enough `ε > 0`, the form in which the
  dimension is used.

## Implementation notes

The packing number is a predicate (`Dissimilarity.IsPackingNumber`), since the largest packing need
not exist, so the dimension is a predicate too: `IsPackingNearOptimalityDimension ν ℓ c d` says that
the packing numbers are defined for every `ε` in some interval `(0, ε₁)`, given by some function
`N`, and that `d` is the value of the formula with this `N`. The packing numbers are unique, and the
lim sup depends only on the values for small `ε`, so `d` is unique. The dimension lies in `[0, ∞]`;
it is taken in `EReal`, in which every lim sup exists. The logarithm is Lean's `Real.log`, with
`Real.log 0 = 0`, where the definition reads `log 0 = -∞`; any value in `[-∞, 0]` gives the same
dimension (see the docstring of `IsPackingNearOptimalityDimension`). The name
`IsNearOptimalityDimension` is that of the near-optimality dimension of the deterministic case.
`NoisyEvaluations.IsNearOptimalityDimension`, `.unique` and `.le_rpow_neg` are deprecated aliases of
these declarations.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Section 4.2, Definition 5 and Example 3 (p. 1669), and
  the second step of the proof of Theorem 6 (Appendix A.1, p. 1682).
-/

@[expose] public section

open Filter Topology Set MeasureTheory unitInterval

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} [Nonempty X]

/-- **Near-optimality dimension through packing numbers.** Let $\ell$ be a dissimilarity on a
nonempty set $\mathcal X$ and $f$ the mean-payoff function of a family $(\nu_x)_{x \in \mathcal X}$
of measures on $[0, 1]$, such as the laws of the rewards at the points of $\mathcal X$, with best
mean payoff $f^* = \sup_{\mathcal X} f$, the supremum in $\mathbb R$, taken to be $0$ when $f$ is
not bounded above (for probability measures $f$ takes values in $[0, 1]$), and, for a real number
$t$, $\mathcal X_t = \{x \in \mathcal X : f(x) \ge f^* - t\}$. Let $c$ be a real number. Whenever
the packing numbers $N(\mathcal X_{c\varepsilon}, \ell, \varepsilon)$ are defined for all small
$\varepsilon > 0$, the *$c$-near-optimality dimension* of $f$ with respect to $\ell$ is

$$d = \max\Big\{0, \
  \limsup_{\varepsilon \to 0^+}
    \frac{\log N(\mathcal X_{c\varepsilon}, \ell, \varepsilon)}{\log(1/\varepsilon)}\Big\}
  \in [0, \infty],$$

with $\log 0 = -\infty$ (any value in $[-\infty, 0]$ gives the same $d$).

If $d < \infty$, then for every real $d' > d$ there is $\varepsilon_{d'} \in (0, 1)$ such that
$N(\mathcal X_{c\varepsilon}, \ell, \varepsilon) \le \varepsilon^{-d'}$ for every
$0 < \varepsilon \le \varepsilon_{d'}$; this is the form in which the dimension is used.

This dimension differs from the near-optimality dimension of the deterministic case: it counts
balls contained in $\mathcal X_{c\varepsilon}$ rather than centered in it, and it takes the growth
rate of that count instead of a pair $(d, C)$.

In Lean, the family is `ν : X → Measure I`, `f` is `meanPayoff ν` and `f*` is `bestMeanPayoff ν`, so
that `X_{cε}` is `{x | bestMeanPayoff ν - c * ε ≤ meanPayoff ν x}`; the packing number is the
predicate `ℓ.IsPackingNumber A ε m`. `IsPackingNearOptimalityDimension ν ℓ c d` says that there are
`ε₁ ∈ (0, 1)` and `N : ℝ → ℕ` such that `N ε` is the packing number of `X_{cε}` for every
`ε ∈ (0, ε₁)`, and that `d : EReal` is the maximum of `0` and of the lim sup along `𝓝[>] 0` of
`log (N ε) / log (1 / ε)`, with Lean's `Real.log 0 = 0`, a value in `[-∞, 0]`. It gives the same `d`
as `log 0 = -∞`: for `ε ∈ (0, 1)`, `log (1 / ε) > 0`, so the value of `log 0` changes only the
quotients where `N ε = 0`, and keeps them nonpositive, which the maximum with `0` discards: as
`t ↦ max 0 t` is nondecreasing and continuous on `EReal`, `max 0 (limsup q) = limsup (max 0 q)` for
the quotients `q`, and `max 0 q` does not depend on the value of `log 0`. As the packing numbers are
unique, so is `d` (`IsPackingNearOptimalityDimension.unique`); the property of the second paragraph
is `IsPackingNearOptimalityDimension.le_rpow_neg`, for which `d < d'` with `d'` real implies
`d < ∞`. The source defines the dimension for `c > 0`: "For $c > 0$ the $c$–near-optimality
dimension of $f$ w.r.t. $\ell$ equals" (Definition 5, p. 1669); the definition here takes every real
`c`.

The source defines the dimension for the mean-payoff function of its reward laws, probability laws
supported in $[0, 1]$ at the arms of a measurable space (Section 2, p. 1659; Definition 5, Section
4.2, p. 1669). The definition accepts any family of measures on $[0, 1]$ indexed by a set. The case
of a Markov kernel from a nonempty measurable space, the noisy evaluations `NoisyEvaluations X`, is
this definition through their coercion to the family $x \mapsto \nu_x$.

The comparison with the deterministic case in the third paragraph is clarified here: the
deterministic near-optimality dimension is the least exponent `d` for which some `C` bounds the
count by `C ε ^ (-d)`, the pair `(d, C)` witnessing that bound.
-/
def IsPackingNearOptimalityDimension (ν : X → Measure I) (ℓ : Dissimilarity X) (c : ℝ)
    (d : EReal) : Prop :=
  ∃ ε₁ ∈ Ioo (0 : ℝ) 1, ∃ N : ℝ → ℕ,
    (∀ ε ∈ Ioo 0 ε₁,
      ℓ.IsPackingNumber {x | bestMeanPayoff ν - c * ε ≤ meanPayoff ν x} ε (N ε)) ∧
    d = max 0 (limsup (fun ε ↦ ((Real.log (N ε) / Real.log (1 / ε) : ℝ) : EReal)) (𝓝[>] 0))

variable {ν : X → Measure I} {ℓ : Dissimilarity X} {c : ℝ}

/- The near-optimality dimension through packing numbers is unique. -/
theorem IsPackingNearOptimalityDimension.unique {d d' : EReal}
    (h : IsPackingNearOptimalityDimension ν ℓ c d)
    (h' : IsPackingNearOptimalityDimension ν ℓ c d') : d = d' := by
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
theorem IsPackingNearOptimalityDimension.le_rpow_neg {d : EReal}
    (h : IsPackingNearOptimalityDimension ν ℓ c d) {d' : ℝ} (hd' : d < d') :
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

@[deprecated IsPackingNearOptimalityDimension (since := "2026-12-05")]
alias NoisyEvaluations.IsNearOptimalityDimension := IsPackingNearOptimalityDimension

@[deprecated IsPackingNearOptimalityDimension.unique (since := "2026-12-05")]
alias NoisyEvaluations.IsNearOptimalityDimension.unique := IsPackingNearOptimalityDimension.unique

/- The near-optimality dimension through packing numbers is nonnegative. -/
theorem IsPackingNearOptimalityDimension.nonneg {d : EReal}
    (h : IsPackingNearOptimalityDimension ν ℓ c d) : 0 ≤ d := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact le_max_left _ _

@[deprecated IsPackingNearOptimalityDimension.le_rpow_neg (since := "2026-12-05")]
alias NoisyEvaluations.IsNearOptimalityDimension.le_rpow_neg :=
  IsPackingNearOptimalityDimension.le_rpow_neg

end Cslib.MachineLearning.OptimisticOptimization
