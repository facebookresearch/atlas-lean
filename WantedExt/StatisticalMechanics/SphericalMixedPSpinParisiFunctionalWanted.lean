/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.SpinGlass.SphericalParisi

/-! # Presentation independence and the zero-weight limit for the spherical Parisi functional -/

namespace WantedExt.StatisticalMechanics

open Filter Topology MathlibExt.Probability.SpinGlass
open scoped unitInterval

/-- **The spherical Parisi infimum for every presentation.** Let $\xi(t)=\sum_{p\ge1}\beta_p^2t^p$
with nonnegative coefficients $\beta_p$ and $\sum_{p\ge1}2^p\beta_p^2<\infty$. Let $k\ge1$
and let the two nondecreasing lists $m_0,\ldots,m_k$ and $q_0,\ldots,q_{k+1}$ start at zero
and end at one. Suppose $x$ has value $m_i$ on $[q_i,q_{i+1})$ and $x(1)=1$.

Write $a_i=\xi'(q_{i+1})-\xi'(q_i)$ and $d_i=\sum_{j=i}^k m_j a_j$. The tails are
nonincreasing from $d_1$ through $d_{k+1}=0$. For $b>d_1$, all $D_i=b-d_i$ are positive,
$D_{k+1}=b$ and $D_i=D_{i+1}-m_i a_i$ for $1\le i\le k$. When $m_i=0$, the right limit of
$\log(D_{i+1}/(D_{i+1}-s a_i))/s$ at zero is $a_i/D_{i+1}$. The spherical mixed p-spin
Parisi functional at $x$ is the greatest lower bound of `sphericalParisiValues` for this
presentation, whether or not it is the one chosen in the definition.

Source: [W.-K. Chen, *The Aizenman-Sims-Starr scheme and Parisi formula for mixed p-spin
spherical models* (§1, pp. 2–3, after (1.2) and before Theorem 1)][weikuochen2012sphericalv1].
The source does not prove the zero-weight limit, the tail and denominator properties or
independence of presentation in this formula. -/
public theorem_wanted sphericalMixedPSpinParisiFunctional_spec
    (β : {c : ℕ+ → ℝ // (∀ p, 0 ≤ c p) ∧ Summable fun p : ℕ+ ↦ (2 : ℝ) ^ (p : ℕ) * c p ^ 2})
    (x : I → ℝ) (k : ℕ) (m q : ℕ → ℝ) (hx : IsParisiPresentation x k m q) :
    let ξ := fun t : ℝ ↦ ∑' p : ℕ+, β.val p ^ 2 * t ^ (p : ℕ)
    let a := fun i ↦ deriv ξ (q (i + 1)) - deriv ξ (q i)
    let d := fun i ↦ ∑ j ∈ Finset.Icc i k, m j * a j
    let D := fun b i ↦ b - d i
    d (k + 1) = 0 ∧ AntitoneOn d (Set.Icc 1 (k + 1)) ∧
    (∀ b > d 1, D b (k + 1) = b ∧ (∀ i ∈ Finset.Icc 1 (k + 1), 0 < D b i) ∧
      ∀ i ∈ Finset.Icc 1 k, D b i = D b (i + 1) - m i * a i ∧
      (m i = 0 → Tendsto
        (fun s : ℝ ↦ Real.log (D b (i + 1) / (D b (i + 1) - s * a i)) / s)
        (𝓝[>] 0) (𝓝 (a i / D b (i + 1))))) ∧
    IsGLB (sphericalParisiValues ξ k m q)
      (sphericalMixedPSpinParisiFunctional β ⟨x, ⟨(k, m, q), hx⟩⟩)

end WantedExt.StatisticalMechanics
