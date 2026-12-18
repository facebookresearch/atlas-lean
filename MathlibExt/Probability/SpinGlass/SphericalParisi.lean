/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.UnitInterval
public import MathlibExt.Probability.SpinGlass.SherringtonKirkpatrick

/-!
# The spherical mixed p-spin Parisi functional

The input is a step distribution on the unit interval. We choose one of its presentations
to evaluate the objective. The assertion that *every* presentation gives the same real
greatest lower bound is separate from this definition.

## References

* [W.-K. Chen, *The Aizenman-Sims-Starr scheme and Parisi formula for mixed p-spin
  spherical models* (§1, pp. 2–3)][weikuochen2012sphericalv1].
-/

@[expose] public noncomputable section

namespace MathlibExt.Probability.SpinGlass

open MathlibExt.Probability.SherringtonKirkpatrick
open scoped unitInterval

/-- **Presentation of a step distribution.** For $k\ge 1$, the lists $m_0,\ldots,m_k$
and $q_0,\ldots,q_{k+1}$ are nondecreasing, each starting at zero and ending at one.
They present $x$ on $[0,1]$ if $x(1)=1$ and $x$ takes value $m_i$ on $[q_i,q_{i+1})$
for $0\le i\le k$. Values of the lists after their last indices do not enter.

Source: [W.-K. Chen, *The Aizenman-Sims-Starr scheme and Parisi formula for mixed p-spin
spherical models* (§1, end of p. 2 and start of p. 3)][weikuochen2012sphericalv1]. -/
def IsParisiPresentation (x : I → ℝ) (k : ℕ) (m q : ℕ → ℝ) : Prop :=
  IsParisiParameter k m q ∧ x 1 = 1 ∧
    ∀ i ≤ k, ∀ t : I, q i ≤ (t : ℝ) → (t : ℝ) < q (i + 1) → x t = m i

/-- **Trial values for the spherical Parisi functional.** Given $\xi,k,m,q$, write
$\theta(t)=t\xi'(t)-\xi(t)$, $a_i=\xi'(q_{i+1})-\xi'(q_i)$, $d_i=\sum_{j=i}^k m_j a_j$
and $D_i=b-d_i$, using the empty sum at $k+1$. Take the set of values for $b>d_1$ of

$$
\frac12\left(b-1-\log b+\frac{\xi'(q_1)}{D_1}
+\sum_{i=1}^k L_i-\sum_{i=1}^k m_i(\theta(q_{i+1})-\theta(q_i))\right),
$$

where $L_i=a_i/D_{i+1}$ for $m_i=0$ and $L_i=\log(D_{i+1}/D_i)/m_i$ otherwise.
This expression uses Lean's total real derivative, division and logarithm.

Source: [W.-K. Chen, *The Aizenman-Sims-Starr scheme and Parisi formula for mixed p-spin
spherical models* (§1, p. 3, before Theorem 1)][weikuochen2012sphericalv1]. The explicit
zero-weight branch is introduced here; the source leaves that case implicit. -/
def sphericalParisiValues (ξ : ℝ → ℝ) (k : ℕ) (m q : ℕ → ℝ) : Set ℝ :=
  let θ := fun t ↦ t * deriv ξ t - ξ t
  let a := fun i ↦ deriv ξ (q (i + 1)) - deriv ξ (q i)
  let d := fun i ↦ ∑ j ∈ Finset.Icc i k, m j * a j
  let D := fun b i ↦ b - d i
  let L := fun b i ↦ if m i = 0 then a i / D b (i + 1)
    else Real.log (D b (i + 1) / D b i) / m i
  let objective := fun b ↦
    (b - 1 - Real.log b + deriv ξ (q 1) / D b 1 + (∑ i ∈ Finset.Icc 1 k, L b i) -
      ∑ i ∈ Finset.Icc 1 k, m i * (θ (q (i + 1)) - θ (q i))) / 2
  objective '' Set.Ioi (d 1)

/-- **Spherical mixed p-spin Parisi functional.** Let $\beta_p\ge 0$ for positive integers
$p$ with $\sum_p 2^p\beta_p^2<\infty$, and set $\xi(t)=\sum_p\beta_p^2 t^p$. Given a
step distribution $x$ on $[0,1]$ admitting a presentation as in `IsParisiPresentation`,
choose such a triple and take the real `sInf` of `sphericalParisiValues` for $\xi$ and
that triple. This uses $b>d_1$ and the derivative increment divided by $D_{i+1}$ at each
zero weight.

Source: [W.-K. Chen, *The Aizenman-Sims-Starr scheme and Parisi formula for mixed p-spin
spherical models* (§1, pp. 2–3, after (1.2) and before Theorem 1)][weikuochen2012sphericalv1].
The choice of presentation and the explicit zero-weight convention are introduced here. -/
def sphericalMixedPSpinParisiFunctional
    (β : {c : ℕ+ → ℝ // (∀ p, 0 ≤ c p) ∧ Summable fun p : ℕ+ ↦ (2 : ℝ) ^ (p : ℕ) * c p ^ 2})
    (x : {f : I → ℝ // ∃ t : ℕ × (ℕ → ℝ) × (ℕ → ℝ), IsParisiPresentation f t.1 t.2.1 t.2.2}) :
    ℝ :=
  let ξ := fun t : ℝ ↦ ∑' p : ℕ+, β.val p ^ 2 * t ^ (p : ℕ)
  let (k, m, q) := x.property.choose
  sInf (sphericalParisiValues ξ k m q)

end MathlibExt.Probability.SpinGlass
