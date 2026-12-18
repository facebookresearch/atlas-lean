/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.UnitInterval
public import MathlibExt.Probability.SpinGlass.SherringtonKirkpatrick

/-!
# A variational functional on step distributions for spherical spin glasses

The step parameters are shared with the Ising model, but the objective here is the
spherical one. Its infimum is specified by `IsGLB`, not by a default value for an
unbounded set.

## References

* [W.-K. Chen, *The Aizenman-Sims-Starr scheme and Parisi formula for mixed p-spin
  spherical models* (§1, pp. 2–3)][weikuochen2012sphericalv1].
-/

namespace WantedExt.StatisticalMechanics

open Filter Topology MathlibExt.Probability.SherringtonKirkpatrick
open scoped unitInterval

/-- **Spherical mixed p-spin Parisi functional.** For nonnegative coefficients indexed by
positive integers with $\sum_p 2^p\beta_p^2 < \infty$, put $\xi(t)=\sum_p\beta_p^2t^p$
and $\theta(t)=t\xi'(t)-\xi(t)$. Construct a real functional on step distributions $x$ on
$[0,1]$. A presentation consists of $k\ge 1$ and two nondecreasing lists $m_0,\ldots,m_k$
and $q_0,\ldots,q_{k+1}$, each starting at zero and ending at one. It assigns $x(1)=1$
and value $m_i$ on $[q_i,q_{i+1})$. Every presentation of the same $x$ must give the same
value below.

Write $a_i=\xi'(q_{i+1})-\xi'(q_i)$ and $d_i=\sum_{j=i}^k m_j a_j$ for $1\le i\le k$.
The tails decrease weakly to $d_{k+1}=0$. For $b>d_1$, the numbers $D_i=b-d_i$ are
positive, with $D_{k+1}=b$ and $D_i=D_{i+1}-m_i a_i$. The value at $x$ is the infimum
over these $b$ of

$$
\frac12\left(b-1-\log b+\frac{\xi'(q_1)}{D_1}
+\sum_{i=1}^k L_i-\sum_{i=1}^k m_i(\theta(q_{i+1})-\theta(q_i))\right).
$$

Here $L_i=\log(D_{i+1}/D_i)/m_i$ for positive $m_i$. At zero weight use $a_i/D_{i+1}$,
the right limit of $\log(D_{i+1}/(D_{i+1}-s a_i))/s$ at $s=0$.

Source: [W.-K. Chen, *The Aizenman-Sims-Starr scheme and Parisi formula for mixed p-spin
spherical models* (§1, pp. 2–3, after (1.2) and before Theorem 1)][weikuochen2012sphericalv1].
The source does not prove the zero-weight limit, the tail and denominator properties or
independence of presentation in this formula. -/
public def_wanted sphericalMixedPSpinParisiFunctional (β : ℕ+ → ℝ)
    (hβ : ∀ p, 0 ≤ β p) (hsum : Summable fun p : ℕ+ ↦ (2 : ℝ) ^ (p : ℕ) * β p ^ 2) :
    let ξ := fun t : ℝ ↦ ∑' p : ℕ+, β p ^ 2 * t ^ (p : ℕ)
    let θ := fun t ↦ t * deriv ξ t - ξ t
    let presents := fun (x : I → ℝ) (k : ℕ) (m q : ℕ → ℝ) ↦
      IsParisiParameter k m q ∧ x 1 = 1 ∧
        ∀ i ≤ k, ∀ t : I, q i ≤ (t : ℝ) → (t : ℝ) < q (i + 1) → x t = m i
    let Step := {x : I → ℝ // ∃ k m q, presents x k m q}
    { P : Step → ℝ // ∀ (x : Step) k m q, presents x.val k m q →
      let a := fun i ↦ deriv ξ (q (i + 1)) - deriv ξ (q i)
      let d := fun i ↦ ∑ j ∈ Finset.Icc i k, m j * a j
      let D := fun b i ↦ b - d i
      let L := fun b i ↦ if m i = 0 then a i / D b (i + 1)
        else Real.log (D b (i + 1) / D b i) / m i
      let objective := fun b ↦
        (b - 1 - Real.log b + deriv ξ (q 1) / D b 1 + (∑ i ∈ Finset.Icc 1 k, L b i) -
          ∑ i ∈ Finset.Icc 1 k, m i * (θ (q (i + 1)) - θ (q i))) / 2
      d (k + 1) = 0 ∧ AntitoneOn d (Set.Icc 1 (k + 1)) ∧
      (∀ b > d 1, D b (k + 1) = b ∧ (∀ i ∈ Finset.Icc 1 (k + 1), 0 < D b i) ∧
        ∀ i ∈ Finset.Icc 1 k, D b i = D b (i + 1) - m i * a i ∧
        (m i = 0 → Tendsto
          (fun s : ℝ ↦ Real.log (D b (i + 1) / (D b (i + 1) - s * a i)) / s)
          (𝓝[>] 0) (𝓝 (a i / D b (i + 1))))) ∧
      IsGLB (objective '' Set.Ioi (d 1)) (P x) }

end WantedExt.StatisticalMechanics
