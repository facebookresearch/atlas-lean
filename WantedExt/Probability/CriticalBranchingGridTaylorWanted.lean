/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Topology.Algebra.Support

@[expose] public section

namespace MetaMathlibExt

noncomputable def criticalBranchingGrid (N : ℝ) : Set ℝ :=
  Set.range (fun k : ℕ => (k : ℝ) / N)

noncomputable def criticalBranchingJumpRate (γ N z : ℝ) : ℝ :=
  γ * N ^ 2 * z / 2

noncomputable def criticalBranchingGridGenerator (γ N : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  criticalBranchingJumpRate γ N z * (f (z + 1 / N) - f z) +
    criticalBranchingJumpRate γ N z * (f (z - 1 / N) - f z)

noncomputable def criticalBranchingLimitGenerator (γ : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (γ / 2) * z * iteratedDeriv 2 f z

/-- **Taylor expansions on the critical branching grid.** Fix real $\gamma > 0$ and
$N > 0$, and put $E_N = \{k/N : k \in \mathbb{N}\}$. At a positive grid point $z$,
the jumps to $z+1/N$ and $z-1/N$ have the same rate $q_N(z)=\gamma N^2z/2$;
$q_N(0)=0$ encodes absorption at zero. Define the discrete generator by the sum of
the two rate-weighted increments and the formal limit generator by
$Af(z)=(\gamma/2)z f''(z)$, using `iteratedDeriv 2` for $f''$.

For a real-valued $C^2$ function $f$ with compact support, the discrete generator is
$A_Nf(z)=(\gamma N^2z/2)(f(z+1/N)-2f(z)+f(z-1/N))$ on $E_N$, and $A_Nf(0)=0$.
For every $z \in E_N$ with $z>0$ there are potentially different points
$\xi_+ \in (z,z+1/N)$ and $\xi_- \in (z-1/N,z)$ such that
$f(z+1/N)=f(z)+f'(z)/N+f''(\xi_+)/(2N^2)$ and
$f(z-1/N)=f(z)-f'(z)/N+f''(\xi_-)/(2N^2)$.

Sources: D. A. Dawson, *Introductory Lectures on Stochastic Population Systems*,
[§4.4.1, (4.50), and §4.3, (4.24)](https://arxiv.org/pdf/1705.03781): set $m=0$,
scale the grid generator by $\gamma/2$, and use variance parameter $\gamma$ for
(4.24). D. Levy, *Introduction to Numerical Analysis*, January 4, 2021,
[§5.1, (5.2), p. 89](https://www.math.umd.edu/~dlevy/resources/notes.pdf).
The Taylor prerequisite is Mathlib's `taylor_mean_remainder_lagrange`.
-/
public theorem_wanted criticalBranchingGrid_taylor
    (γ N : ℝ) (hγ : 0 < γ) (hN : 0 < N)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hf_compact : HasCompactSupport f) :
    criticalBranchingJumpRate γ N 0 = 0 ∧
      (∀ z ∈ criticalBranchingGrid N,
        criticalBranchingGridGenerator γ N f z =
          (γ * N ^ 2 * z / 2) * (f (z + 1 / N) - 2 * f z + f (z - 1 / N))) ∧
      criticalBranchingGridGenerator γ N f 0 = 0 ∧
      (∀ z : ℝ, 0 ≤ z →
        criticalBranchingLimitGenerator γ f z = (γ / 2) * z * iteratedDeriv 2 f z) ∧
      (∀ z ∈ criticalBranchingGrid N, 0 < z →
        ∃ ξPlus ξMinus : ℝ,
          ξPlus ∈ Set.Ioo z (z + 1 / N) ∧
          ξMinus ∈ Set.Ioo (z - 1 / N) z ∧
          f (z + 1 / N) = f z + (1 / N) * deriv f z +
            (1 / (2 * N ^ 2)) * iteratedDeriv 2 f ξPlus ∧
          f (z - 1 / N) = f z - (1 / N) * deriv f z +
            (1 / (2 * N ^ 2)) * iteratedDeriv 2 f ξMinus)

end MetaMathlibExt
