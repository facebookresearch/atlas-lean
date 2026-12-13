/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Additive.WeightedDavenport

/-!
# Davenport constant conjecture for $C_n^3$

Records the conjecture that $D(C_n^3) = 3n - 2$ for every integer $n \ge 2$ (optimization constant
`53a`, equivalent to $C_{53} = \sup_{n \ge 2} (D(C_n^3) - 1)/(n - 1) = 3$) as a
`theorem_wanted` target reusing `MetaMathlibExt.weightedDavenport {1}`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Additive.DavenportCubeConjectureWanted

/-- **Davenport constant conjecture for rank-three cyclic cubes $C_n^3$.** For every integer
$n \ge 2$, the ordinary Davenport constant $D(C_n^3)$ — formalized as
`MetaMathlibExt.weightedDavenport {1} (ZMod n × ZMod n × ZMod n)`, the least length $\ell$ such
that every sequence of length $\ell$ over $(\mathbb{Z}/n\mathbb{Z})^3$ contains a nonempty
zero-sum subsequence — equals $3n - 2$.

Classically $D(C_n^3) \ge 3(n - 1) + 1 = 3n - 2$ for every $n \ge 2$ (witnessed by taking $n - 1$
copies of each standard basis vector), so this equality for all $n \ge 2$ is equivalent to the
normalized constant $C_{53} = \sup_{n \ge 2} (D(C_n^3) - 1)/(n - 1)$ equaling $3$. As of
13 December 2026, *Optimization Constants in Mathematics* (constant 53a, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records $3 \le C_{53} \le 4$
from the literature and an unrefereed 2026 Lean formalization yielding $C_{53} \le 56/17$, while
the equality $D(C_n^3) = 3n - 2$ for general composite $n$ remains open; this `theorem_wanted`
target neither proves nor assumes it.

Source: W. Gao and A. Geroldinger, *Zero-sum problems in finite abelian groups: a survey*,
Expositiones Mathematicae **24**(4) (2006), 337–369, https://doi.org/10.1016/j.exmath.2006.07.002;
D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026),
constant 53a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/53a.md. -/
public theorem_wanted davenportConstant_cube_eq (n : ℕ) (hn : 2 ≤ n) :
    MetaMathlibExt.weightedDavenport {1} (ZMod n × ZMod n × ZMod n) = ((3 * n - 2 : ℕ) : ℕ∞)

end MathlibExt.Combinatorics.Additive.DavenportCubeConjectureWanted
