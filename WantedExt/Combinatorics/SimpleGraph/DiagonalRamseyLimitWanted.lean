/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Existence of the diagonal Ramsey exponential growth limit

Records the open problem asserting that $\lim_{k \to \infty} R(k, k)^{1/k}$ exists
(optimization constant `17a`, Erdős problem #77) as a `theorem_wanted` target reusing
`SimpleGraph.graphRamsey`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.DiagonalRamseyLimitWanted

/-- **Existence of the diagonal Ramsey exponential growth limit.** There exists a real number $c$
such that $R(k, k)^{1/k} \to c$ as $k \to \infty$, where $R(k, k)$ is the diagonal graph Ramsey
number `SimpleGraph.graphRamsey k k`.

Classically, Erdős (1947) proved $\liminf R(k, k)^{1/k} \ge \sqrt{2}$ and Erdős and Szekeres
(1935) proved $\limsup R(k, k)^{1/k} \le 4$. As of 13 December 2026, *Optimization Constants in
Mathematics* (constant 17a, commit `e43a740f04d2439fee8818e1def909ad3f679ae9`)
records the certified upper bound $4 e^{-0.14/e} \approx 3.7992027396\ldots$ (Gupta, Ndiaye,
Norin and Wei, arXiv:2407.19026, optimizing Campos, Griffiths, Morris and Sahasrabudhe,
arXiv:2303.09521) and 2026 unrefereed preprints down to $37589/10000 = 3.7589$, while existence of
the limit (Erdős problem #77) remains open; this `theorem_wanted` target neither proves nor assumes
it.

Source: P. Erdős and G. Szekeres, *A combinatorial problem in geometry*, Compositio Math. **2**
(1935), 463–470; P. Erdős, *Some remarks on the theory of graphs*, Bull. Amer. Math. Soc. **53**
(1947), 292–294; M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential
improvement for diagonal Ramsey*, arXiv:2303.09521 (2023); P. Gupta, N. Ndiaye, S. Norin and
L. Wei, *Optimizing the CGMS upper bound on Ramsey numbers*, arXiv:2407.19026 (2024); D. Davis,
P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026), constant
17a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/17a.md. -/
public theorem_wanted diagonalRamseyGrowthLimit_exists :
    ∃ c : ℝ, Filter.Tendsto
      (fun k : ℕ => (SimpleGraph.graphRamsey k k : ℝ) ^ ((k : ℝ)⁻¹))
      Filter.atTop (nhds c)

end MathlibExt.Combinatorics.SimpleGraph.DiagonalRamseyLimitWanted
