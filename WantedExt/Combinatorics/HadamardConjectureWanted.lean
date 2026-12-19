/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.PartialHadamard

/-!
# The Hadamard conjecture

Records the Hadamard conjecture (optimization constant `23a`, corresponding to $C_{23a} = \infty$)
as a `theorem_wanted` target reusing `MathlibExt.Combinatorics.PartialHadamard.IsPartialHadamard`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.HadamardConjectureWanted

open MathlibExt.Combinatorics.PartialHadamard

/-- **The Hadamard conjecture.** For every positive integer $k \ge 1$, there exists a Hadamard
matrix of order $4k$: a $(4k) \times (4k)$ matrix $M$ with entries in $\{-1, 1\}$ (encoded via
`Fin 2` and `signVal`) whose distinct rows are pairwise orthogonal (`IsPartialHadamard M`),
equivalently $H H^\top = (4k) I_{4k}$ since each diagonal entry of $H H^\top$ is
$\sum_{j} (\pm 1)^2 = 4k$.

This is equivalent to the assertion $C_{23a} = \infty$ that no positive multiple of $4$ fails to
admit a Hadamard matrix. As of 13 December 2026, *Optimization Constants in Mathematics* (constant
23a, commit `e43a740f04d2439fee8818e1def909ad3f679ae9`) records the prior database
threshold $668$ (Cati and Pasechnik, arXiv:2411.18897), the twelve remaining orders below $2000$
announced by Alpöge, Voinov and Reynolds-Haertle (12 August 2026) and verified by Egan, Kotsireas,
London and Ó Catháin (arXiv:2610.27175, v2, 3 November 2026, leaving $2396$ and $2572$ as the only
unresolved multiples of $4$ below $2676$), and self-archived 2026 matrices for $2396$ (Hanson,
doi:10.5281/zenodo.24761030) and $2572$ (Kumar) pending second-party confirmation, while the
Hadamard conjecture remains open; this `theorem_wanted` target neither proves nor assumes it.

Source: J. J. Sylvester, *Thoughts on inverse orthogonal matrices, simultaneous sign-successions,
and tessellated pavements in two or more colours*, Phil. Mag. **34** (1867), 461–475; J. Hadamard,
*Résolution d'une question relative aux déterminants*, Bull. Sci. Math. (2) **17** (1893), 240–246;
R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. **12** (1933), 311–320; M. Cati and
D. V. Pasechnik, *A database of constructions of Hadamard matrices*, arXiv:2411.18897 (2024);
R. Egan, I. S. Kotsireas, S. London and P. Ó Catháin, *Recent progress in the construction of
Hadamard matrices*, arXiv:2610.27175 (2026, preprint); R. Hanson, *A Hadamard Matrix of Order
2396*, https://doi.org/10.5281/zenodo.24761030 (2 December 2026, self-archived); D. Davis,
P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026), constant
23a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/23a.md. -/
public theorem_wanted hadamardConjecture (k : ℕ) (hk : 1 ≤ k) :
    ∃ M : Fin (4 * k) → Fin (4 * k) → Fin 2, IsPartialHadamard M

end MathlibExt.Combinatorics.HadamardConjectureWanted
