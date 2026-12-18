/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Combinatorics.RandomThreeSat

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted

open CSLibExt.Combinatorics.RandomThreeSat

/-!
# Catalogue bounds for the random 3-SAT threshold

The two best rigorously proved bounds from Optimization Problems record
52a, stated as proof requests against the finite model in
`CSLibExt.Combinatorics.RandomThreeSat`. The decimal catalogue
endpoints are exact rationals. No literature proof is imported, and the
constant-threshold conjecture (`HasConstantThreshold`) — convergence of
the threshold to a single constant — remains open; Friedgut's (proved)
sharp-threshold theorem is recorded as background in the Sources entry,
not as a formal declaration here.
-/

/-- **Díaz–Kirousis–Mitsche–Pérez-Giménez upper bound for random 3-SAT.** The number $4.49$ is an
upper threshold cutoff for random 3-SAT: for every real $r > 4.49$, the probability that a
uniformly random formula with $\lfloor r n \rfloor$ clauses on $n$ variables is satisfiable tends
to $0$ as $n \to \infty$.

Source: Díaz, Kirousis, Mitsche, and Pérez-Giménez, *On the
satisfiability threshold of formulas with three literals per clause*
(2009), catalogue upper bound `4.490`. Known literature result; its
proof is not supplied here. -/
theorem_wanted diazKirousisMitschePerezUpperBound_wanted :
    IsUpperCutoff (449 / 100 : ℝ)

/-- **Hajiaghayi–Sorkin lower bound for random 3-SAT.** The number $3.52$ is a lower threshold
cutoff for random 3-SAT: for every real $r < 3.52$, the probability that a uniformly random
formula with $\lfloor r n \rfloor$ clauses on $n$ variables (no clauses when $r < 0$) is
satisfiable tends to $1$ as $n \to \infty$.

Source: Hajiaghayi and Sorkin, *The satisfiability threshold of
random 3-SAT is at least 3.52* (2003), and Kaporis, Kirousis, and Lalas
(2003), catalogue lower bound `3.52`. Known literature result; its
proof is not supplied here. -/
theorem_wanted hajiaghayiSorkinLowerBound_wanted :
    IsLowerCutoff (352 / 100 : ℝ)

/-- **Satisfiability threshold conjecture for random 3-SAT.** There exists a real number $c$ that
is simultaneously a lower cutoff (`IsLowerCutoff c`) and an upper cutoff (`IsUpperCutoff c`) in
the provider's random 3-SAT model (`CSLibExt.Combinatorics.RandomThreeSat.HasConstantThreshold`):
for every real $r < c$ the probability that a formula of $\lfloor r n \rfloor$ clauses sampled
uniformly with replacement from the $8\binom{n}{3}$ clauses on $3$ distinct variables among
$n$ is satisfiable tends to $1$ as $n \to \infty$, and for every real $r > c$ this probability
tends to $0$ (with $0$ clauses whenever $r n < 0$, so $r \le 0$ has satisfiability probability $1$).

As of 13 December 2026, *Optimization Constants in Mathematics* (constant 52a, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records separate refereed cutoff
bounds: $3.52$ is a lower cutoff (Hajiaghayi and Sorkin, 2003; Kaporis, Kirousis and Lalas, 2003)
and $4.490$ is an upper cutoff (Díaz, Kirousis, Mitsche and Pérez-Giménez, 2009), constraining any
constant threshold $c$ (if one exists) to $[3.52, 4.490]$. The catalogue also notes that
Achlioptas and Vorobyev (arXiv:2611.40512, 2026, unrefereed) report a proof of threshold existence
by Carenini (ECCC TR26-229, 2026, unrefereed) without determining the value of the threshold. This
`theorem_wanted` target neither proves nor assumes the statement.

Source: E. Friedgut (appendix by J. Bourgain), *Sharp thresholds of graph properties, and the
$k$-SAT problem*, J. Amer. Math. Soc. **12** (1999), 1017–1054; M. Hajiaghayi and G. B. Sorkin,
*The satisfiability threshold of random 3-SAT is at least 3.52*, arXiv:math/0310193 (2003);
A. C. Kaporis, L. M. Kirousis and E. G. Lalas, *Selecting complementary pairs of literals*,
Electron. Notes Discrete Math. **16** (2003), 47–70; J. Díaz, L. Kirousis, D. Mitsche and
X. Pérez-Giménez, *On the satisfiability threshold of formulas with three literals per clause*,
Theor. Comput. Sci. **410**(30–32) (2009), 2920–2934; D. Achlioptas and F. Vorobyev, *The random
$k$-SAT threshold is at most the survey propagation prediction*, arXiv:2611.40512 (2026,
unrefereed), citing Carenini (ECCC TR26-229, 2026, unrefereed); D. Davis, P. Ivanisvili, T. Tao
and contributors, *Optimization Constants in Mathematics* (2026), constant 52a at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/52a.md. -/
public theorem_wanted hasConstantThreshold_wanted :
    HasConstantThreshold

end MathlibExt.Combinatorics.RandomThreeSatWanted
