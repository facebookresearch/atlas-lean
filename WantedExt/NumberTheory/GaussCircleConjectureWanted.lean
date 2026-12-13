/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval

/-!
# Hardy's conjecture for the Gauss circle problem exponent

Records Hardy's conjecture that the centered-disk Gauss circle error term $N(t) - \pi t^2$
satisfies $N(t) - \pi t^2 = O_\varepsilon(t^{1/2 + \varepsilon})$ for every $\varepsilon > 0$
(optimization constant `64a`, equivalent to $C_{64} = 1/2$ given Hardy's 1916 lower bound $1/2$).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.GaussCircleConjectureWanted

/-- **Integer lattice points inside a centered closed disk of radius $t \ge 0$.** For $t \ge 0$,
`gaussCircleCount t` counts the integer pairs $(m, n) \in \mathbb{Z}^2$ satisfying
$m^2 + n^2 \le t^2$, computed over the bounding square
$[-\lceil t \rceil, \lceil t \rceil]^2$ (for $t \ge 0$ every such pair satisfies
$|m|, |n| \le t \le \lceil t \rceil$, so this agrees exactly with
$\#\{(m, n) \in \mathbb{Z}^2 : m^2 + n^2 \le t^2\}$; for $-1 < t < 0$,
$\lceil t \rceil = 0$ so only the origin is counted and the value is $1$, while for $t \le -1$
the bounding interval is empty and the value is $0$). -/
noncomputable def gaussCircleCount (t : ℝ) : ℕ :=
  ((Finset.Icc (-⌈t⌉) ⌈t⌉ ×ˢ Finset.Icc (-⌈t⌉) ⌈t⌉).filter fun p : ℤ × ℤ =>
    (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ t ^ 2).card

/-- **Hardy's Gauss circle problem exponent conjecture.** For every $\varepsilon > 0$, the error
term $N(t) - \pi t^2$ between the number of integer lattice points in the centered closed disk of
radius $t$ (`gaussCircleCount t`) and its area $\pi t^2$ satisfies
$N(t) - \pi t^2 = O(t^{1/2 + \varepsilon})$ as $t \to \infty$.

Let $C_{64} = \inf \{a \ge 0 : \forall \varepsilon > 0,\ N(t) - \pi t^2 = O(t^{a + \varepsilon})\}$
be the Gauss circle problem exponent in the radius normalization. Combined with Hardy's 1916 lower
bound $C_{64} \ge 1/2$, this statement is equivalent to $C_{64} = 1/2$. As of 13 December
2026, *Optimization Constants in Mathematics* (constant 64a, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records the established lower bound
$1/2$, the published upper bound $131/208$ (Huxley, 2003), and the preprint upper bound
$0.6289663519\ldots$ (Li and Yang, arXiv:2308.14859, 2023), while Hardy's conjecture
$C_{64} = 1/2$ remains open; this `theorem_wanted` target neither proves nor assumes it.

Source: M. N. Huxley, *Exponential sums and lattice points III*, Proc. London Math. Soc. (3)
**87**(3) (2003), 591–609, https://doi.org/10.1112/S0024611503014485; X. Li and X. Yang, *An
improvement on Gauss's Circle Problem and Dirichlet's Divisor Problem*, arXiv:2308.14859 (2023,
preprint); D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization Constants in
Mathematics* (2026), constant 64a at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/64a.md. -/
public theorem_wanted gaussCircleConjecture (ε : ℝ) (hε : 0 < ε) :
    (fun t : ℝ => (gaussCircleCount t : ℝ) - Real.pi * t ^ 2) =O[Filter.atTop]
      (fun t : ℝ => t ^ ((1 : ℝ) / 2 + ε))

end MathlibExt.NumberTheory.GaussCircleConjectureWanted
