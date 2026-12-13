/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Dirichlet divisor problem exponent conjecture

Records the classical conjecture that the Dirichlet divisor problem error term $\Delta(x)$
satisfies $\Delta(x) = O_\varepsilon(x^{1/4 + \varepsilon})$ for every $\varepsilon > 0$
(optimization constant `63a`, equivalent to $C_{63} = 1/4$ given Hardy's lower bound $1/4$).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ArithmeticFunction.DirichletDivisorConjectureWanted

/-- **Dirichlet divisor error term.** For a real number $x$, the Dirichlet divisor error term is
$\Delta(x) = \sum_{1 \le n \le \lfloor x \rfloor} d(n) - x (\log x + 2 \gamma - 1)$,
where $d(n)$ is the number of positive divisors of $n$ (`n.divisors.card`) and $\gamma$ is the
Euler–Mascheroni constant (`Real.eulerMascheroniConstant`). -/
noncomputable def dirichletDivisorError (x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)) -
    x * (Real.log x + 2 * Real.eulerMascheroniConstant - 1)

/-- **Dirichlet divisor problem exponent conjecture.** For every $\varepsilon > 0$, the Dirichlet
divisor error term satisfies $\Delta(x) = O(x^{1/4 + \varepsilon})$ as $x \to \infty$.

Combined with Hardy's classical $\Omega(x^{1/4})$ lower bound, this statement is equivalent to
the Dirichlet divisor exponent $C_{63} = \inf \{a \ge 0 : \Delta(x) = O_\varepsilon(x^{a +
\varepsilon})\}$
equaling $1/4$. As of 13 December 2026, *Optimization Constants in Mathematics* (constant 63a,
commit `e43a740f04d2439fee8818e1def909ad3f679ae9`) records the established lower
bound $1/4$, the published upper bound $131/416$ (Huxley, 2003), and the preprint upper bound
$0.3144831759741\ldots$ (Li and Yang, arXiv:2308.14859, 2023), while the conjecture
$C_{63} = 1/4$ remains open; this `theorem_wanted` target neither proves nor assumes it.

Source: M. N. Huxley, *Exponential sums and lattice points III*, Proc. London Math. Soc. (3)
**87**(3) (2003), 591–609, https://doi.org/10.1112/S0024611503014485; K.-M. Tsang, *Recent
progress on the Dirichlet divisor problem and the mean square of the Riemann zeta-function*, IMR
Preprint Series 2010-10 (2010); X. Li and X. Yang, *An improvement on Gauss's Circle Problem and
Dirichlet's Divisor Problem*, arXiv:2308.14859 (2023, preprint); D. Davis, P. Ivanisvili, T. Tao
and contributors, *Optimization Constants in Mathematics* (2026), constant 63a at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/63a.md. -/
public theorem_wanted dirichletDivisorConjecture (ε : ℝ) (hε : 0 < ε) :
    (fun x : ℝ => dirichletDivisorError x) =O[Filter.atTop]
      (fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε))

end MathlibExt.NumberTheory.ArithmeticFunction.DirichletDivisorConjectureWanted
