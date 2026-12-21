# The function $t \mapsto -t \log t$ is concave on the nonnegative reals

Let $\varphi : \mathbb{R} \to \mathbb{R}$ be $\varphi(x) = -x \log x$, where $\log$ is the natural logarithm with the convention $\log 0 = 0$, so that $\varphi(0) = 0$. Then $\varphi$ is concave on the half-line $[0, \infty)$: for all $x, y \ge 0$ and all $a, b \ge 0$ with $a + b = 1$,

$$a\, \varphi(x) + b\, \varphi(y) \le \varphi(a x + b y).$$

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `Real.concaveOn_negMulLog`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/NegMulLog.lean#L226-L227.
- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=121), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: p. 121, where $\varphi$ is stated to be strictly concave on $[0, 1]$, with footnote 125.
