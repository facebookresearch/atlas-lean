# The function $t \mapsto -t \log t$ is continuous

Let $\varphi : \mathbb{R} \to \mathbb{R}$ be $\varphi(x) = -x \log x$, where $\log$ is the natural logarithm extended to all reals by $\log 0 = 0$ and $\log x = \log \lvert x \rvert$ for $x < 0$. Then $\varphi$ is continuous on $\mathbb{R}$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `Real.continuous_negMulLog`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/NegMulLog.lean#L185-L186.
- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=121), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027, PDF of 27 November 2026: p. 121, where $\varphi$ is stated to be continuous on $[0, 1]$ and to vanish exactly at $0$ and $1$.
