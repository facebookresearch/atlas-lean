# Iterated Fréchet derivatives of an analytic map are analytic

Let $E$ and $F$ be normed spaces over a nontrivially normed field $\mathbb K$, and let $U\subseteq E$ be open. Suppose $f:E\to F$ is analytic at every point of $U$.

For each integer $k\ge 0$, the map $x\mapsto D^k f(x)$ is analytic at every point of $U$. Its values are continuous $k$-linear maps from $E^k$ to $F$, with the operator norm. For $k=0$, the value on the empty tuple is $f(x)$.

## Sources

- Mathlib, [`AnalyticOnNhd.iteratedFDeriv_of_isOpen`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Analytic.lean#L413-L417).
