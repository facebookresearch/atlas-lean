# Identity principle for analytic functions on a connected set

Let $\mathbb K$ be a nontrivially normed field and let $E$ and $F$ be normed spaces over $\mathbb K$; the case used for Taylor series is $\mathbb K=E=F=\mathbb C$. A function $h\colon E\to F$ is *analytic at* a point $x$ if there are continuous $n$-linear maps $p_n\colon E^n\to F$ and a radius $\rho>0$, at most the radius of convergence of $(p_n)$ (the supremum of the $r\ge 0$ for which $\|p_n\|\,r^n$ is bounded), such that $h(x+y)=\sum_{n\ge 0}p_n(y,\dots,y)$ for every $y\in E$ with $\|y\|<\rho$, the series converging.

Let $U\subseteq E$ be *preconnected*: there are no open sets $A,B\subseteq E$ with $U\subseteq A\cup B$, both meeting $U$, and $A\cap B\cap U=\varnothing$. Connected sets and the empty set are preconnected. Let $f,g\colon E\to F$ be analytic at every point of $U$, and let $z_0\in U$. If $f=g$ on some neighbourhood of $z_0$ in $E$, then $f(z)=g(z)$ for every $z\in U$.

## Sources

- Mathlib, `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` in `Mathlib.Analysis.Analytic.Uniqueness`, at the pinned commit <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Uniqueness.lean#L224-L226>, where it is called the identity principle for analytic functions.
