# Positive boundary points are singular for power series with nonnegative coefficients

Let $d\ge 1$ and let

$$f(z)=\sum_{k\in\mathbb N^d} a_k z^k$$

be a power series convergent on a neighbourhood of the origin. Assume that every $a_k$ is real and nonnegative. Let $D$ be its [domain of absolute convergence](laurent-convergence-domain.md). If $r\in(0,\infty)^d\cap\partial D$, then the holomorphic function represented by the series on $D$ has no holomorphic continuation to a neighbourhood $U$ of $r$ whose restriction to $U\cap D$ agrees with the sum.

## Expansion

The source's proof supposes a holomorphic continuation to a ball about $r$ and expands it in a Taylor series at $v=r-\varepsilon\mathbf 1$, a point of $D$. [The Taylor series of a holomorphic map converges to it](../../../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/has-fpower-series-on-ball-of-differentia.md), applied at $v$ to a closed ball inside a fixed ball about $r$ on which the continuation is holomorphic, gives convergence of that series on a ball about $v$ whose radius does not shrink with $\varepsilon$; so the series converges at $v+2\varepsilon\mathbf 1$ once $\varepsilon$ is small (the source takes a ball of radius $4d\varepsilon$ about $r$). The proof then identifies the Taylor coefficient of order $m$ at $v$ as $\sum_{s\in\mathbb N^d}\binom{s}{m}a_sv^{s-m}$ by differentiating the original series term by term at $v\in D$, a change of centre for a multivariate power series, with $\binom{s}{m}=0$ unless $s_i\ge m_i$ for every $i$. Since every $a_s$ is nonnegative, the sums over $m$ and $s$ may be exchanged, and summing over $m$ first gives $\sum_s a_s(v+2\varepsilon\mathbf 1)^s$. This series converges, so the torus through $r+\varepsilon\mathbf 1$ lies in $D$, against $r\in\partial D$. No page records the change-of-centre input yet; Mathlib's [`FormalMultilinearSeries.hasFPowerSeriesOnBall_changeOrigin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ChangeOrigin.lean#L266) and [`FormalMultilinearSeries.changeOrigin_eval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ChangeOrigin.lean#L272) are the facts to specialize. Record this input in the graph before treating the proof prerequisites as complete.

## Depends on

- [Domain of absolute convergence of a Laurent series](laurent-convergence-domain.md)

## Proof depends on

- [The Taylor series of a holomorphic map converges to it](../../../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/has-fpower-series-on-ball-of-differentia.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.4, the proof of Proposition 6.38, printed pp. 172–173; the proof establishes the positive-boundary assertion stated here. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
