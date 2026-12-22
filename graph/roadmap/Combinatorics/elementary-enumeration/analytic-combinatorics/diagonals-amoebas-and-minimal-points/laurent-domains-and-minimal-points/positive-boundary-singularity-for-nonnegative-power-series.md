# Positive boundary points are singular for power series with nonnegative coefficients

Let $d\ge 1$ and let

$$f(z)=\sum_{k\in\mathbb N^d} a_k z^k$$

be a power series convergent on a neighbourhood of the origin. Assume that every $a_k$ is real and nonnegative. Let $D$ be its [domain of absolute convergence](laurent-convergence-domain.md). If $r\in(0,\infty)^d\cap\partial D$, then the holomorphic function represented by the series on $D$ has no holomorphic continuation to a neighbourhood $U$ of $r$ whose restriction to $U\cap D$ agrees with the sum.

## Expansion

- Prove that if $f$ extends holomorphically to the open ball of radius $4d\varepsilon$ about $r$, then the Taylor series of the extension at $v=r-\varepsilon\mathbf 1$ converges at $v+2\varepsilon\mathbf 1$ to the value of the extension there (Pemantle, Wilson and Melczer, 2024, proof of Proposition 6.38, pp. 172–173).
- Prove that for every $v\in D$ and every $m\in\mathbb N^d$ the series $\sum_{s\in\mathbb N^d}a_s\,\partial^m(z^s)$, with $\partial^m=\partial_{z_1}^{m_1}\cdots\partial_{z_d}^{m_d}$, converges at $z=v$ to $\partial^mf(v)$ (used without proof in Pemantle, Wilson and Melczer, 2024, proof of Proposition 6.38, p. 173).
- Prove that for every $v\in D$ and every $m\in\mathbb N^d$ the Taylor coefficient of $f$ at $v$ is $\partial^mf(v)/m!=\sum_{s\in\mathbb N^d}\binom{s}{m}a_sv^{s-m}$, where $m!=m_1!\cdots m_d!$ and $\binom{s}{m}=\frac{s!}{m!\,(s-m)!}$ if $s_i\ge m_i$ for every $i$ and $0$ otherwise (Pemantle, Wilson and Melczer, 2024, proof of Proposition 6.38, p. 173).
- Prove that a double series of nonnegative real terms has the same sum, finite or infinite, in either order of summation (used without proof in Pemantle, Wilson and Melczer, 2024, proof of Proposition 6.38, p. 173).
- Prove that $\sum_{m\in\mathbb N^d}\binom{s}{m}v^{s-m}u^m=(v+u)^s$ for every $s\in\mathbb N^d$ and all $u,v\in\mathbb C^d$ (used without proof in Pemantle, Wilson and Melczer, 2024, proof of Proposition 6.38, p. 173).

## Depends on

- [Domain of absolute convergence of a Laurent series](laurent-convergence-domain.md)

## Proof depends on

- [The Taylor series of a holomorphic map converges to it](../../../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/has-fpower-series-on-ball-of-differentia.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.4, the proof of Proposition 6.38, printed pp. 172–173; the proof establishes the positive-boundary assertion stated here. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
