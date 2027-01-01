# Rubinfeld–Sudan: robust characterization and testing of low-degree polynomials

Rubinfeld and Sudan showed that a function on a vector space over a prime field that agrees with degree-$d$ polynomials on random lines with high probability is close to a single global polynomial of degree $d$, giving low-degree tests with $d + 2$ queries per round.

**Theorem (Rubinfeld–Sudan, 1996).** Let $p$ be a prime with $p \ge d + 2$, let $m \ge 1$, and let $f : \mathbb{F}_p^m \to \mathbb{F}_p$. The line test picks uniformly random $x, h \in \mathbb{F}_p^m$ and accepts if the values $f(x + i h)$, $i = 0, 1, \dots, d + 1$, are consistent with a univariate polynomial of degree at most $d$ in $i$ (equivalently, $\sum_{i=0}^{d+1} (-1)^{i}\binom{d+1}{i} f(x + ih) = 0$). If the test accepts with probability at least $1 - \delta$ for some $\delta < \frac{1}{2(d+2)^2}$, then $f$ agrees with some polynomial $g$ of total degree at most $d$ on at least a $1 - 2\delta$ fraction of $\mathbb{F}_p^m$. Consequently, since one line test makes $d + 2$ queries and rejects every $f$ that is $\varepsilon$-far from all polynomials of total degree at most $d$ with probability at least $\min\{\frac{1}{2(d+2)^2}, \frac{\varepsilon}{2}\}$, repeating it $O(1/\varepsilon)$ times, that is, with $O((d+2)/\varepsilon)$ queries, tests total degree at most $d$ for every $\varepsilon \le \frac{1}{(d+2)^2}$, with perfect completeness and rejection probability at least $2/3$.

## Expansion

Define $g(x)$ as the majority value, over random directions $h$, of the value at $x$ predicted by interpolation from $f(x + ih)$, $i = 1, \dots, d+1$. Using pairwise independence of points on random lines and the acceptance probability, one shows that the majority is overwhelming at every $x$, that $g$ agrees with $f$ on most points, and that $g$ passes the test with certainty, which by the characterization of polynomials through vanishing $(d+1)$-st finite differences along all lines implies that $g$ is a polynomial of degree at most $d$.

Key unstated prerequisites needed before this node is ready for formalization:

- Polynomials over prime fields and characterization by finite differences along lines.
- The Blum–Luby–Rubinfeld linearity test and self-correction.
- Reed–Muller codes and their distance.

## Depends on

- [Reed–Muller code](../../../../../InformationTheory/error-correcting-codes/local-testing-and-decoding/reed-muller-codes-and-local-decoding/code-2.md)

## Proof depends on

- [Reed–Muller code](../../../../../InformationTheory/error-correcting-codes/local-testing-and-decoding/reed-muller-codes-and-local-decoding/code-2.md)

## Sources

- R. Rubinfeld and M. Sudan, “Robust Characterizations of Polynomials with Applications to Program Testing”, *SIAM Journal on Computing* 25(2) (1996), 252–271, [doi:10.1137/s0097539793255151](https://doi.org/10.1137/s0097539793255151) (main theorem).
