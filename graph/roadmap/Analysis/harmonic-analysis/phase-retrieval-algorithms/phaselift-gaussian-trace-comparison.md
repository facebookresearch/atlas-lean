# Trace comparison for positive semidefinite Gaussian measurements

There are positive absolute constants $C$ and $c$ with the following property. Let $n,m$ be positive integers with $m\ge Cn$, let $a_1,\ldots,a_m$ be independent $\mathcal N(0,I_n)$ vectors in $\mathbb R^n$, and set $\mathcal A(X)_i=a_i^\top X a_i$ for $1\le i\le m$. With probability at least $1-2e^{-cm}$, every real symmetric positive semidefinite $n\times n$ matrix $X$ satisfies

$$
\frac78\operatorname{tr}(X)\le \frac{\|\mathcal A(X)\|_1}{m}\le \frac98\operatorname{tr}(X),
$$

where $\|v\|_1=\sum_{i=1}^m|v_i|$ for $v\in\mathbb R^m$.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. J. Candès, T. Strohmer, and V. Voroninski, "PhaseLift: Exact and stable signal recovery from magnitude measurements via convex programming", Comm. Pure Appl. Math. 66 (2013), 1241–1274, doi:10.1002/cpa.21432; arXiv:1109.4499v1, Section 3, Lemma 3.1.
