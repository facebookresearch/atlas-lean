# Positive proportion of elliptic curves over Q of rank one

When all elliptic curves over $\mathbb{Q}$ are ordered by naive height, a positive proportion have Mordell–Weil rank $1$ and analytic rank $1$.

Let $\mathcal{E}(X)$ be the set of isomorphism classes of elliptic curves $E_{A, B} \colon y^2 = x^3 + Ax + B$ over $\mathbb{Q}$ with naive height $H(E_{A, B}) = \max(4|A|^3, 27B^2) < X$. Then a positive proportion of elliptic curves over $\mathbb{Q}$ have algebraic rank $1$ and analytic rank $1$:

$$
\liminf_{X \to \infty} \frac{|\{E \in \mathcal{E}(X) : \operatorname{rk} E(\mathbb{Q}) = \operatorname{ord}_{s = 1} L(E, s) = 1\}|}{|\mathcal{E}(X)|} > 0.
$$

## Expansion

Decompose the proof following Bhargava–Skinner (2014), §§2–3, which work at the prime $p = 5$:

- construction of families of elliptic curves over $\mathbb{Q}$ of positive density, defined by congruence conditions, with root number $w(E) = -1$ and satisfying the local hypotheses of Skinner's converse theorem at $p = 5$;
- the Bhargava–Shankar theorem that the $5$-Selmer group has average size $6$ (Bhargava–Skinner, Theorem 5), restricted to these families and combined with Dokchitser–Dokchitser $p$-parity at $p = 5$ (Theorem 6), showing that a positive proportion of the curves have $\dim_{\mathbb{F}_5} \operatorname{Sel}^{(5)}(E/\mathbb{Q}) = 1$;
- Skinner's $p$-adic converse to Gross–Zagier–Kolyvagin for primes $p \ge 5$ (Skinner, Theorem B), which turns $5$-Selmer rank $1$ into $\operatorname{ord}_{s = 1} L(E, s) = 1$ (Bhargava–Skinner, Theorems 3–4);
- Gross–Zagier–Kolyvagin, which then gives $\operatorname{rk} E(\mathbb{Q}) = 1$ (and also $|\text{Ш}(E/\mathbb{Q})| < \infty$).

The $5$-Selmer average and Skinner's Theorem B have no page in this graph.

## Depends on

- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for $\operatorname{rk} E(\mathbb{Q}) = 1$
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for $\operatorname{ord}_{s=1} L(E, s) = 1$

## Proof depends on

- [Dokchitser–Dokchitser p-parity theorem for elliptic curves over Q](../l-function-and-parity/dokchitser-p-parity-theorem.md), for $5$-parity forcing odd $5$-Selmer rank when $w(E) = -1$
- [Gross–Zagier–Kolyvagin theorem for analytic rank at most one](../rank-zero-and-rank-one-bsd/gross-zagier-kolyvagin-rank-zero-and-sha.md), deducing $\operatorname{rk} E(\mathbb{Q}) = 1$ from $\operatorname{ord}_{s=1} L(E, s) = 1$

## Sources

- Manjul Bhargava and Christopher Skinner, *A positive proportion of elliptic curves over $\mathbb{Q}$ have rank one*, J. Ramanujan Math. Soc. 29 (2014), no. 2, 221–242, Theorem 1 (preprint version [arXiv:1401.0233](https://arxiv.org/abs/1401.0233)).
