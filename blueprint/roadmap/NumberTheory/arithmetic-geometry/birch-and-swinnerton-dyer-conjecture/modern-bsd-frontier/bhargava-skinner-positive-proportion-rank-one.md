# Positive proportion of elliptic curves over Q of rank one

When all elliptic curves over $\mathbb{Q}$ are ordered by naive height, a positive proportion have Mordell–Weil rank $1$, analytic rank $1$, and finite Shafarevich–Tate group.

Let $\mathcal{E}(X)$ be the set of isomorphism classes of elliptic curves $E_{A, B} \colon y^2 = x^3 + Ax + B$ over $\mathbb{Q}$ with naive height $H(E_{A, B}) = \max(4|A|^3, 27B^2) < X$. Then a positive proportion of elliptic curves over $\mathbb{Q}$ have algebraic rank $1$, analytic rank $1$, and finite Shafarevich–Tate group:

$$
\liminf_{X \to \infty} \frac{|\{E \in \mathcal{E}(X) : \operatorname{rk} E(\mathbb{Q}) = \operatorname{ord}_{s = 1} L(E, s) = 1,\; |\text{Ш}(E/\mathbb{Q})| < \infty\}|}{|\mathcal{E}(X)|} > 0.
$$

## Expansion

Decompose the proof following Bhargava–Skinner (2014):

- construction of congruence families of elliptic curves over $\mathbb{Q}$ of positive density satisfying prescribed local reduction conditions (for root number $w(E) = -1$ and auxiliary primes enabling Skinner–Urban / Skinner's converse theorem);
- Bhargava–Shankar $3$-Selmer average calculation restricted to these congruence families, combined with Dokchitser–Dokchitser $3$-parity, showing a positive proportion of curves satisfy $\dim_{\mathbb{F}_3} \operatorname{Sel}^{(3)}(E/\mathbb{Q}) = 1$ (hence $3^\infty$-Selmer corank $1$);
- application of the converse to Gross–Zagier–Kolyvagin (via the Skinner–Urban Iwasawa main conjecture and Heegner-point arguments) to conclude $\operatorname{ord}_{s = 1} L(E, s) = 1$, followed by Gross–Zagier–Kolyvagin yielding $\operatorname{rk} E(\mathbb{Q}) = 1$ and $|\text{Ш}(E/\mathbb{Q})| < \infty$.

## Depends on

- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for $\operatorname{rk} E(\mathbb{Q}) = 1$
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for $\operatorname{ord}_{s=1} L(E, s) = 1$
- [The Shafarevich–Tate group of an elliptic curve over a number field](../../cassels-tate-pairing/elliptic-tate-shafarevich.md), for finiteness of $\text{Ш}(E/\mathbb{Q})$

## Proof depends on

- [Bhargava–Shankar theorem on average 3-Selmer size and positive proportion of rank zero](bhargava-shankar-average-three-selmer-and-rank-zero.md), for average $3$-Selmer size in congruence families
- [Dokchitser–Dokchitser p-parity theorem for elliptic curves over Q](../l-function-and-parity/dokchitser-p-parity-theorem.md), for $3$-parity forcing odd Selmer corank when $w(E) = -1$
- [Skinner–Urban Iwasawa main conjecture for GL_2 and rank-zero converse](skinner-urban-iwasawa-main-conjecture-and-rank-zero-converse.md), for the Iwasawa-theoretic main-conjecture input
- [Skinner's rank-one converse to Gross–Zagier–Kolyvagin](skinner-rank-one-converse-theorem.md), for the rank-one Selmer-to-$L$-function converse
- [Gross–Zagier–Kolyvagin theorem for analytic rank at most one](../rank-zero-and-rank-one-bsd/gross-zagier-kolyvagin-rank-zero-and-sha.md), deducing $\operatorname{rk} E(\mathbb{Q}) = 1$ and $|\text{Ш}(E/\mathbb{Q})| < \infty$ from $\operatorname{ord}_{s=1} L(E, s) = 1$

## Sources

- Manjul Bhargava and Christopher Skinner, *A positive proportion of elliptic curves over $\mathbb{Q}$ have rank one*, J. Ramanujan Math. Soc. 29 (2014), no. 2, 221–242, Theorem 1 (preprint version [arXiv:1401.0233](https://arxiv.org/abs/1401.0233)).
