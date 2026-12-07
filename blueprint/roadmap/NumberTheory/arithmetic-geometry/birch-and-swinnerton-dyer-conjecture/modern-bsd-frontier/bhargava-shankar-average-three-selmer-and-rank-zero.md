# Bhargava–Shankar theorem on average 3-Selmer size and positive proportion of rank zero

When all elliptic curves over $\mathbb{Q}$ are ordered by naive height, the average size of the $3$-Selmer group is $4$, the average rank is at most $7/6$ (hence less than $1.17$), and a positive proportion of all elliptic curves over $\mathbb{Q}$ have Mordell–Weil rank $0$.

Using the height ordering $H(E_{A, B}) = \max(4|A|^3, 27B^2)$ on the set $\mathcal{E}$ of isomorphism classes of elliptic curves over $\mathbb{Q}$ and $\mathcal{E}(X) = \{E \in \mathcal{E} : H(E) < X\}$:

1. the average cardinality of the $3$-Selmer group equals $4$:

$$
\lim_{X \to \infty} \frac{1}{|\mathcal{E}(X)|} \sum_{E \in \mathcal{E}(X)} \bigl|\operatorname{Sel}^{(3)}(E/\mathbb{Q})\bigr| = 4;
$$

2. the average Mordell–Weil rank is bounded above by $\frac{7}{6}$ (less than $1.17$):

$$
\limsup_{X \to \infty} \frac{1}{|\mathcal{E}(X)|} \sum_{E \in \mathcal{E}(X)} \operatorname{rk} E(\mathbb{Q}) \le \frac{7}{6} < 1.17;
$$

3. a positive proportion of all elliptic curves over $\mathbb{Q}$ (ordered by $H$) have Mordell–Weil rank $0$:

$$
\liminf_{X \to \infty} \frac{|\{E \in \mathcal{E}(X) : \operatorname{rk} E(\mathbb{Q}) = 0\}|}{|\mathcal{E}(X)|} > 0.
$$

## Expansion

Decompose the proof following Bhargava–Shankar (2015, *Ann. of Math.* 181, 587–621):

- parametrization of $3$-Selmer elements of $E_{A, B}$ by locally soluble $\mathrm{SL}_3(\mathbb{Q})$-orbits of integral ternary cubic forms with Aronhold invariants matching $(A, B)$ (Bhargava–Shankar §3);
- geometry-of-numbers counting of $\mathrm{SL}_3(\mathbb{Z})$-orbits in bounded-height fundamental domains and cusp estimates (§2);
- uniformity tail estimates for local solubility across congruence families;
- deduction of average rank $\le 7/6 < 1.17$ (Corollary 2) from the elementary inequality $6r - 3 \le 3^r$ valid for every integer $r \ge 0$ combined with $3^r \le |\operatorname{Sel}^{(3)}(E/\mathbb{Q})|$ and average $3$-Selmer size $4$, together with Dokchitser–Dokchitser $3$-parity on congruence families with root number $+1$ to obtain a positive proportion of rank-$0$ curves (Theorem 4).

## Depends on

- [Selmer Group](../../../../AlgebraicGeometry/elliptic-curves/the-selmer-group-of-an-elliptic-curve/selmer-group.md), for the $3$-Selmer group $\operatorname{Sel}^{(3)}(E/\mathbb{Q})$
- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for $\operatorname{rk} E(\mathbb{Q})$

## Proof depends on

- [Finiteness of the n-Selmer group of an elliptic curve](../mordell-weil-and-descent/finiteness-of-elliptic-selmer-group.md), for finiteness of $\operatorname{Sel}^{(3)}(E/\mathbb{Q})$
- [Dokchitser–Dokchitser p-parity theorem for elliptic curves over Q](../l-function-and-parity/dokchitser-p-parity-theorem.md), for $3$-parity distinguishing even and odd Selmer corank

## Sources

- Manjul Bhargava and Arul Shankar, [*Ternary cubic forms having bounded invariants, and the existence of a positive proportion of elliptic curves having rank 0*](https://doi.org/10.4007/annals.2015.181.2.4), Ann. of Math. 181 (2015), 587–621; Theorem 1 (average $3$-Selmer size), Corollary 2 (average rank) and Theorem 4 (positive proportion of rank $0$), in the numbering of the preprint [arXiv:1007.0052](https://arxiv.org/abs/1007.0052).
