# Serre's improvement to the Hasse–Weil bound

For a smooth, projective, geometrically irreducible curve $C$ of genus $g \ge 0$ over $\mathbb{F}_q$, Serre's improvement tightens the Hasse–Weil bound to $|\#C(\mathbb{F}_q) - (q + 1)| \le g \lfloor 2\sqrt{q} \rfloor$.

Let $C$ be a smooth, projective, geometrically irreducible algebraic curve of genus $g \ge 0$ over a finite field $\mathbb{F}_q$, and let $m = \lfloor 2\sqrt{q} \rfloor$. Then

$$
\left|\#C(\mathbb{F}_q) - (q + 1)\right| \le g\, \lfloor 2\sqrt{q} \rfloor.
$$

In particular, whenever $q$ is not a perfect square (or whenever $2\sqrt{q} \notin \mathbb{Z}$), this strictly improves the Hasse–Weil bound $2g\sqrt{q}$ for every $g \ge 1$. For $g = 0$ both sides vanish, and when $q$ is a square $m = 2\sqrt{q}$ recovers the Hasse–Weil bound.

## Depends on

- [Hasse–Weil bound for curves over finite fields](hasse-weil-bound-for-curves.md)

## Proof depends on

- [Hasse–Weil bound for curves over finite fields](hasse-weil-bound-for-curves.md)

## Expansion

Group the $2g$ reciprocal roots of $L(C/\mathbb{F}_q, T)$ into $g$ conjugate pairs $\alpha_j, \bar{\alpha}_j$ and set $x_j = m + 1 + \alpha_j + \bar{\alpha}_j > 0$. Since $\prod_{j=1}^g x_j$ is a positive integer, AM–GM yields $\frac{1}{g}\sum_{j=1}^g x_j \ge 1$, giving $-\sum_{j=1}^g (\alpha_j + \bar{\alpha}_j) \le gm$; applying the same argument to $m + 1 - (\alpha_j + \bar{\alpha}_j)$ gives the lower bound.

## Sources

- J.-P. Serre, "Sur le nombre des points rationnels d'une courbe algébrique sur un corps fini", *Comptes Rendus de l'Académie des Sciences, Série I* **296** (1983), 397–402.
- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer, 2009, [doi:10.1007/978-3-540-76878-4](https://doi.org/10.1007/978-3-540-76878-4), Theorem 5.3.1.
