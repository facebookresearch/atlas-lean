# Hasse–Weil bound for curves over finite fields

For a smooth, projective, geometrically irreducible curve $C$ of genus $g \ge 0$ over $\mathbb{F}_q$, the number of $\mathbb{F}_q$-rational points satisfies $|\#C(\mathbb{F}_q) - (q + 1)| \le 2g\sqrt{q}$.

Let $C$ be a smooth, projective, geometrically irreducible algebraic curve of genus $g \ge 0$ over a finite field $\mathbb{F}_q$, with $L$-polynomial

$$
L(C/\mathbb{F}_q, T) = \prod_{i=1}^{2g} (1 - \alpha_i T) \in \mathbb{Z}[T].
$$

By Weil's Riemann hypothesis for curves over finite fields, every reciprocal root $\alpha_i \in \mathbb{C}$ satisfies $|\alpha_i| = \sqrt{q}$ and the functional equation $L(C/\mathbb{F}_q, T) = q^g T^{2g} L(C/\mathbb{F}_q, 1/(qT))$. Taking logarithmic derivatives yields $N_r = \#C(\mathbb{F}_{q^r}) = q^r + 1 - \sum_{i=1}^{2g} \alpha_i^r$ for every $r \ge 1$, and consequently the **Hasse–Weil bound**:

$$
\left|\#C(\mathbb{F}_{q^r}) - (q^r + 1)\right| \le 2g\, q^{r/2} \qquad (r \ge 1).
$$

In particular, for $r = 1$, $q + 1 - 2g\sqrt{q} \le \#C(\mathbb{F}_q) \le q + 1 + 2g\sqrt{q}$, with equality at $g = 0$ and reduction to Hasse's theorem at $g = 1$.

## Depends on

- [Weil zeta function and L-polynomial of a curve over a finite field](zeta-function-of-a-curve-over-a-finite-field.md)
- [Genus of a smooth proper curve](../jacobians-of-curves/genus.md)

## Proof depends on

- [Weil zeta function and L-polynomial of a curve over a finite field](zeta-function-of-a-curve-over-a-finite-field.md)
- [Hasse bound](../../elliptic-curves/hasse-bound/hasse-bound.md)

## Expansion

Decompose via Bombieri's elementary Stepanov-method proof or Castelnuovo–Severi intersection theory on $C \times C$: (1) Riemann–Roch and functional equation of $Z(C/\mathbb{F}_q, T)$; (2) positivity of the Rosati involution / Castelnuovo inequality on $\mathrm{NS}(C \times C)$; (3) deduction of $|\alpha_i| = \sqrt{q}$ for all $2g$ reciprocal roots.

## Sources

- A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Actualités Scientifiques et Industrielles 1041, Hermann, Paris, 1948.
- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer, 2009, [doi:10.1007/978-3-540-76878-4](https://doi.org/10.1007/978-3-540-76878-4), Theorem 5.2.1 and Theorem 5.2.3.
