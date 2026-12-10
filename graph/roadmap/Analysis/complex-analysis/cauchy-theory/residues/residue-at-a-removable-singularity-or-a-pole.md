# Residue at a removable singularity and at a pole of order $n$

Let $z_0$ be an [isolated singularity](../isolated-singularities/isolated-singularity-and-its-types.md) of a function $f$, and let $\operatorname{Res}_{z = z_0} f(z)$ be the [residue](../residue-theorem/residue.md) of $f$ at $z_0$: the coefficient $c_{-1}$ of the [Laurent series](../laurent-expansion.md) $\sum_{k \in \mathbb{Z}} c_k (z - z_0)^k$ of $f$ centred at $z_0$, valid on a punctured disc about $z_0$.

1. If $z_0$ is a removable singularity of $f$, then $\operatorname{Res}_{z = z_0} f(z) = 0$.
2. If $z_0$ is a pole of $f$ of order $n$, then

    $$\operatorname{Res}_{z = z_0} f(z) = \frac{1}{(n - 1)!} \lim_{z \to z_0} \frac{d^{\,n-1}}{dz^{\,n-1}} \Bigl( (z - z_0)^n f(z) \Bigr),$$

    where the $(n - 1)$-th derivative is that of the function $z \mapsto (z - z_0)^n f(z)$ on the punctured disc, and the limit is taken as $z \to z_0$ with $z \neq z_0$.

## Depends on

- [Isolated singularity, removable singularity, pole and essential singularity](../isolated-singularities/isolated-singularity-and-its-types.md)
- [Pole multiplicity](../../../special-functions/elliptic-functions/pole-sets-and-elliptic-order-of-meromorphic-elli/pole-multiplicity.md)
- [Residue of a function at a point](../residue-theorem/residue.md)
- [Laurent expansion on an annulus](../laurent-expansion.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Laurent-series classification of isolated singularities](../isolated-singularities/laurent-series-classification-of-isolated-singularities.md)
- [The divided differences at the base point are the Taylor coefficients](../isolated-singularities/iterate-dslope-self.md)

## Related topics

- [Residue eq zero of eventually differentiable At](residue-eq-zero-of-eventually-differenti.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Proposition 9.2.4 and proof, §9.2, p. 145; Definition 9.2.1, §9.2, p. 144 (residue); Corollary 8.3.9, §8.3, p. 131 (circle integral); Corollary 8.1.5, §8.1, p. 122 (Taylor coefficients).
