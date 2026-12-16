# Residue at a removable singularity and at a pole of order $n$

Let $z_0$ be an [isolated singularity](../../zeros-isolated-singularities-and-laurent-series/isolated-singularities/isolated-singularity-and-its-types.md) of a function $f$, and let $\operatorname{Res}_{z = z_0} f(z)$ be the [residue](../residue-theorem/residue.md) of $f$ at $z_0$: the coefficient $c_{-1}$ of the [Laurent series](../../zeros-isolated-singularities-and-laurent-series/laurent-expansion.md) $\sum_{k \in \mathbb{Z}} c_k (z - z_0)^k$ of $f$ centred at $z_0$, valid on a punctured disc about $z_0$.

1. If $z_0$ is a removable singularity of $f$, then $\operatorname{Res}_{z = z_0} f(z) = 0$.
2. If $z_0$ is a pole of $f$ of order $n$, then

    $$\operatorname{Res}_{z = z_0} f(z) = \frac{1}{(n - 1)!} \lim_{z \to z_0} \frac{d^{\,n-1}}{dz^{\,n-1}} \Bigl( (z - z_0)^n f(z) \Bigr),$$

    where the $(n - 1)$-th derivative is that of the function $z \mapsto (z - z_0)^n f(z)$ on the punctured disc, and the limit is taken as $z \to z_0$ with $z \neq z_0$.

## Depends on

- [Isolated singularity, removable singularity, pole and essential singularity](../../zeros-isolated-singularities-and-laurent-series/isolated-singularities/isolated-singularity-and-its-types.md)
- [Pole multiplicity](../../../../special-functions/elliptic-functions/pole-sets-and-elliptic-order-of-meromorphic-elli/pole-multiplicity.md)
- [Residue of a function at a point](../residue-theorem/residue.md)
- [Laurent expansion on an annulus](../../zeros-isolated-singularities-and-laurent-series/laurent-expansion.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Laurent-series classification of isolated singularities](../../zeros-isolated-singularities-and-laurent-series/isolated-singularities/laurent-series-classification-of-isolated-singularities.md)
- [The divided differences at the base point are the Taylor coefficients](../../zeros-isolated-singularities-and-laurent-series/isolated-singularities/iterate-dslope-self.md)

## Related topics

- [Residue eq zero of eventually differentiable At](residue-eq-zero-of-eventually-differenti.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), edition 1.6 (August 2025), §9.2, Definition 9.2.1, p. 144, and Proposition 9.2.4(a)–(b), p. 145, for the residue, its vanishing in the removable case, and the derivative formula at a pole of order $n$. The proof uses the Laurent classification (Proposition 9.1.10, pp. 142–143) and Taylor’s coefficient formula (Corollary 8.1.5, p. 122).
