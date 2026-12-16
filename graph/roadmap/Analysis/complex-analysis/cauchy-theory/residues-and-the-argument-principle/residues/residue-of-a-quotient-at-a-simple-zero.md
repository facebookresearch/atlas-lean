# Residue of $f/g$ at a simple zero of $g$

Let $f$ and $g$ be holomorphic at $z_0 \in \mathbb{C}$ (complex differentiable at every point of some open disc centred at $z_0$), and let $z_0$ be a simple zero of $g$, that is, a zero of multiplicity $1$: $g(z_0) = 0$, and $g(z) = (z - z_0)\, h(z)$ on an open disc centred at $z_0$ for some function $h$ holomorphic on that disc with $h(z_0) \neq 0$. Then the [residue](../residue-theorem/residue.md) of $f/g$ at $z_0$ is

$$\operatorname{Res}_{z = z_0} \frac{f(z)}{g(z)} = \frac{f(z_0)}{g'(z_0)}.$$

## Depends on

- [Residue of a function at a point](../residue-theorem/residue.md)
- [Multiplicity of a root of $f = w$](../../../entire-functions/tur-n-s-three-value-problem/root-mult.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Residue at a removable singularity and at a pole of order $n$](residue-at-a-removable-singularity-or-a-pole.md)
- [The divided differences at the base point are the Taylor coefficients](../../zeros-isolated-singularities-and-laurent-series/isolated-singularities/iterate-dslope-self.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), edition 1.6 (August 2025), §9.2, Proposition 9.2.7, p. 146, for the residue formula; §8.2, Theorem 8.2.1, p. 125, for zero multiplicity. The proof on p. 146 uses Proposition 9.2.4, p. 145, and identifies the first Taylor coefficient of the denominator by Corollary 8.1.5, p. 122.
