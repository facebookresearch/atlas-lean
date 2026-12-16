# Limit criteria for removable singularities and poles

Let $z_0$ be an [isolated singularity](isolated-singularity-and-its-types.md) of a function $f$. Then:

1. $z_0$ is a removable singularity of $f$ if and only if $(z - z_0)\, f(z) \to 0$ as $z \to z_0$ with $z \neq z_0$;
2. $z_0$ is a pole of $f$ if and only if $z_0$ is not a removable singularity of $f$ and there is a positive integer $n$ such that $(z - z_0)^{n+1} f(z) \to 0$ as $z \to z_0$ with $z \neq z_0$.

## Depends on

- [Isolated singularity, removable singularity, pole and essential singularity](isolated-singularity-and-its-types.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Local normal form, nonconstant case](../local-normal-form-of-holomorphic-functions/exists-eq-add-pow.md)
- [The divided differences of a holomorphic function are holomorphic](differentiable-on-iterate-dslope.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), edition 1.6 (August 2025), §9.1, Proposition 9.1.6(a)–(b), pp. 139–141, for the two limit criteria. The proof uses a Taylor series with its first two coefficients zero and, for a pole, applies the zero factorization of Theorem 8.2.1 (§8.2, p. 125) to the extended reciprocal.
