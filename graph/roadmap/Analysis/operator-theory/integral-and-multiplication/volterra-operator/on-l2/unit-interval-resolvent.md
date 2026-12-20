# Resolvent of Volterra integration on the unit interval

Let $V$ be Volterra integration on $H=L^2([0,1],dx;\mathbb C)$, and let $I$ be the identity on $H$. For $z\in\mathbb C\setminus\{0\}$ take the resolvent in the convention $R_V(z)=(V-zI)^{-1}$. For every $f\in H$ and almost every $x\in[0,1]$,

$$
(R_V(z)f)(x)=-\frac{1}{z^2}\int_0^x e^{(x-t)/z}f(t)\,dt-\frac{1}{z}f(x).
$$

## Depends on

- [Volterra integration on the unit interval](unit-interval-integration.md)
- [Bounded linear operators](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Interval integration](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)

## Proof depends on

- [The spectrum of $V$](unit-interval-spectrum.md)
- [Differentiation at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md) and [integration of a derivative](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Density of smooth functions in $L^2$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Boundedness for square-integrable kernels](../../square-integrable-kernels/operators-and-kernel-norms.md)

## Expansion

Separate the resolvent formula for smooth inputs, the boundedness of the integral term on $L^2$, and the validity of the formula for all $L^2$ inputs.

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=79), 2018–19 course notes, E.14(6), p. 48, for the convention; §1.9, solution of E.14(6), p. 79, for the integrating factor, density argument and final formula.
