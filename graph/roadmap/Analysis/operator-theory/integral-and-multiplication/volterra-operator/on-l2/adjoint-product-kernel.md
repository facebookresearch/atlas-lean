# Integral kernel of the Volterra adjoint product

Let $V$ be Volterra integration on $H=L^2([0,1],dx;\mathbb C)$. The operator $A=V^*V$ is positive and self-adjoint. For each $f\in H$ and almost every $x\in[0,1]$,

$$
\begin{aligned}
(Af)(x)&=\int_0^1 (1-\max\{x,t\})f(t)\,dt\\
&=\int_0^1 f(t)\,dt-x\int_0^x f(t)\,dt-\int_x^1 t f(t)\,dt.
\end{aligned}
$$

## Depends on

- [Volterra integration on the unit interval](unit-interval-integration.md)
- [Hilbert-space adjoint](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Positivity of an operator](../../../bounded-operators/positive-operator-hilbert.md)
- [Interval integration](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [The adjoint integration formula](backward-integration.md)
- [Measurable characteristic functions](../../../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator.md)
- [Inclusion of $L^2$ in $L^1$ for a finite measure](../../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md)
- [A product integral as an iterated integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=77), 2018–19 course notes, §1.5, remark (5), p. 44, on positivity and self-adjointness; §1.9, solution of E.14(4), p. 77, through (18), for both formulas and the interchange of integrals.
