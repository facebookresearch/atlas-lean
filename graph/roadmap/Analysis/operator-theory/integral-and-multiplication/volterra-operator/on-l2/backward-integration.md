# The adjoint integrates from the variable point to one

Let $V$ be Volterra integration on $H=L^2([0,1],dx;\mathbb C)$. For each $g\in H$ its adjoint satisfies

$$
(V^*g)(x)=\int_x^1 g(t)\,dt \qquad\text{for almost every }x\in[0,1].
$$

## Depends on

- [Volterra integration on the unit interval](unit-interval-integration.md)
- [Hilbert-space adjoint](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Interval integration](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [The triangular kernel of $V$](triangle-kernel-and-compactness.md)
- [Operators determined by square-integrable kernels](../../square-integrable-kernels/operators-and-kernel-norms.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Cauchy–Schwarz inequality](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=77), 2018–19 course notes, §1.5, example after Proposition 1.37, p. 43, for the adjoint kernel and Fubini argument; §1.9, solution of E.14(3), p. 77, for the triangle and the integral formula.
