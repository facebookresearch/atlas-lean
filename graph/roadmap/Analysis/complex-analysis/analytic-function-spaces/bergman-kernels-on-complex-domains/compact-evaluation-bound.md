# The Bergman norm controls the supremum on every compact subset

For every compact $K\subset U$ in a domain $U\subseteq\mathbb C^n$ there is a finite constant $C_K$ with

$$\sup_{z\in K}|f(z)|\le C_K\,\|f\|_{A^2(U)}\quad(f\in A^2(U)).$$

For a nonempty $K$, if a closed polydisc of common coordinate radius $r>0$ centered at each point of $K$ lies in $U$, the proof gives $C_K=\pi^{-n/2}r^{-n}$. In particular evaluation at a fixed interior point is a bounded linear functional. The estimate does not require $U$ to be bounded.

## Depends on

- [The volume Bergman space of a domain in several variables](square-integrable-holomorphic-functions.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/bounded-linear-operator.md): point evaluation takes values in the scalar field.

## Proof depends on

- [Mean-value property of harmonic functions, and its converse](../../../potential-theory/maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md): holding the other coordinates fixed, apply the planar area-mean equality to the real and imaginary parts of each holomorphic slice on its closed coordinate disc.
- [Iterated integral over a polydisc](../../several-complex-variables/hartogs-theorem-on-separate-analyticity/hartogs-polydisc-integral.md) and [Product integral as an iterated integral](../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md): iterate those disc averages and identify the result with the volume integral, divided by $(\pi r^2)^n$.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): apply in the volume $L^2$ space of the centered polydisc, pairing the function with the constant one.

## Related topics

- [Pointwise bound for Bergman space functions](../bergman-space/norm-bergman-eval-le.md): the named coefficient-space bound uses normalized disc area, not arbitrary-domain Lebesgue volume.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.2, Lemma 5.2.1, pp. 161–162 (the polydisc volume estimate on p. 161); Exercise 1.2.10, p. 26.
