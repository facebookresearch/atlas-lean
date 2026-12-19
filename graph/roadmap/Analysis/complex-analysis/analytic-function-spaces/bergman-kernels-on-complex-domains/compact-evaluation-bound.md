# The Bergman norm controls the supremum on every compact subset

For every compact $K\subset U$ in a domain $U\subseteq\mathbb C^n$ there is a finite constant $C_K$ with

$$\sup_{z\in K}|f(z)|\le C_K\,\|f\|_{A^2(U)}\quad(f\in A^2(U)).$$

For a nonempty $K$, if a closed polydisc of common coordinate radius $r>0$ centered at each point of $K$ lies in $U$, the proof gives $C_K=\pi^{-n/2}r^{-n}$. In particular evaluation at a fixed interior point is a bounded linear functional. The estimate does not require $U$ to be bounded.

## Depends on

- [The volume Bergman space of a domain in several variables](square-integrable-holomorphic-functions.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): point evaluation takes values in the scalar field.

## Proof depends on

- [Iterated integral over a polydisc](../../several-complex-variables/hartogs-theorem-on-separate-analyticity/hartogs-polydisc-integral.md): the integral appearing in the volume mean identity used on p. 161; the linked definition is not the mean-value theorem.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): apply in the volume $L^2$ space of the centered polydisc, pairing the function with the constant one.
- [Volume mean-value identity on a polydisc](polydisc-volume-mean-value.md): expresses the value at the center as a volume average before applying Cauchy–Schwarz.

## Related topics

- [Pointwise bound for Bergman space functions](../bergman-space/norm-bergman-eval-le.md): the named coefficient-space bound uses normalized disc area, not arbitrary-domain Lebesgue volume.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.2, Lemma 5.2.1, pp. 161–162 (the polydisc volume estimate on p. 161). The proof uses the polydisc volume mean identity, whose proof is posed as an exercise in Exercise 1.2.10, p. 26; the iteration of planar means is a separate justification.
