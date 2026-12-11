# The Bergman norm controls the supremum on every compact subset

For every compact $K\subset U$ in a domain $U\subseteq\mathbb C^n$ there is a finite constant $C_K$ with

$$\sup_{z\in K}|f(z)|\le C_K\,\|f\|_{A^2(U)}\quad(f\in A^2(U)).$$

For a nonempty $K$, if a closed polydisc of common coordinate radius $r>0$ centered at each point of $K$ lies in $U$, the proof gives $C_K=\pi^{-n/2}r^{-n}$. In particular evaluation at a fixed interior point is a bounded linear functional. The estimate does not require $U$ to be bounded.

## Depends on

- [The volume Bergman space of a domain in several variables](square-integrable-holomorphic-functions.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): apply in the volume $L^2$ space of the centered polydisc, pairing the function with the constant one.

## Expansion

Attach the polydisc volume mean formula invoked from Exercise 1.2.10, p. 26, in Lemma 5.2.1, p. 161.

## Related topics

- [Pointwise bound for Bergman space functions](../bergman-space/norm-bergman-eval-le.md): the named coefficient-space bound uses normalized disc area, not arbitrary-domain Lebesgue volume.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.2, Lemma 5.2.1, pp. 161–162 (the polydisc volume estimate on p. 161); Exercise 1.2.10, p. 26.
