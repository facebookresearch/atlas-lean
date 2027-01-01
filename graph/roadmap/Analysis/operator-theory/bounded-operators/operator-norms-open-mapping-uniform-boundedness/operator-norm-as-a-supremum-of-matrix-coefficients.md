# Operator norm as a supremum of matrix coefficients

Let $H$ be a separable complex Hilbert space with inner product linear in the second argument, and let $T\colon H\to H$ be a bounded linear operator. Its operator norm satisfies

$$
\|T\| = \sup_{\|x\|=1}\|Tx\| = \sup_{\|x\|=\|y\|=1}|\langle y,Tx\rangle|.
$$

Here $x$ and $y$ range independently over the unit sphere of $H$. We take the suprema in $[0,\infty)$, so both are zero if $H=\{0\}$.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](bounded-linear-operator.md)
- [Existence of suprema in the real line](../../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-supremum-existence.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., AMS, 2014, §2.2, (2.14), p. 66, for the case of a bounded operator defined on all of $H$. See §1.1, p. 43, for the inner product convention.
