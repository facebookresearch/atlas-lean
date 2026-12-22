# Pulling a root back under the reciprocal-sum map

On $\mathbb P^1(\mathbb F_{2^r})$ put $\vartheta(0)=\vartheta(\infty)=\infty$ and $\vartheta(z)=z+z^{-1}$ for finite nonzero $z$. If an irreducible $f\in\mathbb F_2[X]$ of degree $n$ has a root $\alpha\in\mathbb F_{2^n}$, and $\beta\in\mathbb F_{2^{2n}}^\times$ satisfies $\vartheta(\beta)=\alpha$, then $f^Q(\beta)=0$. The direction of the graph edge is from the new root $\beta$ to the old root $\alpha$.

## Depends on

- [The binary Q-transform](the-binary-transform.md)
- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Field theory reading route](../../../../extensions-and-closure/field-theory-reading-route.md), §1, for roots and minimal polynomials.
- [Functional graphs: transient depth, cycles and canonical cycle representatives](../../../../../GraphTheory/directed-graphs/functional-graphs/functional-graph-transient-depth-and-cycles.md)

## Proof depends on

- [The binary Q-transform](the-binary-transform.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Expansion

Evaluate the transform at the nonzero element $\beta$. The value is $\beta^n f(\vartheta(\beta))$; it vanishes because the latter factor evaluates at the given root. Keep the exceptional projective values out of this calculation.

## Sources

- S. Ugolini, [*Sequences of binary irreducible polynomials*](https://arxiv.org/pdf/1204.6692v2), arXiv:1204.6692v2 (1 September 2012), §2, p. 2, definition of the map; §3, Lemma 3.4 and proof, p. 3. Published in *Discrete Mathematics* 313 (2013), 2656–2662.
