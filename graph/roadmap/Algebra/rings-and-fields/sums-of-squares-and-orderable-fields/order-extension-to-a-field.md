# Extending a prescribed order to a field extension

Let $K\subseteq L$ be a field extension. Fix a field order on $K$ and write $P$ for its set of nonnegative elements. This order is the restriction of a field order on $L$ if and only if $-1$ cannot be written as a finite sum

$$
\sum_{i=1}^n p_i u_i^2,\qquad p_i\in P,\quad u_i\in L.
$$

Restriction here means that the two orders give the same comparisons on $K$.

## Depends on

- [Field](../field.md)
- [Subfield](../subfield.md)
- [Strict total order](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Finite sums of squares](sum-of-squares.md)
- [When a field admits an order](field-orderability.md)

## Proof depends on

- [A proper preordering of a field is the intersection of its extending order cones](extension-and-intersection.md)

## Expansion

Schweighofer’s proof identifies the least square-containing subset of $L$ closed under sums and products and containing $P$ with the displayed weighted sums, before applying Theorem 1.2.10.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, Definition 1.3.1 and Theorem 1.3.2 with proof, p. 10; Notation 1.1.18, p. 6, specifies the weighted sum.
