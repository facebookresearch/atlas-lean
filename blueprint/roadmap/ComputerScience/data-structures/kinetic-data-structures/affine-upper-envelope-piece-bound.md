# An upper envelope of affine functions has at most one piece per input

The upper envelope of $k\geq 1$ distinct affine functions of one real variable on an interval is the function obtained by taking their pointwise maximum. In its sequence of maximal pieces, isolated ties do not contribute a piece. This sequence has at most $k$ pieces and at most $k-1$ changes between pieces. On a right-unbounded interval, using the larger slope at each tie gives the winner of the next piece and creates no extra winner change at the tie.

For the bound, negate the functions and consider their lower envelope. No pair of distinct affine functions intersects more than once. Its sequence is therefore an order-one Davenport–Schinzel sequence, of length at most $\lambda_1(k)=k$. At a crossing of affine functions with different slopes, the greater slope gives the larger value immediately to the right, so the stated convention agrees with the piece on that side.

## Proof depends on

- [Lower envelopes of functions are Davenport–Schinzel sequences](../../computational-geometry/davenport-schinzel-sequences/lower-envelopes-of-functions-are-davenport-schinzel-sequences.md)
- [Davenport–Schinzel lengths of order one and two](../../computational-geometry/davenport-schinzel-sequences/davenport-schinzel-lengths-of-order-one-and-two.md)

## Sources

- L. J. Guibas, "Kinetic data structures: a state of the art report", §5, on upper envelopes in the time–position plane. <https://doi.org/10.1201/9781439863886-22>
