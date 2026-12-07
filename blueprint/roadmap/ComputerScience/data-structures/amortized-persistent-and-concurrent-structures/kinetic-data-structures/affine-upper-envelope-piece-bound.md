# An upper envelope of affine functions has at most one piece per input

The upper envelope of $k\geq 1$ distinct affine functions of one real variable on an interval is the function obtained by taking their pointwise maximum. In its sequence of maximal pieces, isolated ties do not contribute a piece. This sequence has at most $k$ pieces and at most $k-1$ changes between pieces. On a right-unbounded interval, using the larger slope at each tie gives the winner of the next piece and creates no extra winner change at the tie.

For the bound, negate the functions and consider their lower envelope. No pair of distinct affine functions intersects more than once. Its sequence is therefore an order-one Davenport–Schinzel sequence, of length at most $\lambda_1(k)=k$. At a crossing of affine functions with different slopes, the greater slope gives the larger value immediately to the right, so the stated convention agrees with the piece on that side.

## Proof depends on

- [Lower envelopes of functions are Davenport–Schinzel sequences](../../../computational-geometry-and-graphics/planar-and-combinatorial-geometry/davenport-schinzel-sequences/lower-envelopes-of-functions-are-davenport-schinzel-sequences.md)
- [Davenport–Schinzel lengths of order one and two](../../../computational-geometry-and-graphics/planar-and-combinatorial-geometry/davenport-schinzel-sequences/davenport-schinzel-lengths-of-order-one-and-two.md)

## Sources

- L. J. Guibas, "Kinetic data structures: a state of the art report", §5, on upper envelopes in the time–position plane. <https://doi.org/10.1201/9781439863886-22>
- [*Computational Geometry*, ETH Zürich, autumn 2013, Chapter 12](https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2012.pdf): Observation 12.3 maps lower envelopes to Davenport–Schinzel sequences, and Lemma 12.5 gives $\lambda_1(k)=k$. Apply the bound to the negated trajectories for the upper envelope.
- [J. Erickson, *CS 573: Topics in Algorithms: Advanced Data Structures*, Lecture 11, scribed by Tracy Grauman (Spring 2006)](https://jeffe.cs.illinois.edu/teaching/datastructures/2006/notes/11-kineticds.pdf), §11.3.2, on the faster-growing contender winning immediately after a tie.
