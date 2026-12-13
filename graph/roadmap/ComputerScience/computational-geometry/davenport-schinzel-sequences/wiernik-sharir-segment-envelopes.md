# Wiernik–Sharir realization of order-three Davenport–Schinzel sequences by segments

Lower envelopes of n line segments in the plane can have order n times inverse Ackermann many pieces, so the order-three Davenport–Schinzel upper bound for segment envelopes is attained up to a constant factor.

**Theorem (Wiernik and Sharir, 1988).** Let $\alpha$ be the inverse Ackermann function. Standard variants of $\alpha$ differ by bounded amounts, which does not affect the statement, since $\alpha \ge 1$ for large $n$. There is a constant $c > 0$ such that for every $n \ge 1$ there is a set of $n$ non-vertical line segments in the plane, any two meeting in at most one point, whose lower envelope (the pointwise minimum of the partial linear functions they define, over the union of their $x$-projections) consists of at least $c\, n\, \alpha(n)$ maximal pieces.

This lower bound is the new content. The matching upper bound $O(n\, \alpha(n))$ is the separate fact that the sequence of segments along the envelope is an $(n, 3)$ Davenport–Schinzel sequence, together with $\lambda_3(n) = O(n\, \alpha(n))$. The theorem realizes particular sequences, those of the Hart–Sharir lower-bound construction, by segments. It does not assert that every $(n, 3)$ Davenport–Schinzel sequence arises as the envelope sequence of segments.

## Expansion

The construction realizes geometrically the Hart–Sharir recursive construction of $(n, 3)$ Davenport–Schinzel sequences of length $\Omega(n\, \alpha(n))$. Segments are placed in bundles of almost parallel segments. Each composition step of the combinatorial construction is simulated by applying a projective transformation, which preserves the combinatorics of lower envelopes in the relevant region, and by fanning out bundles so that the required order of appearances on the envelope is obtained. Adding segments whose $x$-projections are disjoint from the construction adds envelope pieces without removing any, which passes from the sizes produced by the recursion to all $n$.

Key unstated prerequisites needed before this node is ready for formalization:

- Lower envelopes of partially defined functions and their Davenport–Schinzel structure
- The Hart–Sharir lower-bound construction for order $3$
- Projective transformations that preserve envelope combinatorics in a region

## Depends on

- [Lower envelopes of partially defined functions](lower-envelopes-of-partially-defined-functions.md)
- [Order-three Davenport–Schinzel sequences have length $\Theta(n\,\alpha(n))$](order-three-davenport-schinzel-sequences-have-length-theta-n-alpha-n.md)
- [Inverse Ackermann function](inverse-ackermann-function.md)

## Proof depends on

- [Lower envelopes of partially defined functions](lower-envelopes-of-partially-defined-functions.md)
- [Order-three Davenport–Schinzel sequences have length $\Theta(n\,\alpha(n))$](order-three-davenport-schinzel-sequences-have-length-theta-n-alpha-n.md)
- [Inverse Ackermann function](inverse-ackermann-function.md)
- [Lower envelopes of functions are Davenport–Schinzel sequences](lower-envelopes-of-functions-are-davenport-schinzel-sequences.md)

## Sources

- A. Wiernik and M. Sharir, "Planar realizations of nonlinear Davenport–Schinzel sequences by segments", *Discrete & Computational Geometry* 3 (1988), 15–47, [https://doi.org/10.1007/bf02187894](https://doi.org/10.1007/bf02187894) (main theorem).
