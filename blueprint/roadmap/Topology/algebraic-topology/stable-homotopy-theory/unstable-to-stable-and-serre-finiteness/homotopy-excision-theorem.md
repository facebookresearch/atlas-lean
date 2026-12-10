# Blakers–Massey homotopy excision theorem

For a CW triad $(X; A, B)$ with $X = A \cup B$, nonempty path-connected intersection $C = A \cap B$, $(A, C)$ $m$-connected ($m \ge 1$), and $(B, C)$ $n$-connected ($n \ge 1$), the inclusion $(A, C) \hookrightarrow (X, B)$ induces an isomorphism on $\pi_q$ for $q < m + n$ and a surjection for $q = m + n$.

Let $X$ be a CW complex written as the union of two subcomplexes $A$ and $B$ with nonempty intersection $C = A \cap B$, and fix a basepoint $x_0 \in C$. Assume that $C$ is path-connected, the pair $(A, C)$ is $m$-connected for an integer $m \ge 1$, and the pair $(B, C)$ is $n$-connected for an integer $n \ge 1$ (so $\pi_i(A, C, x_0) = 0$ for $1 \le i \le m$ and $\pi_j(B, C, x_0) = 0$ for $1 \le j \le n$). Then the excision map induced by inclusion

$$
j_* \colon \pi_q(A, C, x_0) \longrightarrow \pi_q(X, B, x_0)
$$

is an isomorphism for all $1 \le q < m + n$ and a surjection for $q = m + n$. In particular, if $A$ is obtained from $C$ by attaching cells of dimension strictly greater than $m$ and $B$ from $C$ by attaching cells of dimension strictly greater than $n$, then homotopy excision holds through degree $m + n$ (isomorphism below $m + n$, surjection at $m + n$).

## Expansion

Break the proof into: (1) cellular approximation reducing to the case where $(A, C)$ has cells only in dimensions $\ge m + 1$ and $(B, C)$ only in dimensions $\ge n + 1$; (2) reduction by induction on skeleta and direct limits over finite subcomplexes to attaching a single cell of dimension strictly greater than $m$ to $C$ and a single cell of dimension strictly greater than $n$ to $C$; (3) the transverse / general-position lemma for maps $(D^q, S^{q-1}) \to (X, B)$ separating preimages of interior points of the two cells when $q \le m + n$; and (4) the corresponding surjectivity and injectivity homotopies yielding the exact Blakers–Massey range.

## Depends on

- [CW complexes](../../homotopy-theory/cw-complex.md)
- [n-connected pair of spaces](../../homotopy-theory/higher-homotopy-groups/n-connected-pair.md)
- [Relative homotopy groups of a pair of spaces](../../homotopy-theory/higher-homotopy-groups/relative-homotopy-group.md)

## Proof depends on

- [CW complexes](../../homotopy-theory/cw-complex.md)
- [A CW subcomplex is a cofibration](../../homotopy-theory/cw-pair-cofibration.md)
- [n-connected pair of spaces](../../homotopy-theory/higher-homotopy-groups/n-connected-pair.md)
- [Relative homotopy groups of a pair of spaces](../../homotopy-theory/higher-homotopy-groups/relative-homotopy-group.md)
- [Long exact sequence of homotopy groups of a pair](../../homotopy-theory/higher-homotopy-groups/homotopy-les-pair.md)

## Sources

- A. L. Blakers and W. S. Massey, [“The homotopy groups of a triad. II”](https://doi.org/10.2307/1969428), *Annals of Mathematics* **55** (1952), 192–201, Theorem I.
- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Section 4.2, Theorem 4.23, pp. 360–364.
- J. P. May, [*A Concise Course in Algebraic Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, Chapter 11, Section 1.
