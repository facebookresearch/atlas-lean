# Jeffries color test characterizing sign stability

A sign pattern is sign stable if and only if it has nonpositive diagonal, opposite-signed pairs, no long cycles, a nonzero determinant term, and fails Jeffries' color test.

Let $S$ be a real $n \times n$ sign pattern with interaction digraph as usual. Call vertex $i$ self-regulating if $s_{ii} < 0$, and a pair $\{i, j\}$ a predation link if $s_{ij}s_{ji} < 0$. A coloring of the vertices black and white passes the color test if each self-regulating vertex is black, at least one vertex is white, each white vertex is joined by a predation link to at least one other white vertex, and each black vertex joined by a predation link to a white vertex is joined to at least two white vertices.

**Theorem (Jeffries, 1974; Jeffries, Klee and van den Driessche, 1977).** $S$ is sign stable if and only if all of the following hold: $s_{ii} \le 0$ for all $i$; $s_{ij}s_{ji} \le 0$ for all $i \ne j$; the digraph has no cycle of length at least $3$; no coloring of $S$ passes the color test; and some term in the expansion of $\det A$ is nonzero for matrices with pattern $S$:

$$
S \ \text{sign stable} \iff \text{(sign conditions)} \wedge \neg(\text{color test}) \wedge (\text{nonzero determinant term}).
$$

## Depends on

None.

## Proof depends on

- [Routh–Hurwitz criterion for 2×2 matrices](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Predation graphs, self-regulating vertices and the color test.
2. Necessity: a passing coloring yields realizations with purely imaginary eigenvalues.
3. Sufficiency: failing the test together with the other conditions forces all eigenvalues into the open left half-plane.

## Sources

- [C. Jeffries, *Qualitative stability and digraphs in model ecosystems*, Ecology 55 (1974), 1415-1419](https://doi.org/10.2307/1935470)
- [C. Jeffries, V. Klee and P. van den Driessche, *When is a matrix sign stable?*, Canad. J. Math. 29 (1977), 315-326](https://doi.org/10.4153/CJM-1977-035-3)
