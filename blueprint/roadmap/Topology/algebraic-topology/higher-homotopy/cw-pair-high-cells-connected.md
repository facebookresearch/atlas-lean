# A CW pair (X, A) in which every cell of X − A has dimension greater than n is n-connected

Let $(X, A)$ be a CW pair and let $n \ge 0$ be an integer. Suppose every cell of $X$ that is not in the subcomplex $A$ has dimension greater than $n$. Then $(X, A)$ is an $n$-connected pair. That is, every path component of $X$ contains a point of $A$, and the relative homotopy groups satisfy $\pi_i(X, A, x_0) = 0$ for all $1 \le i \le n$ and every basepoint $x_0 \in A$.

## Proof sketch

All $0$-cells of $X$ lie in $A$. Cellular approximation applied to a map from a point joins each point of $X$ by a path to a $0$-cell, so each path component of $X$ meets $A$. For $x_0 \in A$, cellular approximation in $A$ gives a path in $A$ to a $0$-cell $x_1$. Change of basepoint for relative homotopy groups then lets us take $x_0 = x_1$. Give $D^i$ cells $s_0, e^{i-1}, e^i$ with $\partial D^i$ a subcomplex, and take $f\colon (D^i, \partial D^i, s_0) \to (X, A, x_0)$. Cellular approximation rel $\{s_0\}$ deforms $f|_{\partial D^i}$ in $A$ rel $s_0$ to a cellular map. Extend this by the homotopy extension property for CW pairs, then deform rel $\partial D^i$ into $X^i \subseteq A$. All homotopies fix $s_0$, so the compression criterion gives $[f] = 0$.

## Expansion

A good expansion of this node links each result it uses: Change of basepoint for relative homotopy groups: a path $\gamma$ in $A$ from $x_0$ to $x_1$ induces a bijection $\pi_n(X, A, x_1) \to \pi_n(X, A, x_0)$, a group isomorphism for $n \ge 2$, depending only on the homotopy class of $\gamma$ rel endpoints.

## Depends on

- [CW complexes](../cellular-methods/cw-complex.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](../cellular-methods/cw-subcomplex.md)
- [n-connected pair of spaces](n-connected-pair.md)

## Proof depends on

- [Cellular approximation theorem: every map of CW complexes is homotopic to a cellular map, by a homotopy that is stationary on any subcomplex on which the map is already cellular](../cellular-methods/cellular-approximation-theorem.md)
- [A CW subcomplex is a cofibration](../cofibrations/cw-pair-cofibration.md)
- [Compression criterion: a map (D^n, S^{n−1}, s_0) → (X, A, x_0) represents zero in π_n(X, A, x_0) iff it is homotopic rel S^{n−1} to a map into A](homotopy-compression-criterion.md)
- [Path component of a point](../../general-topology/path-component.md)
- [Relative homotopy groups of a pair of spaces](relative-homotopy-group.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
