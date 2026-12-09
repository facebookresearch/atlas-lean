# Cellular approximation theorem: every map of CW complexes is homotopic to a cellular map, by a homotopy that is stationary on any subcomplex on which the map is already cellular

Let $X$ and $Y$ be CW complexes with skeleta $X^n$ and $Y^n$, and let $f\colon X \to Y$ be a continuous map. Let $A \subseteq X$ be a subcomplex, possibly empty, such that $f|_A$ is cellular, meaning $f(A \cap X^n) \subseteq Y^n$ for every $n \ge 0$. Then $f$ is homotopic relative to $A$ to a cellular map $g\colon X \to Y$, so that $g(X^n) \subseteq Y^n$ for every $n \ge 0$. In particular, taking $A = \emptyset$, every continuous map between CW complexes is homotopic to a cellular map.

## Proof sketch

Induct on $n$: suppose $f$ is already cellular on $A \cup X^{n-1}$. For an $n$-cell $e$ of $X$ not in $A$, the set $f(\bar e)$ is compact, so it meets only finitely many cells of $Y$. Apply the missing-a-point lemma to those cells of dimension $> n$, highest first, and push radially off the missed points; this gives homotopies rel $X^{n-1}$ of $f|_{\bar e}$ into $Y^n$. By the axiom of choice, choose one such homotopy for every such $e$ simultaneously. These glue, since continuity is checked on closed cells, to a homotopy on $A \cup X^n$ rel $A \cup X^{n-1}$. The homotopy extension property for CW pairs extends it over $X$. Run stage $n$ during $[1 - 2^{-n}, 1 - 2^{-n-1}]$. The result is continuous because $X \times I$ is a CW complex and each $X^n \times I$ sees finitely many stages.

## Expansion

A good expansion of this node links each result it uses: Cellular map between CW complexes: a continuous map $f\colon X \to Y$ with $f(X^n) \subseteq Y^n$ for every $n$; Homotopy relative to a subset $A$: a homotopy $H\colon X \times [0,1] \to Y$ between continuous maps of topological spaces with $H(a,t) = H(a,0)$ for all $a \in A$ and $t \in [0,1]$; Axiom of choice; Every compact subset of a CW complex meets only finitely many cells, and hence lies in a finite subcomplex; A subset of a CW complex is open (closed) iff its preimage under the characteristic map of every cell is open (closed) in the corresponding disc; Missing-a-point lemma: if $Y$ is obtained from a space $Z$ by attaching a cell $e^k$, every continuous map $f\colon I^n \to Y$ with $n < k$ is homotopic rel $f^{-1}(Z)$ to a map whose image misses a point of $e^k$; The product of two CW complexes, one of which is locally compact, is a CW complex in the product topology whose cells are the products of a cell of each factor.

## Depends on

- [CW complexes](cw-complex.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](cw-subcomplex.md)

## Proof depends on

- [A CW subcomplex is a cofibration](../cofibrations/cw-pair-cofibration.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
