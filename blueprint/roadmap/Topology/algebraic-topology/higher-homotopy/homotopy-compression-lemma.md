# Compression lemma: for a CW pair (X, A) and a pair (Y, B) with B nonempty, if π_n(Y, B, y_0) = 0 for all y_0 and every n such that X − A has n-cells, then every map (X, A) → (Y, B) is homotopic rel A to a map into B

Let $(X, A)$ be a CW pair and let $(Y, B)$ be a pair of topological spaces with $B \neq \emptyset$. Assume two conditions on the cells of $X \setminus A$:

- if $X \setminus A$ contains a $0$-cell, then every path component of $Y$ meets $B$;
- for every $n \ge 1$ such that $X \setminus A$ contains an $n$-cell, the relative homotopy group $\pi_n(Y, B, y_0)$ is trivial for every $y_0 \in B$.

Then every continuous map $f\colon (X, A) \to (Y, B)$ is homotopic relative to $A$ to a map whose image lies in $B$.

## Proof sketch

Induct on skeleta, assuming $f$ maps $A \cup X^{n-1}$ into $B$. Let $\Phi$ be the characteristic map of an $n$-cell of $X \setminus A$. Then $f\Phi\colon (D^n, S^{n-1}) \to (Y, B)$ represents zero in $\pi_n(Y, B, y_0)$ (for $n = 0$, a point is joined to $B$ by a path). By the compression criterion for relative homotopy groups, $f\Phi$ is homotopic rel $S^{n-1}$ into $B$. By the axiom of choice, pick such homotopies for all cells at all stages. They glue, by the universal property of attaching cells, to a homotopy on $A \cup X^n$ rel $A \cup X^{n-1}$. The homotopy extension property for CW pairs extends it to $X$. Running stage $n$ during $[1-2^{-n}, 1-2^{-n-1}]$ gives a homotopy rel $A$, continuous since $X \times I$ has the topology coherent with the $X^n \times I$.

## Expansion

A good expansion of this node links each result it uses: Homotopy relative to a subset $A$: a homotopy $H\colon X \times [0,1] \to Y$ between continuous maps of topological spaces with $H(a,t) = H(a,0)$ for all $a \in A$ and $t \in [0,1]$; Map of pairs of topological spaces $f\colon (X, A) \to (Y, B)$: a continuous map $f\colon X \to Y$ with $f(A) \subseteq B$; Universal property of attaching cells: if $X'$ is obtained from a space $X$ by attaching cells $D^n_\alpha$ along maps $\varphi_\alpha\colon S^{n-1} \to X$, then a continuous map $g\colon X \to Y$ and continuous maps $h_\alpha\colon D^n \to Y$ with $h_\alpha|_{S^{n-1}} = g \circ \varphi_\alpha$ combine into a unique continuous map $X' \to Y$; Axiom of choice; The product of two CW complexes, one of which is locally compact, is a CW complex in the product topology whose cells are the products of a cell of each factor.

## Depends on

- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](../cellular-methods/cw-subcomplex.md)
- [Path component of a point](../../general-topology/path-component.md)
- [Relative homotopy groups of a pair of spaces](relative-homotopy-group.md)

## Proof depends on

- [A CW subcomplex is a cofibration](../cofibrations/cw-pair-cofibration.md)
- [Compression criterion: a map (D^n, S^{n−1}, s_0) → (X, A, x_0) represents zero in π_n(X, A, x_0) iff it is homotopic rel S^{n−1} to a map into A](homotopy-compression-criterion.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
