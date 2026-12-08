# Map Of Eq

Let $X$ and $Y$ be topological spaces, let $f \colon X \to Y$ be continuous and let $x \in X$ and $y \in Y$ satisfy $f(x) = y$.
For every type $N$, sending the class of $p$ to the class of $f \circ p$ is a well-defined map from
`HomotopyGroup N X x` to `HomotopyGroup N Y y`; the equation $f(x) = y$ is what makes $f \circ p$ send $\partial I^N$ to $y$.

Here $N$ is a type indexing the coordinates of the cube $I^N = [0,1]^N$, and `HomotopyGroup N X x` is the set of continuous maps $p \colon I^N \to X$ sending the boundary $\partial I^N$ to the base point $x$, taken up to homotopy relative to $\partial I^N$; for $N = \{0, \dots, n-1\}$ it is $\pi_n(X, x)$. The map is a function of sets; no group structure is used.

## Sources

- [`HomotopyGroup.mapOfEq`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Homotopy/HomotopyGroupTrivial.lean#L87).
