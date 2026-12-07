# Subsingleton homotopy Group iff

Let $X$ and $Y$ be topological spaces, let $e \colon X \to Y$ be a homeomorphism, let $x \in X$ and let $N$ be any type. Then
`HomotopyGroup N X x` has at most one element if and only if `HomotopyGroup N Y (e x)` has at most one element.

Here $N$ is a type indexing the coordinates of the cube $I^N = [0,1]^N$, and `HomotopyGroup N X x` is the set of continuous maps $p \colon I^N \to X$ sending the boundary $\partial I^N$ to the base point $x$, taken up to homotopy relative to $\partial I^N$; for $N = \{0, \dots, n-1\}$ it is $\pi_n(X, x)$. For empty $N$ the statement says that $X$ has at most one path component exactly when $Y$ does.

## Sources

- [`Homeomorph.subsingleton_homotopyGroup_iff`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Homotopy/HomotopyGroupTrivial.lean#L172).
