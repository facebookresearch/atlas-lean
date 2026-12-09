# Subsingleton homotopy Group

Let $E$ be a real vector space with a topology in which addition and scalar multiplication by reals are continuous, let
$s \subseteq E$ be convex and let $x$ be a point of $s$. Then, for every type $N$, `HomotopyGroup N s x` of the subspace $s$
based at $x$ has at most one element.

Here $N$ is a type indexing the coordinates of the cube $I^N = [0,1]^N$, and `HomotopyGroup N X x` is the set of continuous maps $p \colon I^N \to X$ sending the boundary $\partial I^N$ to the base point $x$, taken up to homotopy relative to $\partial I^N$; for $N = \{0, \dots, n-1\}$ it is $\pi_n(X, x)$. For empty $N$ this includes that $s$ is path-connected.

## Sources

- [`Convex.subsingleton_homotopyGroup`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Homotopy/HomotopyGroupTrivial.lean#L216).
