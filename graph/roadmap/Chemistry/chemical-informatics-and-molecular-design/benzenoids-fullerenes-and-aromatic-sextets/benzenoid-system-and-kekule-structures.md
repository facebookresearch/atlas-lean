# Benzenoid system and Kekulé structures

A benzenoid system is the part of the hexagonal lattice on and inside one of its cycles; its Kekulé structures are its perfect matchings, and its peaks, valleys and monotone paths are read off a drawing with vertical edges.

Fix the regular hexagonal lattice in $\mathbb R^2$, drawn so that one third of its edges are vertical, and colour its vertices properly black and white. A *benzenoid system* $B=(V,E)$ is the finite plane graph formed by the vertices and edges of the lattice that lie on or inside a cycle $C$ of the lattice; $C$ is its *perimeter*, the lattice hexagons inside $C$ are its *hexagons*, of which there is at least one, and a vertex not on $C$ is *internal*. Write $\mathcal H$ for the set of hexagons, $h=\lvert\mathcal H\rvert$, $n=\lvert V\rvert$, and $n_{\mathrm b}$, $n_{\mathrm w}$ for the numbers of black and white vertices; $B$ inherits the colouring, so it is bipartite.

- A *Kekulé structure* of $B$ is a perfect matching of $B$: a set $M\subseteq E$ such that every vertex lies on exactly one edge of $M$. $K(B)$ is the number of Kekulé structures, and $B$ is *Kekuléan* if $K(B)\ge1$.
- For a Kekulé structure $M$, a cycle of $B$ is *$M$-alternating* if its edges lie alternately in $M$ and outside $M$.
- A vertex of $B$ is a *peak* if its $y$-coordinate exceeds that of each of its neighbours in $B$, and a *valley* if it is below each of them. Peaks and valleys lie on $C$ and have degree $2$.
- A *monotone path* is a path in $B$ along which the $y$-coordinate strictly decreases at every step; each step uses a vertical edge or a slanted edge downward.

For benzene ($h=1$) there are $K=2$ Kekulé structures, one peak and one valley.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry, vol. 46, Springer, 1988, Ch. 2 (*Benzenoid Systems: Basic Concepts*, pp. 8–23) and Ch. 3 (*Kekulé Structures and their Numbers: General Results*, pp. 24–32). <https://doi.org/10.1007/978-3-662-00892-8>
- Peter John and Horst Sachs, *Calculating the numbers of perfect matchings and of spanning trees, Pauling's orders, the characteristic polynomial, and the eigenvectors of a benzenoid system*, in *Advances in the Theory of Benzenoid Hydrocarbons*, Topics in Current Chemistry, vol. 153, Springer, 1990, pp. 145–179 (peaks, valleys and monotone paths). <https://doi.org/10.1007/3-540-51505-4_22>
