# The star tree minimizes increasing leaf depth metaconcepts

Let $f:\mathbb{R}_{\ge0}\to\mathbb{R}$ be increasing on $\mathbb{R}_{\ge1}$ and let $\Phi^{\Delta}_f$ be the [leaf depth metaconcept](leaf-depth-metaconcept.md). For every $n\ge1$, the star tree $T^{star}_n$ minimizes $\Phi^{\Delta}_f$ on $\mathcal{T}^\ast_n$; if $f$ is strictly increasing on $\mathbb{R}_{\ge1}$, it is the unique minimizer. The minimum value is $n\,f(1)$ for $n\ge2$ and $f(0)$ for $n=1$.

## Depends on

- [Leaf depth metaconcept](leaf-depth-metaconcept.md)

## Proof depends on

None.

## Expansion

For $n\ge2$ every leaf of the star has depth $1$, the least possible, and any other tree has a leaf of depth at least $2$; so the star's sequence $(1,\dots,1)$ is entrywise smallest and somewhere strictly smaller. The source's Proposition 3.33, part 3, prints the minimum as $n\cdot f(1)$; that formula refers to $n\ge2$, where the source's $f$ is defined on $\mathbb{R}_{\ge1}$ (Section 2.1, p. 8). For $n=1$ the single tree has the value $f(0)$. Strict increase is needed for uniqueness: as a derived example, a constant $f$ gives every tree the same value. With $f(\delta)=\delta$ this gives the unique minimality of the star for the Sackin index on arbitrary trees.

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Proposition 3.32 (p. 42) and Proposition 3.33, part 3 (p. 43); domain of $f$, Section 2.1 (p. 8).
