# The quadrant tiling problem

A quadrant tiling instance is a triple $P=(T,H,V)$, where $T$ is a finite set of tile types and $H,V\subseteq T\times T$ specify the allowed horizontal and vertical pairs. A solution is a function $\tau:\mathbb N\times\mathbb N\to T$ such that, for every $i,j\geq 0$,

$$
(\tau(i,j),\tau(i+1,j))\in H,\qquad (\tau(i,j),\tau(i,j+1))\in V.
$$

The decision problem asks whether the given triple has a solution. There is no prescribed tile at the origin.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §6.2, Definition 26 (p. 750).
