# CW complexes

Start with a discrete space $X^0$. At stage $n\geq 1$, choose maps
$S^{n-1}\to X^{n-1}$, one for each $n$-cell, and form $X^n$ by pushing
out the coproduct of the inclusions $S^{n-1}\subset D^n$ along these maps.
The union $X=\bigcup_n X^n$ has the weak topology: a subset is closed if
its intersection with each $X^n$ is closed in $X^n$. These choices give
a CW structure, with skeleton $X^n$ and a characteristic map $D^n\to X$
for each cell. A subcomplex is a union of cells that contains the image
of each of their characteristic maps.

The skeletal construction records a chosen CW structure. [Admitting a CW structure](../solid-condensed-homology-of-cw-complexes/is-cwtop-cat.md) forgets that choice.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Chapter 0, “Cell Complexes”.
