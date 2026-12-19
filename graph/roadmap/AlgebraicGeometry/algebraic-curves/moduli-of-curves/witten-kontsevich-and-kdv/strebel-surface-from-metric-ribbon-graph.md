# Reconstructing a Strebel surface from a metric ribbon graph

**Lemma (Mulase–Penkava, §5, Theorem 5.1, Step 1, pp. 908–910).** Let $\Gamma$ be a finite connected ribbon graph with vertex valences at least three and a positive length $\ell_e$ for each edge $e$ of $\Gamma$. Suppose its oriented thickening has genus $g$ and $n\ge 1$ boundary components labeled $1,\ldots,n$, with $2g-2+n>0$. Gluing strips of widths $\ell_e$ using the cyclic orders and boundary cycles of $\Gamma$ gives a compact connected Riemann surface of genus $g$ with $n$ distinct ordered marked points, one for each labeled boundary component, and a Strebel differential $q$ whose critical metric ribbon graph is $\Gamma$. The perimeter at each marked point is the sum of the lengths of the edge occurrences in its boundary cycle.

**Construction.** Orient each edge $e$ and represent it by the real interval $(0,\ell_e)$ in the strip $0<\operatorname{Re}z<\ell_e$. On each strip the reconstructed differential $q$ is given by $(dz)^2$. Reversing the orientation replaces $z$ by $\ell_e-z$ and preserves the differential. At a vertex of valence $m$, let $z_j$ be the outgoing strip coordinate for half-edge $j$, numbered in cyclic order from $1$ to $m$. Use the coordinate $w=e^{2\pi i(j-1)/m}z_j^{2/m}$, with the power positive on the positive real axis. The vertex chart has differential $\frac{m^2}{4}w^{m-2}(dw)^2$, so the vertex becomes a zero of order $m-2$ (equations (5.4)–(5.5)).

For one boundary cycle, read its $h$ edge occurrences in boundary order, with lengths $b_1,\ldots,b_h$. Set $s_0=0$, $s_k=b_1+\cdots+b_k$ for $1\le k\le h$, and $P=s_h$. Orient the strip coordinate $z_k$ along the $k$th occurrence, so that the incident half-strip lies above the real axis. The coordinates glue around the face by

$$
 u=\exp\!\left(\frac{2\pi i}{P}(s_{k-1}+z_k)\right),
 \qquad q=-\frac{P^2}{4\pi^2}\left(\frac{du}{u}\right)^2.
$$

Filling the center $u=0$ adds a marked double pole. Circles about that center have $q$-length $P$ (equations (5.6)–(5.8)). Both sides of every strip are used by the face gluings. The strips, vertex charts, and filled face disks form the compact surface in equation (5.9): topologically this caps the boundary circles of the connected oriented thickening, so the surface is connected of genus $g$ and the distinct disk centers inherit the order of the boundary labels. The real strip segments recover exactly the edges with their original lengths and cyclic orders.

## Depends on

- [The critical ribbon graph and its face perimeters](strebel-critical-graph-and-face-perimeters.md)
- [Strebel differentials with prescribed perimeters](strebel-differentials-with-prescribed-perimeters.md)

## Sources

- M. Mulase and M. Penkava, *Ribbon graphs, quadratic differentials on Riemann surfaces, and algebraic curves defined over $\overline{\mathbb{Q}}$*, Asian J. Math. 2 (1998), §5, Theorem 5.1, Step 1, especially equations (5.4)–(5.9), pp. 908–910, [https://doi.org/10.4310/AJM.1998.v2.n4.a11](https://doi.org/10.4310/AJM.1998.v2.n4.a11).
