# Three-dimensional chaos game representation of proteins

**Construction.** Place the 20 amino acids $\Omega$ at the vertices of a regular dodecahedron inscribed in the unit ball $B$ centred at $X_0 = (1,1,1)$. For a protein $\omega_1\omega_2\cdots\omega_N$, define the chaos game points

$$X_0 = (1,1,1), \qquad X_n = (1-u)\,\omega_n + u\, X_{n-1}, \quad n \ge 1,$$

with contraction parameter

$$u = \frac{\sqrt5 - 1}{\sqrt5 + 2\sqrt3 - 1} \approx 0.263.$$

The *ball controlled by* $\omega$ is $B_\omega$, centred at $u X_0 + (1-u)\omega$ with radius $u$; the ball controlled by a dipeptide $\omega_1\omega_2$ is $B_{\omega_1\omega_2}$, centred at $u(1-u)(\omega_1 - X_0) + (u X_0 + (1-u)\omega_2)$ with radius $u^2$.

**Theorem.** For every amino acid sequence of length $N$:

1. $B_\omega$ is inscribed in $B$ at the vertex $\omega$, and $B_{\omega_1\omega_2}$ is inscribed in $B_{\omega_2}$;
2. $X_n \in B_{\omega_n}$ for $1 \le n \le N$, and $X_n \in B_{\omega_{n-1}\omega_n}$ for $2 \le n \le N$;
3. the balls of distinct amino acids have disjoint interiors, and balls of adjacent vertices are tangent;
4. the number of occurrences of $\omega$ (respectively of the dipeptide $\omega_1\omega_2$) equals the number of points $X_n$ in $B_\omega$ (respectively in $B_{\omega_1\omega_2}$);
5. the point $X_n$ determines the prefix $\omega_1\cdots\omega_n$.

## Remarks

Sun, Pei, He and Yau place the twenty amino acids at the vertices of a regular dodecahedron inscribed in $B$ (Section 2.1, Fig. 1 and Table 1, which lists the coordinates of the vertices to four decimals), generate the chaos game points by their Eq. (1), define the balls controlled by amino acids and dipeptides in Definitions 1 and 2, and prove items 1, 2, 4 and 5 as parts (1)–(4), (6) and (7) of their Theorem 1. Its part (5) states that $B_{\omega_1} \cap B_{\omega_2} = \emptyset$ whenever $\omega_1 \ne \omega_2$ and, more precisely, that the balls $B_{\omega_1}$ and $B_{\omega_2}$ are tangent when the vertices $\omega_1$ and $\omega_2$ are adjacent; Definition 1 does not say whether its balls are open or closed: for open balls both sentences hold, while for closed balls the first fails for adjacent vertices, see the Expansion, and item 3 states what holds in either reading.

## Expansion

Since $X_n - (uX_0 + (1-u)\omega_n) = u(X_{n-1} - X_0)$ and $\|X_{n-1} - X_0\| \le 1$ by induction, $X_n$ lies in $B_{\omega_n}$; iterating once more places it in the radius-$u^2$ ball of the last two letters. Two adjacent vertices are at distance $a$, so the centres of their controlled balls are at distance $(1-u)a$, and tangency $2u = (1-u)a$ gives $u = a/(2+a)$, which equals the stated closed form; non-adjacent vertices are farther apart, so all controlled balls are interior-disjoint. Disjointness at every scale makes the address of $X_n$ unique, which yields both counting statements and the recovery of the prefix, exactly as the quadrant structure does for the two-dimensional DNA representation with $u = 1/2$. Dipeptide counts read off the image give a 400-dimensional feature vector for alignment-free protein comparison.

The following is derived here, not stated in the source. One realization of the dodecahedron places the amino acids at the points $X_0 + d/\sqrt3$, where $d$ runs over $(\pm 1/\varphi, \pm\varphi, 0)$, $(\pm\varphi, 0, \pm 1/\varphi)$, $(0, \pm 1/\varphi, \pm\varphi)$ and $(\pm1, \pm1, \pm1)$, $\varphi = (1 + \sqrt5)/2$; rounded to four decimals these are the coordinates of Table 1. Its edge length is $a = 4/(\sqrt3(1+\sqrt5)) \approx 0.7136$, every vertex is at distance $1$ from $X_0$, and each vertex is at distance $a$ from exactly three others. For adjacent vertices $\omega_1$ and $\omega_2$ the centres of $B_{\omega_1}$ and $B_{\omega_2}$ are at distance $(1-u)a = 2u$, the sum of the radii, so the two balls share the midpoint of their centres if they are closed, and are disjoint and tangent there if they are open; in either reading their interiors are disjoint.

Statement prerequisites:

- [Regular convex polytope](../../../../Geometry/discrete-geometry/part-01/platonic-solids-and-regular-polytopes/is-regular.md)

## Sources

- Z. Sun, S. Pei, R. L. He, S. S.-T. Yau, "A novel numerical representation for proteins: three-dimensional chaos game representation and its extended natural vector", Computational and Structural Biotechnology Journal 18 (2020) 1904–1913, Section 2.1: Eq. (1), Fig. 1, Table 1, Definitions 1–2 and Theorem 1, <https://doi.org/10.1016/j.csbj.2020.07.004>, PMCID PMC7390779.
