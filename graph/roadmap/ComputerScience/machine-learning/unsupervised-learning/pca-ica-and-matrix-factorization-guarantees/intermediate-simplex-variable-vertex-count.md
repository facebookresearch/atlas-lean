# The 3-SAT simplex construction forces three vertices per variable

**Lemma (Vavasis, §3, proof of Theorem 4).** Take a 3-SAT instance with $p\ge 1$ variables $x_i$ and $q$ clauses $c_j$, each on three distinct variables. Use coordinates $(s,t,u,v)$ in $\mathbb R^{3p+q}$, with $p$ entries each in $s,t,u$ and $q$ in $v$. Write $\mathbf 1_d$ for the all-ones vector of length $d$. The outer polyhedron $P$ is defined by the coordinatewise inequalities $0\le s\le u$, $0\le t\le u$, $0\le u\le\mathbf 1_p$, $v\ge 0$, and the clause inequalities

$$
s_i-2t_i\le v_j\quad\text{if }\neg x_i\text{ occurs in }c_j,\qquad
2t_i-2s_i-u_i\le v_j\quad\text{if }x_i\text{ occurs in }c_j.
$$

The prescribed points are the origin; the coordinate unit vector $h_j$ along each $v_j$ axis; the point

$$
\left(\frac{\mathbf 1_p}{4p},\frac{\mathbf 1_p}{4p},\frac{\mathbf 1_p}{2p},\frac{5\mathbf 1_q}{16p}\right);
$$

and, for each $i$, four points with $v=\mathbf 1_q$ and all variable coordinates outside $(s_i,t_i,u_i)$ zero. Their $(s_i,t_i,u_i)$ triples are

$$
(0,1/4,1/2),\quad (1/2,1/4,1/2),\quad (1/4,1/8,1/2),\quad (1/4,3/8,1/2).
$$

Any $(3p+q)$-simplex $T$ contained in $P$ and containing all the prescribed points has the following vertices: the origin, one vertex $\lambda_j h_j$ with $\lambda_j\ge 1$ for each clause $j$, and exactly three vertices for each $i$ whose only nonzero variable coordinates lie in $(s_i,t_i,u_i)$ and whose projection onto that triple is nonzero.

## Proof

All vertices of $T$ are coordinatewise nonnegative. A convex combination can therefore have a zero coordinate only if each vertex used with positive weight has zero in that coordinate. Applying this to the origin forces the origin to be a vertex. Applying it to $h_j$ forces at least one vertex on the $v_j$ axis with coordinate at least $1$.

For each $i$, the four prescribed points for that variable can use only vertices whose variable coordinates vanish outside $(s_i,t_i,u_i)$. Their projections onto that triple span $\mathbb R^3$: the first three displayed triples are linearly independent. At least three vertices with nonzero projection onto the triple are therefore needed for each $i$. These groups are disjoint from one another and from the vertices already counted on the clause axes and at the origin. Their lower bounds total $1+q+3p$, exactly the number of vertices of $T$, so every bound is attained.

## Sources

- S. A. Vavasis, *On the complexity of nonnegative matrix factorization*, SIAM Journal on Optimization 20(3) (2009), §3, equations (3)–(4), the affine-span verification, and the vertex count at the start of the proof of Theorem 4 ([arXiv v2](https://arxiv.org/pdf/0708.4149v2), pp. 7–9). <https://doi.org/10.1137/070709967>
