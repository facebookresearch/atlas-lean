# Cubic absorption time of the Moran process on the double star

For an integer $k \ge 1$, the *double star* $D_k$ has vertex set $L_1 \cup L_2 \cup \{x_1, x_2\}$ with $|L_1| = |L_2| = k$; every vertex of $L_i$ is joined to the centre $x_i$, and $x_1$ is joined to $x_2$. Thus $|V(D_k)| = 2k+2$ and $D_k$ consists of two $k$-leaf stars joined at their centres.

**Theorem.** Let $r > 1$ and let the Moran process (reproducer chosen proportional to fitness, offspring placed on a uniformly random neighbour) on $D_k$ start from a single mutant of fitness $r$ at a uniformly random vertex. Then the expected absorption time (time to fixation or extinction) is at least

$$
\frac{(r-1)^2}{2^5 r^4}\,|V(D_k)|^3 .
$$

## Expansion

The initial mutant lies on a leaf of one star with probability $k/(k+1) \ge 1/2$, and a mutant on a leaf (degree $1$) goes extinct with probability at most $1/r$. The process cannot fixate before a leaf of the other star becomes a mutant, and while the mutants occupy only the first star, each step starts a successful invasion of the second star with probability at most $r^2/(2(k+1)^3)$, of order $1/n^3$ rather than $1/n^2$: the centre $x_1$ must spawn a mutant onto $x_2$ (probability at most $r/(2(k+1)^2)$), and $x_2$ must then spawn before any leaf of the second star does (probability less than $r/(k+1)$). So fixation before time $C(k+1)^3$, $C = (r-1)/r^3$, has probability at most $(r-1)/(2r)$, and the expected absorption time from such a start is at least $C(k+1)^3(1 - 1/r - (r-1)/(2r)) = \frac{(r-1)^2}{2r^4}(k+1)^3$, which gives the bound since $|V(D_k)| = 2(k+1)$. The bound shows that the general upper bound $n^{3+o(1)}$ on the expected absorption time on connected undirected graphs (same paper, Theorem 1) cannot be improved beyond the $o(1)$ in the exponent.

## Sources

- Leslie Ann Goldberg, John Lapinskas and David Richerby, *Phase Transitions of the Moran Process and Algorithmic Consequences*, arXiv:1804.02293, Theorem 44 (Section 5). <https://doi.org/10.48550/arXiv.1804.02293> Published version: Random Structures & Algorithms 56 (2019) 597–647, <https://doi.org/10.1002/rsa.20890>.
