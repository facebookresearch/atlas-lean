# Cubic absorption time of the Moran process on the double star

For an integer $k \ge 1$, let $D_k$ consist of two disjoint stars, each with $k$ leaves, with an extra edge joining their centres. Write $V$ for its vertex set, so $|V|=2k+2$.

**Theorem.** Let $r>1$ be real and let $t$ be a real-valued function on the subsets of $V$ satisfying the following absorption-time equations:

- $t(\varnothing)=t(V)=0$.
- For every other mutant set $S$, give each vertex in $S$ fitness $r$ and every other vertex fitness $1$. Choose a vertex with probability proportional to its fitness and copy its mutant or resident status to a uniformly chosen neighbour. Then $t(S)$ is one plus the probability-weighted average of $t$ on the resulting mutant sets, including steps that leave $S$ unchanged.

The average of this solution over the singleton sets satisfies

$$
\frac{1}{2k+2}\sum_{v\in V} t(\{v\}) \;\ge\;
\frac{(r-1)^2}{2^5 r^4}\,(2k+2)^3 .
$$

## Sources

- Leslie Ann Goldberg, John Lapinskas and David Richerby, *Phase Transitions of the Moran Process and Algorithmic Consequences*, [arXiv:1804.02293v4](https://arxiv.org/abs/1804.02293v4), §5, Theorem 44, pp. 29–30 (bound for the expected absorption time; the conditional form for solutions of the equations is derived here).
