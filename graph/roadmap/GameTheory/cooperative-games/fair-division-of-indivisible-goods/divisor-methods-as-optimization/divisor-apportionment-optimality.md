# Divisor apportionments are the optimal seat vectors

Let $s$ be a [signpost sequence](signpost-sequence.md) and let $v$ give a nonnegative weight to each of finitely many parties, with at least one positive weight. Write $J=\{j:v_j>0\}$. Let the house size $h$ be a nonnegative integer, with $h\ge |J|$ when $s(1)=0$.

For a [feasible](feasible-seat-vector.md) seat vector $x$, the following three conditions are equivalent.

1. $x$ belongs to the [divisor apportionment set](divisor-apportionment-set.md) $A_v(h)$.
2. The [max–min inequality](max-min-inequality.md) $\max_{j\in J}s(x_j)/v_j\le\min_{j\in J}s(x_j+1)/v_j$ holds.
3. $F_v(x)\le F_v(y)$ for every feasible seat vector $y$.

Thus $A_v(h)$ is precisely the set of feasible minimizers of the [goal function](goal-function.md) $F_v$, and it is nonempty.

## Sources

- N. Gaffke and F. Pukelsheim, "Divisor methods for proportional representation systems: An optimization approach to vector and matrix apportionment problems", *Mathematical Social Sciences* 56 (2008), 166–184, <https://doi.org/10.1016/j.mathsocsci.2008.01.004>. [Theorem 5.1 and the paragraph following its proof, pp. 172–173](https://www.math.uni-augsburg.de/htdocs/emeriti/pukelsheim/2008b.pdf#page=8).
