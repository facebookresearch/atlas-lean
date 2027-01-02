# Max–min inequality

Let $s(0), s(1), \dots$ be a sequence of real numbers, such as a [signpost sequence](signpost-sequence.md), let $v = (v_j)$ assign a real weight to each party $j$, with support $\mathrm{supp}(v) = \{j : v_j > 0\}$, and let $x = (x_j)$ be a seat vector, with $x_j \in \mathbb{N}$. Then $x$ satisfies the *max–min inequality* if

$$\frac{s(x_j)}{v_j} \le \frac{s(x_k + 1)}{v_k} \quad\text{for all } j, k \in \mathrm{supp}(v).$$

When $\mathrm{supp}(v)$ is finite and nonempty, this is $\max_{j \in \mathrm{supp}(v)} s(x_j)/v_j \le \min_{k \in \mathrm{supp}(v)} s(x_k + 1)/v_k$; when it is empty the condition holds trivially.

## Sources

- N. Gaffke and F. Pukelsheim, "Divisor methods for proportional representation systems: An optimization approach to vector and matrix apportionment problems", *Mathematical Social Sciences* 56 (2008), 166–184, <https://doi.org/10.1016/j.mathsocsci.2008.01.004>. Section 4 (the apportionment set and the max–min inequality).
