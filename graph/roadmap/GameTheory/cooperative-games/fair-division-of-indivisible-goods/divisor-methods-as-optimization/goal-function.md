# Goal function of the divisor apportionment problem

Let $s(0), s(1), \dots$ be a sequence of real numbers, such as a [signpost sequence](signpost-sequence.md), and let $v = (v_j)$ assign a real weight to each of finitely many parties. The *goal function* takes each seat vector $x = (x_j)$, with $x_j \in \mathbb{N}$, to

$$F_v(x) = \prod_{j : v_j > 0}\ \prod_{n \le x_j,\ s(n) > 0} \frac{s(n)}{v_j},$$

the inner product running over the natural numbers $n \le x_j$ with $s(n) > 0$; an empty product is $1$. For a signpost sequence $s(0) = 0$, so a party of positive weight without a seat contributes the factor $1$.

## Sources

- N. Gaffke and F. Pukelsheim, "Divisor methods for proportional representation systems: An optimization approach to vector and matrix apportionment problems", *Mathematical Social Sciences* 56 (2008), 166–184, <https://doi.org/10.1016/j.mathsocsci.2008.01.004>. Section 5 (the goal function of problem (V)).
