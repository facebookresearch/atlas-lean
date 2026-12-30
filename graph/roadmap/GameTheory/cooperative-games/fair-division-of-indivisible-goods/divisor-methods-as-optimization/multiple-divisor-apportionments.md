# Multiple divisor apportionments occur exactly at ties

Let $s$ be a [signpost sequence](signpost-sequence.md) and let $v$ give a nonnegative weight to each of finitely many parties, with at least one positive weight. Write $J=\{j:v_j>0\}$. Let the house size $h$ be a nonnegative integer.

Take $x$ in the [divisor apportionment set](divisor-apportionment-set.md) $A_v(h)$. A different vector $y\in A_v(h)$ exists if and only if the [max–min inequality](max-min-inequality.md) is tight.

$$
\max_{j\in J}\frac{s(x_j)}{v_j}=\min_{j\in J}\frac{s(x_j+1)}{v_j}.
$$

Gaffke and Pukelsheim (Corollary 5.2) include the house size assumption of Section 3, that $h\ge |J|$ when $s(1)=0$; because any house size $h$ with $x \in A_v(h)$ automatically satisfies it, the statement without that separate hypothesis is derived here.

## Sources

- N. Gaffke and F. Pukelsheim, "Divisor methods for proportional representation systems: An optimization approach to vector and matrix apportionment problems", *Mathematical Social Sciences* 56 (2008), 166–184, <https://doi.org/10.1016/j.mathsocsci.2008.01.004>. [Corollary 5.2, pp. 173–174](https://www.math.uni-augsburg.de/htdocs/emeriti/pukelsheim/2008b.pdf#page=9).
