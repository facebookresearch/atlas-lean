# The derivative and a primitive of a Laurent series on an annulus

Fix $p\in\mathbb C$ and $0\le r_1<r_2\le\infty$. On $A=\{z:r_1<|z-p|<r_2\}$, suppose $f(z)=\sum_{n\in\mathbb Z}c_n(z-p)^n$ with complex coefficients and uniform convergence on each compact subset of $A$. The negative and nonnegative tails are summed separately.

Then $f$ is holomorphic on $A$, and its derivative is given by

$$f'(z)=\sum_{n\in\mathbb Z}n c_n(z-p)^{n-1}.$$

If $c_{-1}=0$, a holomorphic primitive of $f$ on the entire set $A$ is

$$F(z)=\sum_{n\in\mathbb Z\setminus\{-1\}}\frac{c_n}{n+1}(z-p)^{n+1},\qquad F'=f.$$

Both displayed series converge uniformly on every compact subset of $A$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=107), v1.10 (November 5, 2026), §4.4, Proposition 4.4.3(i)–(ii), printed pp. 107–108. The region is defined on pp. 103–104; the two independent limits are specified on p. 104. The proof is posed as an exercise in [Exercise 4.4.1, p. 108](https://www.jirka.org/ca/ca.pdf#page=108), with a hint to §3.4.2, [Theorem 3.4.5, p. 84](https://www.jirka.org/ca/ca.pdf#page=84).
