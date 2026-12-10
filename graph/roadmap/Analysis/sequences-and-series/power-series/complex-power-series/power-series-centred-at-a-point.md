# Complex power series centred at a point

Let $z_0 \in \mathbb{C}$ and let $c_0, c_1, c_2, \dots$ be complex numbers. The power series centred at $z_0$ with coefficients $(c_k)_{k \ge 0}$ is the series

$$
\sum_{k \ge 0} c_k (z - z_0)^k
$$

in the complex variable $z$: its terms are the functions $z \mapsto c_k (z - z_0)^k$, with $(z - z_0)^0 = 1$ for every $z$ (including $z = z_0$), and its $n$-th partial sum is the polynomial $\sum_{k=0}^{n} c_k (z - z_0)^k$. The series converges at $z$ when these partial sums converge to a complex number as $n \to \infty$, and converges absolutely at $z$ when $\sum_{k \ge 0} |c_k|\,|z - z_0|^k$ converges.

## Depends on

- [Convergence of a series in order](../../convergence/riemann-rearrangement-theorem/ordered-has-sum.md): convergence of the real series of absolute values through its partial sums.

## Sources

- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Definition 7.4.1 (§7.4, p. 111); series, partial sums and absolute convergence as in Definitions 7.2.1 and 7.2.15 (§7.2, pp. 103–104 and 106), <https://matthbeck.github.io/papers/complex.pdf>.
