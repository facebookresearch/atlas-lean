# Complex power series centred at a point

Let $z_0 \in \mathbb{C}$ and let $c_0, c_1, c_2, \dots$ be complex numbers. The power series centred at $z_0$ with coefficients $(c_k)_{k \ge 0}$ is the series

$$
\sum_{k \ge 0} c_k (z - z_0)^k
$$

in the complex variable $z$: its terms are the functions $z \mapsto c_k (z - z_0)^k$, with $(z - z_0)^0 = 1$ for every $z$ (including $z = z_0$), and its $n$-th partial sum is the polynomial $\sum_{k=0}^{n} c_k (z - z_0)^k$. The series converges at $z$ when these partial sums converge to a complex number as $n \to \infty$, and converges absolutely at $z$ when $\sum_{k \ge 0} |c_k|\,|z - z_0|^k$ converges.

## Depends on

- [Convergence of a series in order](../../convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): convergence of the real series of absolute values through its partial sums.

## Proof depends on

None.

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, §2.3.2 (pp. 41–42) for the centred series and absolute convergence; the finite geometric sum in Proposition 2.3.1 (p. 41) starts with $1$, including at zero.
- David R. Wilkins, *Course 214*, second semester 2008, §2 (p. 25) for convergence of a complex series through its partial sums.
- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Definition 7.4.1 (§7.4, p. 111); Definitions 7.2.1 and 7.2.15 (§7.2, pp. 103–104, 106) (not read; unverified).
