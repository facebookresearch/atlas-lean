# A single recurrence for fixed linear combinations

Let $P_m\in\mathbb R[x]$ be monic of degree $m$ for $m\ge0$, with

$$
xP_m=P_{m+1}+\beta_m P_m+\gamma_m P_{m-1},\qquad \gamma_m\ne0\quad(m\ge1).
$$

Fix integers $k\ge1$ and $n\ge k+1$. Take real $a_1,\ldots,a_k$ with $a_k\ne0$ and arbitrary real $d_1,\ldots,d_k$. Put

$$
Q_m=P_m+\sum_{j=1}^k a_j P_{m-j}\quad(m=n,n+1),\qquad
Q_{n-1}=P_{n-1}+\sum_{j=1}^k d_jP_{n-1-j}.
$$

For real $B,C$, the identity $xQ_n=Q_{n+1}+B Q_n+C Q_{n-1}$ holds if and only if

$$
\begin{aligned}
 B&=\beta_n,\\
 C&=\gamma_n+a_1(\beta_{n-1}-\beta_n),\\
 C d_j&=a_j\gamma_{n-j}+a_{j+1}(\beta_{n-j-1}-\beta_n) &&(1\le j<k),\\
 C d_k&=a_k\gamma_{n-k}.
\end{aligned}
$$

In particular, any such recurrence has $C\ne0$. When $k=1$ the range $1\le j<k$ is empty.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb R$.
- [Sum over a finite set](../../big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Spanning all polynomials up to and including a given degree](../polynomial-sequences-as-bases/span-through-a-cutoff.md) and [leading coefficient of a polynomial](../../polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/leading-coefficient-of-a-polynomial.md), for comparing coefficients in the basis $P_0,\ldots,P_n$.

## Sources

M. Alfaro, F. Marcellán, A. Peña and M. L. Rezola, for the recurrence and fixed combination conventions (not read; unverified). The comparison with arbitrary coefficients in the preceding polynomial is derived here.
