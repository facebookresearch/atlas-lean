# Reciprocal sum of powerful numbers

Let $\mathcal P$ be the set of positive integers $n$ such that $p^2\mid n$
for every prime divisor $p$ of $n$. Then

$$
\sum_{n\in\mathcal P}\frac1n
=\frac{\zeta(2)\zeta(3)}{\zeta(6)}
=\prod_{p\text{ prime}}\left(1+\frac1{p(p-1)}\right).
$$

The series and product converge. Each powerful integer is counted once,
and $1\in\mathcal P$ is included. Thus the reciprocal sum over powerful
integers greater than $1$ is the displayed constant minus $1$.

## Depends on

- [$k$-full numbers](../../arithmetic-functions/special-integer-classes/powerful-and-k-full-numbers/is-kfull.md), with $k=2$.

## Proof depends on

The unique factorization and summation steps are specified under Expansion.

## Expansion

Give the unique representation $n=a^2b^3$ with $a\ge1$ and squarefree
$b\ge1$. Establish the nonnegative double-sum reindexing and the squarefree
Dirichlet series $\sum_{b\text{ squarefree}}b^{-3}=\zeta(3)/\zeta(6)$.
Link these prerequisites before exposing the final equality as a proof task;
reuse the standard Euler-product infrastructure.

## Sources

- Solomon W. Golomb, *Powerful Numbers*, American Mathematical Monthly 77
  (1970), 848–852, <https://doi.org/10.1080/00029890.1970.11992598>.
- Eric W. Weisstein, *Powerful Number*, MathWorld, the paragraph attributing
  the reciprocal sum to Golomb:
  <https://mathworld.wolfram.com/PowerfulNumber.html>.
- OEIS A082695, Formula (Euler product, zeta quotient and powerful-number sum):
  <https://oeis.org/A082695>.
