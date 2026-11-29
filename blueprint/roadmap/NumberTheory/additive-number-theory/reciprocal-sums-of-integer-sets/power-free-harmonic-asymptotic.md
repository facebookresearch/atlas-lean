# Harmonic asymptotics for power-free integers

Fix an integer $k\ge2$, and let $Q_k$ be the set of positive integers not
divisible by $p^k$ for any prime $p$. There is a real constant $C_k$ such
that, for real $x\to\infty$,

$$
\sum_{\substack{n\le x\\n\in Q_k}}\frac1n
=\frac{\log x}{\zeta(k)}+C_k+O_k(x^{1/k-1}).
$$

Here $\zeta$ is the Riemann zeta function. In particular this reciprocal
series diverges. For squarefree integers ($k=2$), the coefficient of
$\log x$ is $6/\pi^2$ and the error after the constant is $O(x^{-1/2})$.
The integer $1$ belongs to $Q_k$.

## Depends on

- [Harmonic sum of a set up to a bound](../reciprocal-lcm-sums-of-integer-sets/recip-sum-up-to.md)

## Proof depends on

The counting estimate and its partial-summation consequence are the steps
specified under Expansion; they must be represented before this node is
expanded into proof tasks.

## Expansion

Introduce the power-free counting function and the estimate
$\#(Q_k\cap[1,x])=x/\zeta(k)+O_k(x^{1/k})$. Use partial summation on
its error: the tail integral of $O_k(t^{1/k})/t^2$ converges and is
$O_k(x^{1/k-1})$. Separate the counting estimate from the reciprocal-sum
corollary and link both to the standard Möbius-function and summation APIs.

## Sources

- Hugh L. Montgomery and Robert C. Vaughan, *Multiplicative Number Theory I:
  Classical Theory*, Section 2.1, Exercise 3(a,b), pp. 39–40, credited there
  to Linfoot and Evelyn (1929):
  <https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/06.0_pp_35_75_The_elementary_theory_of_arithmetic_functions.pdf>.
  The exercise gives the Dirichlet series and counting estimate; the
  harmonic asymptotic here is its partial-summation corollary.
