# Continuation of the Gauss hypergeometric function to the slit plane

The sum of the Gauss hypergeometric series on the unit disc extends to a holomorphic function on the plane cut along $[1, \infty)$, its principal branch.

Let $a, b, c \in \mathbb{C}$ with $c \notin \{0, -1, -2, \dots\}$. Write $(x)_n = x(x+1)\cdots(x+n-1)$ for the rising factorial, with $(x)_0 = 1$. The Gauss hypergeometric series is

$$
F(a, b; c; z) = {}_2F_1(a, b; c; z) = \sum_{n \ge 0} \frac{(a)_n (b)_n}{(c)_n\, n!}\, z^n ,
$$

the case $p = 2$, $q = 1$ of the [generalized hypergeometric function](generalized-hypergeometric-series/generalized-hypergeometric-value.md).

**Theorem.**

1. The series converges for $|z| < 1$. If neither $a$ nor $b$ is a nonpositive integer, its circle of convergence is $|z| = 1$; otherwise it is a polynomial in $z$.
2. Its sum on the disc $|z| < 1$ has a holomorphic continuation to the slit plane $\mathbb{C} \setminus [1, \infty)$.

This continuation, also written $F(a, b; c; z)$, is the principal branch of the hypergeometric function. In the source's words, the function is defined by the Gauss series on the disc $|z| < 1$ and by analytic continuation elsewhere. The branch obtained by introducing a cut from $1$ to $+\infty$ on the real axis is the principal branch, and as a multivalued function of $z$ it "is analytic everywhere except for possible branch points at $z = 0$, $1$, and $\infty$". The source also notes that $F(a, b; c; z)$ in general does not exist when $c$ is a nonpositive integer, which is why such $c$ are excluded here.

## Depends on

- [Generalized hypergeometric function](generalized-hypergeometric-series/generalized-hypergeometric-value.md)

## Proof depends on

- The proof the first source refers to for its §15.2: G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999, §2.1 (not yet a page here)

## Sources

- NIST Digital Library of Mathematical Functions, Release 1.2.8 of 2026-09-15, §15.2(i) and §15.2(ii), <https://dlmf.nist.gov/15.2>.
- M. Abramowitz and I. A. Stegun (eds.), *Handbook of Mathematical Functions*, National Bureau of Standards Applied Mathematics Series 55, 1964, 15.1.1, p. 556 (the circle of convergence and the polynomial case).
