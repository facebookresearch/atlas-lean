# Continuation of the Gauss hypergeometric function to the slit plane

The sum of the Gauss hypergeometric series on the unit disc extends to a holomorphic function on the plane cut along $[1, \infty)$, its principal branch.

Let $a, b, c \in \mathbb{C}$ with $c \notin \{0, -1, -2, \dots\}$. Write $(x)_n = x(x+1)\cdots(x+n-1)$ for the rising factorial, with $(x)_0 = 1$. The Gauss hypergeometric series is

$$
F(a, b; c; z) = {}_2F_1(a, b; c; z) = \sum_{n \ge 0} \frac{(a)_n (b)_n}{(c)_n\, n!}\, z^n ,
$$

the case $p = 2$, $q = 1$ of the [generalized hypergeometric function](generalized-hypergeometric-series/generalized-hypergeometric-value.md).

**Theorem.** The series converges for $|z| < 1$, and its sum on that disc has a holomorphic continuation to the slit plane $\mathbb{C} \setminus [1, \infty)$.

This continuation, also written $F(a, b; c; z)$, is the principal branch of the hypergeometric function: the first source defines the function by the Gauss series on the disc $|z| < 1$ and by analytic continuation elsewhere, and calls the branch obtained by introducing a cut from $1$ to $+\infty$ on the real axis the principal branch. The first source also notes that $F(a, b; c; z)$ in general does not exist when $c$ is a nonpositive integer, which is why such $c$ are excluded here.

## Depends on

- [Generalized hypergeometric function](generalized-hypergeometric-series/generalized-hypergeometric-value.md)

## Proof depends on

- The proofs the first source refers to: for §15.2(i), G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999, §2.1; for §15.2(ii), F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997 (a reprint, with corrections, of the Academic Press edition of 1974), Chapter 5, Theorem 9.1, and N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical Physics*, John Wiley & Sons, 1996, §5.1 (not yet pages here)

## Sources

- NIST Digital Library of Mathematical Functions, Release 1.2.8 of 2026-09-15, §15.2(i) and §15.2(ii), <https://dlmf.nist.gov/15.2>.
- M. Abramowitz and I. A. Stegun (eds.), *Handbook of Mathematical Functions*, National Bureau of Standards Applied Mathematics Series 55, 1964, 15.1.1, p. 556 (convergence for $|z| < 1$).
