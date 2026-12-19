# Coefficients of a negative power of $1-z/\alpha$

Let $\alpha\in\mathbb C$ with $\alpha\ne 0$, and let $j\ge 1$ be an integer. For every complex $z$ with $|z|<|\alpha|$,

$$\Bigl(1-\frac{z}{\alpha}\Bigr)^{-j}=\sum_{n\ge 0}\binom{n+j-1}{j-1}\alpha^{-n}z^n,$$

the series converging. In particular the $n$-th Taylor coefficient of $z\mapsto(1-z/\alpha)^{-j}$ at $0$ is $\binom{n+j-1}{j-1}\alpha^{-n}$ for every $n\ge 0$. For $j=1$ this is the geometric series.

## Expansion

Multiply by $\alpha^{j}$ the expansion of $1/(\alpha-z)^{j}$ about $0$ on the disc of radius $|\alpha|$, [`Complex.one_div_sub_pow_hasFPowerSeriesOnBall_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Binomial.lean#L174) with $a=j-1$, whose coefficients are $\alpha^{-(n+j)}\binom{j-1+n}{j-1}$.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, [§3.1, equation (3.1), p. 76](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.5.1, proof of Theorem IV.9 (Newton's expansion), p. 256](https://ac.cs.princeton.edu/home/AC.pdf).
