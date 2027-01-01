# Bessel factor-degree exclusion for negative offsets

**Lemma (Filaseta–Trifonov, §2, Lemma 3, pp. 2–3).** Let $n\ge 1$ be an integer and let $a_0,\ldots,a_n$ be integers with $|a_0|=|a_n|=1$. Consider the polynomial

$$f(X)=\sum_{j=0}^{n}a_{n-j}\frac{(2n-j)!}{j!(n-j)!}X^j.$$

Let $p$ be a prime, let $k$ and $r$ be positive integers, and let $\ell$ be an integer with $-k\le\ell\le-1$. Suppose that $p^r$ divides $n-\ell$ but $p^{r+1}$ does not, that $p\ge 2|\ell|+1$, and that

$$\max\left\{\frac{1}{p-2|\ell|+1},\frac{\log(2n)}{(p^r-2|\ell|+1)\log p}\right\}+\frac{1}{p-1}\le\frac{1}{k},$$

where $\log$ is the natural logarithm. Then $f$ has no factor in $\mathbb{Q}[X]$ of any degree from $|\ell|$ through $k$, inclusive.

## Proof depends on

- [Rightmost Newton polygon slope of a reversed Bessel polynomial](rightmost-newton-slope-of-reversed-bessel-polynomial.md), for the slope used when applying Lemma 1 (§2, p. 2).

## Sources

- Michael Filaseta and Ognian Trifonov, [*The irreducibility of the Bessel polynomials*](https://doi.org/10.1515/crll.2002.069), *Journal für die reine und angewandte Mathematik* 550 (2002), 125–140. [Author-hosted manuscript](https://people.math.sc.edu/filaseta/papers/besselconj.pdf), §1, endpoint conditions in the unnumbered theorem, p. 1; §2, equation (1), p. 2, and Lemma 3, pp. 2–3.
