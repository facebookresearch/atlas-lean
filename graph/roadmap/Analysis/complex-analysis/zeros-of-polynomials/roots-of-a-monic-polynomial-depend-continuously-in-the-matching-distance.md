# Roots of a monic polynomial depend continuously on its coefficients in the matching distance

Let $n\ge1$ and let $f(z)=z^n+a_1z^{n-1}+\cdots+a_n$ be a monic complex polynomial. For every $\varepsilon>0$ there is $\delta>0$, depending on $f$ and $\varepsilon$, such that for every monic complex polynomial $g(z)=z^n+b_1z^{n-1}+\cdots+b_n$ of the same degree with

$$\max_{1\le j\le n}|a_j-b_j|<\delta,$$

if $\lambda_1,\ldots,\lambda_n$ and $\mu_1,\ldots,\mu_n$ list the roots of $f$ and of $g$, each repeated as often as its multiplicity, then there is a permutation $\pi$ of $\{1,\ldots,n\}$ with

$$\max_{1\le j\le n}|\lambda_j-\mu_{\pi(j)}|<\varepsilon.$$

Each list has exactly $n$ entries because $\mathbb C$ is algebraically closed, and the conclusion does not depend on the order in which the two lists are written. Equivalently, the matching distance

$$d\big(\{\lambda_j\},\{\mu_j\}\big)=\min_{\pi}\ \max_{1\le j\le n}|\lambda_j-\mu_{\pi(j)}|,$$

with the minimum over all permutations $\pi$ of $\{1,\ldots,n\}$, between the two multisets of roots is less than $\varepsilon$.

## Remarks

The source's claims beyond the statement above. Li and Zhang (§2, p. 620) add that a zero of $f$ of multiplicity $m$ then has exactly $m$ zeros of $g$ in the disc of radius $\varepsilon$ about it. Read with multiplicity and for $\varepsilon$ at most half the least distance between distinct roots of $f$, this is the statement of [Roots of a polynomial depend continuously on its coefficients](roots-of-a-polynomial-depend-continuously-on-its-coefficients.md). They also note that, when a monic polynomial is identified with its coefficient vector $(a_1,\ldots,a_n)\in\mathbb C^n$, the map sending it to its multiset of roots is a homeomorphism from $\mathbb C^n$ onto the space of unordered $n$-tuples of complex numbers with the quotient topology; for this they cite R. Bhatia, *Matrix Analysis*, Springer-Verlag, New York, 1997, p. 153 (not read; unverified).

## Depends on

None.

## Proof depends on

- [Roots of a polynomial depend continuously on its coefficients](roots-of-a-polynomial-depend-continuously-on-its-coefficients.md): applied with a radius at most $\varepsilon$ and at most half the least distance between distinct roots of $f$, it puts in each disc about a root of $f$ as many roots of $g$ as that root's multiplicity; the discs are disjoint, so matching the roots disc by disc gives $\pi$.

## Sources

- C.-K. Li and F. Zhang, [*Eigenvalue Continuity and Geršgorin's Theorem*](https://doi.org/10.13001/ela.2019.5179), *Electronic Journal of Linear Algebra* 35 (2019), pp. 619–625, §2, p. 620: the metrics on monic polynomials and on multisets of roots, and the pointwise continuity of the root map in them.
- G. Harris and C. Martin, *The roots of a polynomial vary continuously as a function of the coefficients*, *Proceedings of the American Mathematical Society* 100 (1987), pp. 390–392 (not read; unverified); Li and Zhang (§2, p. 620) credit it with a proof of the continuity of the zeros of complex polynomials.
- R. Bhatia, *Matrix Analysis*, Springer-Verlag, New York, 1997, p. 153 (not read; unverified); Li and Zhang (§2, p. 620) cite it for the homeomorphism onto unordered $n$-tuples reported under Remarks.
