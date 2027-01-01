# Roots of nearby polynomials can be matched within epsilon

Let $f(z)=\sum_{i=0}^{n}a_iz^i$ be a complex polynomial of degree $n\ge1$ and let $\varepsilon>0$. There is $\delta>0$ such that for every complex polynomial $g(z)=\sum_{i=0}^{n}b_iz^i$ of degree $n$ with $|b_i-a_i|<\delta$ for $i=0,\ldots,n$, if $\zeta_1,\ldots,\zeta_n$ and $\omega_1,\ldots,\omega_n$ list the roots of $f$ and $g$ with multiplicity, then there is a permutation $\pi$ of $\{1,\ldots,n\}$ with

$$\max_{1\le i\le n}|\zeta_i-\omega_{\pi(i)}|<\varepsilon.$$

The number $\delta$ depends on $f$ and $\varepsilon$, not on $g$ or on the two listings, and $\varepsilon$ need not be small compared with the distances between distinct roots of $f$.

## Depends on

None.

## Proof depends on

- [Roots of a polynomial depend continuously on its coefficients](roots-of-a-polynomial-depend-continuously-on-its-coefficients.md)

## Related topics

- [A quadratic with holomorphic coefficients but no continuous root labels](a-quadratic-with-holomorphic-coefficients-but-no-continuous-root-labels.md): a matching for each pair of polynomials does not give a continuous labeling of the roots.
- [Eigenvalue multisets depend continuously on the matrix](../../numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/eigenvalue-multisets-depend-continuously-on-the-matrix.md): the case of characteristic polynomials.

## Expansion

A good expansion starts by checking the statement against the two sources below at their locators, including that $\varepsilon$ is arbitrary and that
$\delta$ does not depend on the listings. It then has pages for

- the choice of a radius for which the discs about the distinct roots of $f$ are disjoint and hold, with multiplicity, all $n$ roots of $g$;
- the permutation given by two finite families that have equally many members in each disc.

## Sources

- M. B. Nathanson and D. A. Ross, Continuity of the roots of a polynomial, *Comm. Algebra* 52 (2024), no. 6, 2509–2518, Section 1 and Theorems 3 and 6; section and theorem numbers as in the arXiv version, arXiv:2206.13013v3 (not read; unverified). <https://doi.org/10.1080/00927872.2023.2301540>
- C.-K. Li and F. Zhang, [*Eigenvalue Continuity and Geršgorin's Theorem*](https://doi.org/10.13001/ela.2019.5179), *Electronic Journal of Linear Algebra* 35 (2019), pp. 619–625, §2, pp. 620–621 (not read; unverified).
