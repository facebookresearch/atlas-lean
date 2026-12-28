# Weighted binomial-coefficient polynomials are irreducible for almost all degrees

For a positive integer $m$ and integers $a_0, a_1, \dots, a_m$ with $|a_0| = |a_m| = 1$, let

$$f(X) = \sum_{j=0}^{m} a_j \binom{2m}{m-j} \frac{X^j}{j!} \in \mathbb{Q}[X].$$

Let $\mathcal{A}$ be the set of positive integers $m$ for which some such choice of $a_0, \dots, a_m$ makes $f$ reducible in $\mathbb{Q}[X]$, and for real $t$
let $A(t)$ be the number of elements of $\mathcal{A}$ that are at most $t$.

**Theorem (Filaseta and Williams).**

1. As $t \to \infty$,

    $$A(t) = O\!\left(\exp\!\left(\frac{9\log(2t)}{\log\log(2t)}\right)\right).$$

2. There is an absolute constant $m_0$ such that every $m \in \mathcal{A}$ with $m \ge m_0$ has the form $m = 2^i 3^j n$ with integers $i, j \ge 0$ and a positive
   integer $n < \exp\bigl(8\log(2m)/\log\log(2m)\bigr)$.
3. For $m \ge m_0$ and every choice of $a_0, \dots, a_m$ as above, $f$ is irreducible in $\mathbb{Q}[X]$ or is the product of a linear polynomial and an irreducible
   polynomial of degree $m - 1$.

The set $\mathcal{A}$ is not empty: it contains $2$. The constant $m_0$ is not effective.

## Expansion

This node is still to be broken down. A good expansion states and links the steps of the source:

- the reduction to $G(X) = m!\,f(X) \in \mathbb{Z}[X]$, whose coefficients are $a_j$ times products of consecutive integers;
- the bound of Rosser and Schoenfeld on the number of primes up to $x$ (Lemma 1 of the source);
- the lower bound $m^{1-\varepsilon}$, for large $m$, on the largest divisor of $m(m+a)$ prime to a fixed $N$ (Lemma 2 of the source, which is not effective);
- Newton polygons with respect to primes dividing the coefficients of $G$, and the exclusion of a factor of each degree $k \in [1, m/2]$ over the subintervals of the
  source, with a linear factor possible only for $m$ of the form in 2.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb Q$.
- [Irreducible elements in a monoid](../../divisibility-and-gcd/irreducible-elements.md), applied in $\mathbb Q[X]$.
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md), for the logarithms in the bounds.

## Sources

- Michael Filaseta and Richard L. Williams, Jr., [*On the irreducibility of a certain class of Laguerre polynomials*](https://doi.org/10.1016/S0022-314X(02)00129-4), *Journal of Number Theory* **100** (2003), 229–250. Locators refer to the [20 September 2002 author manuscript](https://people.math.sc.edu/filaseta/papers/Laguerre0902.pdf): §1, Theorem 2, its definition of $A(t)$ and the example $m = 2$, printed pp. 1–2, and the remark after Theorem 3 that $m_0$ is
  ineffective; §2, Lemmas 1 and 2.