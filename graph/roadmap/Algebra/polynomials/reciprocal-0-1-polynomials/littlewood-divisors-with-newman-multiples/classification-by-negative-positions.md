# Classification by positions of the negative coefficients

Let $S$ consist of the monic polynomials $P\in\mathbb Z[X]$ of degree $d\le12$ satisfying all of the following:

- Each coefficient of $X^j$ for $0\le j\le d$ is $1$ or $-1$.
- There are $N,H\in\mathbb Z[X]$ with $N=PH$, all coefficients of $N$ in $\{0,1\}$ and $N(0)=1$.
- $P$ is not a finite product of cyclotomic polynomials $\Phi_m$ over $\mathbb Z$ with positive indices $m$. Repetition is allowed and the empty product is $1$.

For an integer $d\ge0$ and a subset $T\subseteq\{0,\ldots,d\}$, put

$$
P_{d,T}(X)=\sum_{j=0}^d X^j-2\sum_{j\in T} X^j.
$$

The set $S$ consists exactly of the $P_{d,T}$ with these pairs $(d,T)$, in the order of Table 2:

$$
\begin{array}{c|l}
d&T\\ \hline
6&\{2,3,4\}\\
7&\{2,5\}\\
8&\{2,3,5,6\}\\
9&\{3,4,5,6\}\\
10&\{1,4,6,9\}\\
10&\{3,4,5,6,7\}\\
12&\{2,3,4,8,9,10\}\\
12&\{1,4,8,11\}\\
12&\{3,4,5,7,8,9\}
\end{array}
$$

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Monicity over a semiring](monic-over-a-semiring.md)
- [Littlewood polynomials](../../../../Analysis/complex-analysis/zeros-of-polynomials/flat-littlewood-polynomials/is-littlewood-polynomial.md)
- [Newman polynomials](newman-polynomial.md)
- [Having a Newman multiple](having-a-newman-multiple.md)
- [Cyclotomic polynomials by change of coefficients](cyclotomic-polynomial-by-change-of-coefficients.md)

## Proof depends on

- [A positive real root obstructs a Newman multiple](positive-root-obstruction.md)
- [Omitting a cyclotomic factor in the Newman multiple test](omitting-a-cyclotomic-factor.md)
- [Uniqueness of quotient and remainder for a monic divisor](../../univariate-polynomial-arithmetic/monic-division-uniqueness.md)
- [Vanishing remainder for a monic divisor](vanishing-remainder-for-a-monic-divisor.md)

## Expansion

Separate verification of the listed polynomials from exclusion of every other monic sign pattern through degree twelve. In the latter search, track positive roots and the special index $m=1$ before passing to the remaining factors. For the digit search, isolate the remainder bounds of Definition 7 and the path test of Theorem 8 for divisors without unit-circle roots. Handle roots on the unit circle separately as in §§5–6. Do not assume that the unrestricted search graph is finite or that the degree of a Newman witness is bounded by twelve.

## Sources

- P. Drungilas, J. Jankauskas, G. Junevičius, L. Klebonas and J. Šiurys, [*On certain multiples of Littlewood and Newman polynomials*](https://www.koreascience.or.kr/article/JAKO201831446783346.pdf), *Bulletin of the Korean Mathematical Society* **55** (2018), no. 5, 1491–1501, §1, pp. 1491–1492 for the conventions, §3, paragraph before Theorem 4 and Theorem 4, p. 1495 for the scope, Table 2, p. 1496 for the list, and §§5–6, pp. 1498–1500 for the computation.
- P. Drungilas, J. Jankauskas, G. Junevičius, L. Klebonas and J. Šiurys, [*On certain multiples of Littlewood and Newman polynomials*](https://arxiv.org/pdf/1801.07179v2), arXiv:1801.07179v2 (2018), §1, pp. 1–2, §3, Theorem 4 and Table 2, p. 5, and §§5–6, pp. 8–10.
