# Counting monic Littlewood divisors with a Newman multiple through degree twelve

Work in $\mathbb Z[X]$. A Littlewood polynomial $P$ has coefficient $1$ or $-1$ at **every** exponent from $0$ to $\deg P$, inclusive. A Newman polynomial $N$ has coefficients in $\{0,1\}$ and satisfies $N(0)=1$.

Exactly **nine** monic Littlewood polynomials $P$ satisfy all three conditions:

1. $\deg P\le 12$.
2. There exist a Newman polynomial $N$ and an integer polynomial $H$ such that $N=PH$.
3. $P$ cannot be written as a finite product of cyclotomic polynomials $\Phi_m$ with $m\ge 1$.

Monicity means that the leading coefficient of $P$ is $1$. The bound concerns $P$, not its multiple $N$. The third condition excludes polynomials made up entirely of cyclotomic factors; it does not forbid an individual cyclotomic factor. The count is of polynomials, not of choices of $N$ or $H$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), specialized to integer coefficients, gives the coefficients of $P$ and the multiplication used in $N=PH$.
- [0,1-polynomial](../is-zero-one-poly.md) specifies the coefficient condition on $N$; a Newman polynomial also has constant coefficient one.
- [Non-cyclotomic polynomial](../is-noncyclotomic.md) uses $\Phi_m$ for the $m$-th cyclotomic polynomial and excludes equality with any single $\Phi_m$; the condition here excludes equality with a whole product, allowing repeated indices and the empty product $1$.
- [Monicity over a semiring](monic-over-a-semiring.md)
- [Littlewood polynomials](../../../../Analysis/complex-analysis/zeros-of-polynomials/flat-littlewood-polynomials/is-littlewood-polynomial.md)
- [Newman polynomials](newman-polynomial.md)
- [Having a Newman multiple](having-a-newman-multiple.md)
- [Cyclotomic polynomials by change of coefficients](cyclotomic-polynomial-by-change-of-coefficients.md)

## Proof depends on

- The authors establish the count by the computation described in §§5–6, with the resulting polynomials listed in Table 2 (v2, p. 5).
- [Classification by positions of the negative coefficients](classification-by-negative-positions.md)

## Expansion

Formalize Theorem 4 as the cardinality of the set of integer polynomials satisfying the coefficient, degree, divisibility and cyclotomic-product conditions above.

## Sources

- P. Drungilas, J. Jankauskas, G. Junevičius, L. Klebonas and J. Šiurys, [*On certain multiples of Littlewood and Newman polynomials*](http://bkms.kms.or.kr/journal/view.html?multi[]=8106), *Bulletin of the Korean Mathematical Society* **55** (2018), no. 5, 1491–1501; Zbl 1444.11044. Locators for the [authors' arXiv:1801.07179v2](https://arxiv.org/pdf/1801.07179v2): definitions on pp. 1–2; §3, Theorem 4 and Table 2 on p. 5; algorithm and computations in §§5–6, especially pp. 9–10.
- Related: [A Newman multiple implies a Littlewood multiple in degree at most eight](https://github.com/facebookresearch/atlas-lean/blob/fd9babe5fcf6565d51384092061534759b0e31c6/graph/roadmap/Algebra/polynomials/reciprocal-0-1-polynomials/littlewood-multiples-of-newman-divisors/newman-multiple-implies-littlewood-multiple.md) concerns Borwein divisors and proves an implication, not the count above.
