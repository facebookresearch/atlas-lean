# A Newman multiple implies a Littlewood multiple in degree at most eight

Work in $\mathbb Z[X]$. A **Borwein polynomial** has nonzero constant term and its coefficients lie in $\{-1,0,1\}$. A **Newman polynomial** has constant term $1$ and all its coefficients are $0$ or $1$. A **Littlewood polynomial** is a nonzero polynomial $L$ for which $[X^j]L\in\{-1,1\}$ at every index $0\le j\le\deg L$.

Let $P$ be a Borwein polynomial with $\deg P\le8$. If there exists a Newman polynomial $N$ such that $P\mid N$, then there exists a Littlewood polynomial $L$ such that $P\mid L$. Here $P\mid Q$ means $Q=PH$ for some $H\in\mathbb Z[X]$. The degree bound is on the divisor $P$, not on either multiple.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), specialized to $\mathbb Z$, gives the coefficient function and the multiplication used in divisibility; the degree of a nonzero polynomial is the largest index with nonzero coefficient.
- [0,1-polynomial](../is-zero-one-poly.md) specifies the coefficient condition for a Newman multiple; Drungilas, Jankauskas and Šiurys also require its constant term to be $1$ and specify the Borwein and Littlewood coefficient conditions on v1, pp. 1–2.
- [Littlewood polynomials](../../../../Analysis/complex-analysis/zeros-of-polynomials/flat-littlewood-polynomials/is-littlewood-polynomial.md), specialized to $\mathbb Z$, gives the coefficient condition on the Littlewood multiple $L$.
- [Borwein polynomials](borwein-polynomial.md), [Newman polynomials](../littlewood-divisors-with-newman-multiples/newman-polynomial.md), [Having a Newman multiple](../littlewood-divisors-with-newman-multiples/having-a-newman-multiple.md) and [Having a Littlewood multiple](having-a-littlewood-multiple.md), for the notions of the statement on pages of their own

## Proof depends on

- The authors establish the implication by the computation described in §3 and summarized in Table 1 (v1, p. 5).
- [Symmetries of the existence of Littlewood and Newman multiples](symmetries-of-littlewood-and-newman-multiples.md): it suffices to check one polynomial of each class under $P\mapsto-P$ and $P\mapsto P^*$
- [A positive real root obstructs a Newman multiple](../littlewood-divisors-with-newman-multiples/positive-root-obstruction.md): only the Borwein polynomials without a positive real root need to be checked

## Expansion

The notions and the two reductions of the check have pages of their own. What is left is the check of the remaining classes, which is the computation of the source. A formal statement needs a separate existential witness for each kind of multiple.

## Sources

- P. Drungilas, J. Jankauskas and J. Šiurys, [*On Littlewood and Newman polynomial multiples of Borwein polynomials*](https://doi.org/10.1090/mcom/3258), *Mathematics of Computation* **87** (2018), no. 311, 1523–1541. Locators refer to [arXiv:1609.07295v1, titled *On Littlewood and Newman multiples of Borwein polynomials*](https://arxiv.org/pdf/1609.07295v1): conventions pp. 1–2; §2.1, Theorem 2 and Table 1, p. 5; computations in §3, pp. 13–18. On p. 5 the authors credit Dubickas and Jankauskas for the earlier case in which the divisor itself is Newman.
