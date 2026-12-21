# Comparison of an input subresultant with one from a later remainder pair

Let $R$ be a unique factorization domain, meaning that its nonzero nonunits factor into irreducibles uniquely up to order and unit multiples. A unit is an invertible element, and an irreducible is a nonzero nonunit that is not a product of two nonunits. Let $F_1,\ldots,F_k$ be a polynomial remainder sequence of nonzero polynomials in $R[x]$, with $k\ge 2$. For $1\le t\le k$, put $n_t=\deg F_t$ and let $c_t$ be the coefficient of $x^{n_t}$ in $F_t$. For each integer $\ell$ with $3\le\ell\le k$, choose nonzero scalars $\alpha_\ell,\beta_\ell\in R$ and a polynomial $Q_\ell\in R[x]$ satisfying $\alpha_\ell F_{\ell-2}=Q_\ell F_{\ell-1}+\beta_\ell F_\ell$. Write $S_j$ for the shifted-determinant subresultant. For all integers $i,j$ with $3\le i\le k+1$ and $0\le j<n_{i-1}$, the following identity holds, with each empty product equal to $1$:

$$
\left(\prod_{\ell=3}^{i-1}\alpha_\ell^{n_{\ell-1}-j}\right) S_j(F_1,F_2)
=\left(\prod_{\ell=3}^{i-1}(-1)^{(n_{\ell-2}-j)(n_{\ell-1}-j)}\beta_\ell^{n_{\ell-1}-j}c_{\ell-1}^{n_{\ell-2}-n_\ell}\right) S_j(F_{i-2},F_{i-1}).
$$

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)
- [Polynomial remainder sequences up to scalar factors](remainder-sequence.md)

## Proof depends on

- [Subresultants below the remainder degree in one division step](subresultant-single-step-comparison.md)
- [Bihomogeneity of the subresultant in the two inputs](rescaling-the-inputs.md)

## Sources

- W. S. Brown and J. F. Traub, [*On Euclid’s Algorithm and the Theory of Subresultants*](https://iiif.library.cmu.edu/file/Traub_box00027_fld00059_bdl0001_doc0001/Traub_box00027_fld00059_bdl0001_doc0001.pdf), Journal of the ACM 18(4) (1971), 505–514, §5, Lemma 2, (21), pp. 510–511, and proof of the Fundamental Theorem, (30), p. 511.
