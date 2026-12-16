# Support-Minors algebraic modeling of MinRank

Factoring a rank-$\le r$ matrix $M(x) = S C$ into $S \in \mathbb{F}_q^{m \times r}$ and $C \in \mathbb{F}_q^{r \times n}$ shows that every row of $M(x)$ lies in the row space of $C$, giving $m \binom{n}{r + 1}$ bilinear equations linear in $x$ and in the maximal $r \times r$ minors of $C$.

Let $\mathbb{F}_q$ be a finite field, $m, n, k \ge 1$, $1 \le r < \min(m, n)$, and let $M(x) = \sum_{i=1}^k x_i M_i \in \mathbb{F}_q^{m \times n}$ be a homogeneous matrix pencil (the inhomogeneous case follows by adjoining $x_0 = 1$). Write $r_j(x) \in \mathbb{F}_q^{1 \times n}$ for the $j$-th row of $M(x)$ ($1 \le j \le m$). For any subset $J \subseteq \{1, \dots, n\}$ of size $r + 1$ and any $\ell \in J$, let $\mathrm{pos}_J(\ell) = |\{u \in J : u < \ell\}| \in \{0, \dots, r\}$ denote the zero-based position of $\ell$ in $J$ in increasing order.

**Theorem (Bardet et al., 2020).**

1. A matrix $M(x) \in \mathbb{F}_q^{m \times n}$ has $\operatorname{rank}(M(x)) \le r$ if and only if there exists a matrix $C \in \mathbb{F}_q^{r \times n}$ of rank $r$ such that every row $r_j(x)$ lies in the row space of $C$, equivalently every maximal $(r + 1) \times (r + 1)$ minor of the $(r + 1) \times n$ matrix $\binom{r_j(x)}{C}$ vanishes:

$$
\det \begin{pmatrix} r_j(x) \\ C \end{pmatrix}_{*, J} = 0 \qquad \text{for all } 1 \le j \le m \text{ and all } J \subseteq \{1, \dots, n\} \text{ with } |J| = r + 1.
$$

2. Expanding each $(r + 1) \times (r + 1)$ determinant along its first row $r_j(x)$ expresses these $m \binom{n}{r + 1}$ constraints as **bilinear** equations

$$
\sum_{\ell \in J} (-1)^{\mathrm{pos}_J(\ell)} \, r_{j, \ell}(x) \, c_{J \setminus \{\ell\}} = 0,
$$

which are homogeneous of degree $1$ in the $k$ linear variables $x_1, \dots, x_k$ and homogeneous of degree $1$ in the $\binom{n}{r}$ Plücker minor variables $c_T = \det(C_{*, T})$ ($|T| = r$). When $m \binom{n}{r+1}$ exceeds the number of monomials $k \binom{n}{r}$ (or at small Macaulay bidegree $(b, 1)$ multiplying only by degree-$(b-1)$ monomials in $x$), linear algebra recovers the minor vector $(c_T)$ and hence $x$ without quadratic kernel variables.

## Proof sketch

If $\operatorname{rank}(M(x)) \le r$, pick any $r$-dimensional subspace of $\mathbb{F}_q^n$ containing the row space of $M(x)$ and take $C \in \mathbb{F}_q^{r \times n}$ to have a basis of that subspace as its rows. Then $\operatorname{rank}(C) = r$ and every row $r_j(x)$ is a linear combination of the rows of $C$, so $\binom{r_j(x)}{C}$ has rank $r < r + 1$ and all its $(r + 1) \times (r + 1)$ minors vanish. Conversely, if $\operatorname{rank}(C) = r$ and all $(r + 1) \times (r + 1)$ minors of $\binom{r_j(x)}{C}$ vanish, then $r_j(x)$ lies in the row space of $C$ for every $j$, so $\operatorname{rank}(M(x)) \le r$. Cofactor expansion along the first row directly yields the bilinear equations in $x$ and the $r$-minors $c_T$ of $C$.

## Depends on

- [The MinRank problem over a finite field](minrank-problem.md)
- [Macaulay matrix of a polynomial system](../groebner-basis-complexity/macaulay-matrix.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Proof depends on

- [The MinRank problem over a finite field](minrank-problem.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- M. Bardet, M. Bros, D. Cabarcas, P. Gaborit, R. Perlner, D. Smith-Tone, J.-P. Tillich, and J. Verbel, "Improvements of Algebraic Attacks for Solving the Rank Decoding and MinRank Problems", *ASIACRYPT 2020*, LNCS 12491, Springer, 2020, Section 3 ([DOI 10.1007/978-3-030-64837-4_17](https://doi.org/10.1007/978-3-030-64837-4_17)).
- M. Bardet, P. Briaud, M. Bros, P. Gaborit, et al., "Revisiting algebraic attacks on MinRank and on the rank decoding problem", *Designs, Codes and Cryptography* 91, 2023, Section 3 ([DOI 10.1007/s10623-023-01265-x](https://doi.org/10.1007/s10623-023-01265-x)).
