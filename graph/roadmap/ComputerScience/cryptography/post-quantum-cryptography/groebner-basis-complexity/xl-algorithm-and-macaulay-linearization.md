# XL algorithm and Macaulay linearization

The eXtended Linearization (XL) algorithm at degree $D$ is defined as row-reducing the affine Macaulay matrix $\mathcal{M}_{\le D}(F)$ of an overdefined polynomial system $F$ over a finite field $\mathbb{F}_q$ under a column order that isolates powers of one variable.

Let $\mathbb{F}_q$ be a finite field, $n \ge 1$, and $F = (f_1, \dots, f_m) \subset \mathbb{F}_q[x_1, \dots, x_n]$ a system of polynomials of degree at most $d_0$ (typically quadratic, $d_0 = 2$). Fix a target degree parameter $D \ge d_0$ and a distinguished variable $x_n$.

We define the *XL algorithm at degree $D$* in three stages:

1. **Multiply:** Generate the set $I_{\le D}(F) = \{t \cdot f_i : 1 \le i \le m,\ t \text{ monomial},\ \deg(t) + \deg(f_i) \le D\}$ (optionally reduced modulo the field equations $x_j^q - x_j$ over $\mathbb{F}_q$).
2. **Linearize:** Form the affine Macaulay matrix $\mathcal{M}_{\le D}(F)$ with columns ordered so that all powers $1, x_n, x_n^2, \dots, x_n^D$ of the chosen variable $x_n$ appear last, and perform Gaussian elimination over $\mathbb{F}_q$.
3. **Solve:** If the row echelon form yields a nonzero univariate polynomial $g(x_n)$ in the last $D + 1$ columns, factor $g$ over $\mathbb{F}_q$ to recover candidate values for $x_n$, substitute into $F$, and recurse on the remaining $n - 1$ variables; otherwise increment $D$.

In the comparison of Ars, Faugère, Imai, Kawazoe, and Sugita (2004), XL at degree $D$ acts as a redundant variant of degree-bounded $F_4$ using a full affine Macaulay matrix without pruning critical pairs.

## Depends on

- [Macaulay matrix of a polynomial system](macaulay-matrix.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Proof depends on

None.

## Sources

- N. Courtois, A. Klimov, J. Patarin, and A. Shamir, "Efficient Algorithms for Solving Overdefined Systems of Multivariate Polynomial Equations", *EUROCRYPT 2000*, LNCS 1807, Springer, 2000, Section 3 ([DOI 10.1007/3-540-45539-6_27](https://doi.org/10.1007/3-540-45539-6_27)).
- G. Ars, J.-C. Faugère, H. Imai, M. Kawazoe, and M. Sugita, "Comparison Between XL and Gröbner Basis Algorithms", *ASIACRYPT 2004*, LNCS 3329, Springer, 2004, Section 3 ([DOI 10.1007/978-3-540-30539-2_24](https://doi.org/10.1007/978-3-540-30539-2_24)).
