# NP-completeness of inhomogeneous MinRank over finite fields

Deciding whether an inhomogeneous affine pencil of matrices $M_0 + \sum_{i=1}^k x_i M_i$ over a finite field $\mathbb{F}_q$ contains a matrix of rank at most $r$ is NP-complete.

Let $\mathbb{F}_q$ be any finite field of order $q \ge 2$.

**Theorem (Buss–Frandsen–Shallit, 1999).** The inhomogeneous decision problem $\mathrm{MinRank}(\mathbb{F}_q)$ — given matrices $M_0, M_1, \dots, M_k \in \mathbb{F}_q^{m \times n}$ and $r \ge 0$, deciding whether there exists $(x_1, \dots, x_k) \in \mathbb{F}_q^k$ with $\operatorname{rank}(M_0 + \sum_{i=1}^k x_i M_i) \le r$ — is NP-complete.

Membership in NP holds because Gaussian elimination checks $\operatorname{rank}(M(x)) \le r$ in $O(m n \min(m, n) \log^2 q)$ bit operations for any certificate $x \in \mathbb{F}_q^k$. NP-hardness follows by reducing $\mathrm{MQ}(\mathbb{F}_q)$ in polynomial time: express the quadratic system as a system of affine linear equations in $(x, z)$ together with $s$ product equations $z_t = x_{i_t} x_{j_t}$, parametrize the affine solution space of the linear equations over $\mathbb{F}_q$ by free variables $u$, and encode each product $z_t(u) = x_{i_t}(u) x_{j_t}(u)$ as a $2 \times 2$ diagonal block $\begin{pmatrix} 1 & x_{i_t}(u) \\ x_{j_t}(u) & z_t(u) \end{pmatrix}$ inside a block-diagonal affine pencil of target rank $r = s$.

## Proof sketch

Given an $\mathrm{MQ}(\mathbb{F}_q)$ instance in variables $x_1, \dots, x_n$, introduce one auxiliary variable $z_t$ for each distinct quadratic monomial $x_{i_t} x_{j_t}$ ($1 \le t \le s$) occurring in the equations. Each original quadratic equation becomes an affine linear equation in $(x, z)$. Solve this linear system over $\mathbb{F}_q$ by Gaussian elimination: if inconsistent, output a trivial NO instance; otherwise express every coordinate of $(x, z)$ as an affine linear function of free parameters $u = (u_1, \dots, u_k)$. Form the $2s \times 2s$ block-diagonal affine pencil $M(u) = \operatorname{diag}_{t=1}^s \begin{pmatrix} 1 & x_{i_t}(u) \\ x_{j_t}(u) & z_t(u) \end{pmatrix}$. Each $2 \times 2$ block has top-left entry $1$, so its rank is $1$ if its determinant $z_t(u) - x_{i_t}(u) x_{j_t}(u) = 0$ and $2$ otherwise. Because the rank of a block-diagonal matrix equals the sum of its block ranks, $\operatorname{rank}(M(u)) \le s$ holds iff every block has rank $1$, iff $u$ yields a solution to the $\mathrm{MQ}(\mathbb{F}_q)$ instance.

## Depends on

- [The MinRank problem over a finite field](minrank-problem.md)
- [NP-hardness of the Multivariate Quadratic problem over finite fields](mq-np-hardness-over-finite-fields.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Proof depends on

- [The MinRank problem over a finite field](minrank-problem.md)
- [NP-hardness of the Multivariate Quadratic problem over finite fields](mq-np-hardness-over-finite-fields.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- J. F. Buss, G. S. Frandsen, and J. O. Shallit, "The Computational Complexity of Some Problems of Linear Algebra", *Journal of Computer and System Sciences* 58(3), 1999, Theorem 14 ([DOI 10.1006/jcss.1998.1608](https://doi.org/10.1006/jcss.1998.1608)).
