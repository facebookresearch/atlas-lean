# The τ-function in Miwa variables is a quotient of determinants

Let $W \subseteq \mathbb{C}((z^{-1}))$ be a point of the big cell with an admissible basis $\Phi_0, \Phi_1, \dots$, and let $\tau_W$ be
[its τ-function](tau-function-of-a-point-of-the-big-cell.md), an element of the completed ring of symmetric functions. For each $N \ge 1$, evaluated at $N$ variables $x_1, \dots, x_N$,

$$
\tau_W(x_1, \dots, x_N) = \frac{\det \bigl( \Phi_{j-1}(x_k^{-1}) \bigr)_{1 \le j, k \le N}}{\det \bigl( x_k^{-(j-1)} \bigr)_{1 \le j, k \le N}}
$$

in $\mathbb{C}\llbracket x_1, \dots, x_N \rrbracket$. Moreover, $\tau_W$ is the only element of the completed ring with this property for all $N$.

So a series in the power sums $p_k = \sum_i \lambda_i^{-k}$, for example a matrix integral that depends on $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_N)$, is the τ-function of $W$ if it is
given by $\det(\Phi_{j-1}(\lambda_k)) / \prod_{j < k} (\lambda_k - \lambda_j)$ for every $N$.

## Depends on

- [The τ-function of a point of the big cell of the Sato Grassmannian](tau-function-of-a-point-of-the-big-cell.md)

## Proof depends on

- [The Schur polynomial as a quotient of alternants](../../../../../RepresentationTheory/lie-and-topological-representations/schur-weyl-duality/schur-polynomial.md)
- [Adic completeness of multivariate power series](../../../../../RingTheory/local-rings/adic-and-derived-completion/adic-completion/is-adic-complete-maximal-ideal.md), for the powers of the ideal $(x_1,\ldots,x_N)$.
- [Cauchy–Binet with a countable inner index over an adically complete ring](../../../../../LinearAlgebra/determinants-and-matrix-identities/compound/countable-cauchy-binet.md), for the determinant after clearing the negative powers in each column.

## Expansion

The countable Cauchy–Binet identity is needed for the series in $N$ variables. Check the cited
sources for the admissible-basis normalization and the use of inverse variables in the determinant.

## Sources

- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), §4.2, Lemma 4.2, <https://doi.org/10.1007/BF02099526>, for the statement; the variable
  there is $z^{-1}$ in the notation used here (not read; unverified).
- M. Mulase, *Algebraic theory of the KP equations*, in *Perspectives in Mathematical Physics*, International Press, 1994, §8, Theorem 8.7, for the statement (not read; unverified).

Only the proof for the τ-function given by its expansion in Schur functions is derived here.
