# The τ-function of a point of the big cell of the Sato Grassmannian

Let $\mathcal{H} = \mathbb{C}((z^{-1}))$. A subspace $W \subseteq \mathcal{H}$ belongs to the **big cell** if the projection of $\mathcal{H}$ onto $\mathbb{C}[z]$ along
$z^{-1} \mathbb{C}\llbracket z^{-1} \rrbracket$ maps $W$ bijectively onto $\mathbb{C}[z]$. An **admissible basis** of such a $W$ is a basis $\Phi_0, \Phi_1, \Phi_2, \dots$ with

$$
\Phi_m(z) = \sum_{p \le m} \varphi_{m, p}\, z^p , \qquad \varphi_{m, m} = 1 .
$$

There is one, the elements of $W$ that are projected to $1, z, z^2, \dots$. For a partition $\lambda = (\lambda_1 \ge \lambda_2 \ge \dots)$ with at most $n$ positive parts put

$$
\xi_\lambda(W) = \det \bigl( \varphi_{j-1,\, i-1-\lambda_i} \bigr)_{1 \le i, j \le n} , \qquad \varphi_{m, p} = 0 \text{ for } p > m .
$$

This number depends neither on $n$ nor on the admissible basis. The **τ-function** of $W$ is the formal sum

$$
\tau_W = \sum_\lambda \xi_\lambda(W)\, s_\lambda
$$

over all partitions, where $s_\lambda$ is the Schur function: the symmetric function in infinitely many variables whose value in $N$ variables is the Schur polynomial $s_\lambda(x_1, \dots, x_N)$ if $\lambda$ has at most $N$ positive parts, and $0$ otherwise. The sum is an element of the completion $\prod_{d \ge 0} \Lambda_d$ of the ring $\Lambda = \bigoplus_d \Lambda_d$ of the symmetric functions with
complex coefficients. As $\Lambda$ is the polynomial ring in the power sums $p_1, p_2, \dots$, $\tau_W$ is a formal power series in these variables, with constant term $1$.

## Depends on

- [The Schur polynomial as a quotient of alternants](../../../../../RepresentationTheory/lie-and-topological-representations/schur-weyl-duality/schur-polynomial.md), for the Schur functions, which are the limits of the Schur polynomials for a growing number of
  variables

## Proof depends on

- [Power sums freely generate the complex symmetric functions](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/power-sums-generate-the-symmetric-functions.md), applied in each degree of the completion with $p_i$ of weight $i$.

## Expansion

Check the correspondence with the big cell against the cited source. State the Hirota bilinear equations for $\tau_W$ and describe the action of multiplication by powers of $z$.

## Sources

- M. Mulase, *Algebraic theory of the KP equations*, in *Perspectives in Mathematical Physics*, International Press, 1994, §3, Theorem 3.3, for the big cell, and §7, Theorem 7.2 and Proposition 7.3, for the
  τ-function and its relation to the points of the big cell (not read; unverified). This form of the definition is the author's own and is defined here.
