# Curvature commutator on line-bundle-valued forms

Let $(X,\omega)$ be a Kähler manifold of complex dimension $n$ and $(F,h)$ a holomorphic line
bundle with a smooth Hermitian metric. Let $A=[i\Theta_{F,h},\Lambda_\omega]$, the commutator
of exterior multiplication by the Chern curvature form times $i$ with the adjoint of exterior
multiplication by $\omega$, in that order.

At a point of $X$ choose a unitary coframe $\theta_1,\ldots,\theta_n$ of $(1,0)$-forms in which

$$\omega=i\sum_{j=1}^n\theta_j\wedge\bar\theta_j,\qquad
i\Theta_{F,h}=i\sum_{j=1}^n\gamma_j\,\theta_j\wedge\bar\theta_j,
\qquad \gamma_1\le\cdots\le\gamma_n.$$

For $0\le p,q\le n$ write $u=\sum_{J,K}u_{J,K}\,\theta_J\wedge\bar\theta_K$ in a unit frame
of $F$ at the point. The indices $J,K\subseteq\{1,\ldots,n\}$ have sizes $p,q$; each wedge
uses increasing order, with the empty wedge equal to $1$. Then

$$\langle Au,u\rangle_{\omega,h}=
\sum_{J,K}\left(\sum_{j\in J}\gamma_j+\sum_{j\in K}\gamma_j-\sum_{j=1}^n\gamma_j\right)
|u_{J,K}|^2.$$

In bidegree $(n,q)$ with $1\le q\le n$ the bound used in the line bundle estimate is

$$\langle Au,u\rangle_{\omega,h}\ge (\gamma_1+\cdots+\gamma_q)|u|_{\omega,h}^2.$$

## Depends on

- [Bochner–Kodaira–Nakano identity and a priori estimate](bochner-kodaira-nakano-identity.md),
  for the curvature operator $A$
- [Lefschetz operators on forms](../../hodge-theory/kahler-hodge-theory/kahler-lefschetz-operators-and-sl2-action.md),
  for the pointwise action of $\Lambda_\omega$

## Proof depends on

- [Spectral theorem for normal matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md),
  for diagonalizing the Hermitian curvature matrix in a unitary coframe
- [Lefschetz operators on forms](../../hodge-theory/kahler-hodge-theory/kahler-lefschetz-operators-and-sl2-action.md),
  for the wedge and adjoint calculation on basis forms

## Sources

- J.-P. Demailly, *L² Vanishing Theorems for Positive Line Bundles and Adjunction Theory*,
  CIME lectures, Cetraro, 1994, [arXiv:alg-geom/9410022v3](https://arxiv.org/abs/alg-geom/9410022v3)
  (28 February 1995), §4, (4.8) on p. 29 and the diagonal **equality** in (4.10) on p. 30;
  §5, first inequality in the proof of Theorem (5.2), p. 33, for $p=n$.
