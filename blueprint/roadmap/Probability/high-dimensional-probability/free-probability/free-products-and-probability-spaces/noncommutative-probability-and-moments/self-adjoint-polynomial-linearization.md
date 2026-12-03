# Self-adjoint polynomial linearizations

Let $\mathcal P=\mathbb C\langle X_1,\ldots,X_n\rangle$ be the unital free
polynomial star-algebra with $X_i^*=X_i$. A linearization of $p\in\mathcal P$ is
an affine matrix pencil of size $m\ge 1$

$$
L_p=b_0+\sum_{i=1}^n b_iX_i
=\begin{pmatrix}0&u\\ v&Q\end{pmatrix},\qquad b_i\in M_m(\mathbb C),
$$

where $u$ and $v$ have sizes $1\times(m-1)$ and $(m-1)\times1$, $Q\in M_{m-1}(\mathcal P)$ is invertible over the free polynomial algebra, and
$p=-uQ^{-1}v$. It is self-adjoint if $b_i^*=b_i$ for every coefficient.

## Construction

The affine condition says that every entry has degree at most
one. A unital algebra evaluation preserves the two-sided inverse of $Q$. At a unital star-algebra evaluation with self-adjoint images of the variables,
Hermitian coefficients make the evaluated pencil self-adjoint.

## Depends on

- [Rings](../../../../../Algebra/rings-and-fields/ring.md)
- [Modules and vector spaces](../../../../../Algebra/modules/module.md)
- [Matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/matrix.md)

## Sources

- Serban Belinschi, Tobias Mai and Roland Speicher, Analytic subordination theory of operator-valued free additive convolution and the solution of a general random matrix problem, Journal für die reine und angewandte Mathematik 732 (2017), 21–53, DOI 10.1515/crelle- 2014-0138 — [checked edition](https://arxiv.org/abs/1303.3196), Definition 3.1, pp.16–17.
