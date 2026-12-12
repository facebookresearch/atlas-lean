# Frobenius recurrence and the residue eigenvector

Suppose $A$ has a simple pole at $0$ and $zA(z)=\sum_{k\ge0}A_kz^k$, so $A_0$ is its residue matrix. Let a solution of $w'=A(z)w$ on a slit neighborhood be given by $w(z)=z^\alpha\sum_{j\ge0}v_jz^j$, with $v_0\ne0$ and the vector series analytic at $0$. Then, for every $j\ge0$,

$$
(\alpha+j)v_j=\sum_{k=0}^{j}A_kv_{j-k}.
$$

In particular $A_0v_0=\alpha v_0$, the case $j=0$: the exponent is an eigenvalue of the residue, and the leading coefficient is a corresponding eigenvector.

In the pinned Mathlib, `tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm` is the Cauchy product of two absolutely convergent series in a complete normed ring, here square matrices with the vector series as columns; it gives the coefficients of $zA(z)$ times the vector series.

## Depends on

- [Simple singularity of a complex linear system](simple-singularity-of-a-linear-system.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [Residue of a function at a point](../cauchy-theory/residue-theorem/residue.md)
- [Eigenvector of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Proof depends on

- [Termwise differentiation of locally normally convergent holomorphic series](../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.4, (4.97), p. 134, and (4.100)–(4.103), p. 135.
