# Frobenius recurrence and the residue eigenvector

Suppose $A$ has a simple pole at $0$ and $zA(z)=\sum_{k\ge0}A_kz^k$, so $A_0$ is its residue matrix. Let a solution of $w'=A(z)w$ on a slit neighborhood be given by $w(z)=z^\alpha\sum_{j\ge0}v_jz^j$, with $v_0\ne0$ and the vector series analytic at $0$. Then, for every $j\ge0$,

$$
(\alpha+j)v_j=\sum_{k=0}^{j}A_kv_{j-k}.
$$

In particular $A_0v_0=\alpha v_0$: the exponent is an eigenvalue of the residue, and the leading coefficient is a corresponding eigenvector.

## Depends on

- [Simple singularity of a complex linear system](simple-singularity-of-a-linear-system.md)
- [Principal complex power $z^\alpha$](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/complex-powers-on-the-principal-branch/a-single-valued-power-for-complex-arguments.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Residue of a function at a point](../cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md)
- [Eigenvector of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Proof depends on

- [Termwise differentiation of locally normally convergent holomorphic series](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md)
- [Coordinate formula for the action of a matrix on a column](../../../LinearAlgebra/matrix-algebra/the-matrix-action-on-module-valued-columns/a-row-computes-one-coordinate-of-the-action.md)
- [Cauchy product of absolutely summable series](../../sequences-and-series/convergence/convergence-tests/cauchy-product-of-absolutely-summable-series/the-convolution-sum-gives-the-product-of-two-sum.md) for the series of a matrix entry and a vector component.
- [Identity theorem for analytic functions](../cauchy-theory/identity-theorem-for-analytic-functions.md)
- [Functions that agree near a point have the same power series there](../analytic-function-spaces/analytic-continuation-and-monodromy/power-series-of-agreeing-functions-are-equal.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS Graduate Studies in Mathematics 140, author-hosted version, §4.4, (4.97), p. 134, and (4.100)–(4.103), p. 135.
