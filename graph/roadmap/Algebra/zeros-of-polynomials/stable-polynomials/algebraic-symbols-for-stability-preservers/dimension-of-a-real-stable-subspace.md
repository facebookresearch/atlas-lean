# Dimension bound for a real subspace of stable polynomials

Let $n\ge1$ be an integer and let $V$ be a real vector subspace of $\mathbb R[z_1,\ldots,z_n]$. Suppose every nonzero member of $V$ is real stable: it has no zero with all coordinates in the open upper half-plane. Then

$$
\dim_{\mathbb R}V\le2.
$$

No finite-dimensionality or common degree bound is assumed. The zero subspace is allowed.

## Depends on

- [Real stable polynomials](../is-real-stable.md)
- [Submodule](../../../modules/submodule.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md), for the dimension in the conclusion.
- [Proper position of real polynomials in several variables](proper-position-in-several-variables.md), for the order on pairs in the subspace.
- [Proper position in both orders forces proportionality](proper-position-in-both-orders.md), for the case when both orders hold.

## Proof depends on

- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md), for the parameter interval joining two members of the subspace.
- The real pencil criterion (Theorem 1.9): every nonzero polynomial in the real span of two real polynomials is real stable exactly when both polynomials are zero or they are in proper position in at least one order.
- Hurwitz’s theorem (Theorem 1.6): on a connected open domain, a locally uniform limit of nowhere-zero holomorphic functions is either nowhere zero or identically zero.
- Coefficientwise convergence with a common degree bound gives uniform convergence on compact sets. A real vector space of dimension greater than two contains three linearly independent vectors.

## Sources

- Julius Borcea and Petter Brändén, [*The Lee–Yang and Pólya–Schur programs. I. Linear operators preserving stability*](https://arxiv.org/pdf/0809.0401v3), arXiv:0809.0401v3 (13 March 2009), Theorem 1.6, p. 6, Theorem 1.9 and Corollary 1.10, p. 8, and Lemma 3.2(i) with the real case of its proof, p. 12. The [arXiv record](https://arxiv.org/abs/0809.0401v3) identifies this as the final version for *Inventiones Mathematicae* and gives the journal reference.
