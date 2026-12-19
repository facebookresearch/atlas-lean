# The determinant bounds the poles of a holomorphic matrix inverse

**Lemma (Teschl, §4.3, proof of Lemma 4.10).** Let $U$ be a square matrix with holomorphic entries on a disc about $a\in\mathbb C$, and suppose $\det U$ is not identically zero there. Let $m$ be the order of vanishing of $\det U$ at $a$, with $m=0$ if $\det U(a)\ne 0$. Then $U$ is invertible on a sufficiently small punctured disc about $a$, and $(z-a)^mU(z)^{-1}$ extends holomorphically across $a$.

Write $\det U(z)=(z-a)^m h(z)$ with $h$ holomorphic and $h(a)\ne 0$. On a smaller disc where $h$ has no zeros, the adjugate formula off the center gives

$$(z-a)^m U(z)^{-1}=\frac{\operatorname{adj} U(z)}{h(z)},$$

where $\operatorname{adj} U$ is the transpose of the cofactor matrix. Each cofactor is polynomial in the entries of $U$, so the right-hand side is holomorphic across $a$.

## Depends on

- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Local normal form, nonconstant case](../cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/exists-eq-add-pow.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=144), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §4.3, proof of Lemma 4.10, p. 133.
- Pinned Mathlib: [inverse matrix via the adjugate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L170-L178) and [finite analytic order and factorization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Order.lean#L77-L96).
