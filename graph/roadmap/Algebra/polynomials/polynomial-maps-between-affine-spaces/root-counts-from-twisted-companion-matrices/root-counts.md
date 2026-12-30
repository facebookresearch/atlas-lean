# Counting roots with a twisted companion matrix

Let $q$ be a prime power, $n\ge 1$, and $E=\mathbb F_{q^n}$. Let $\sigma$ be an automorphism of $E$ with fixed field $\mathbb F_q$, so that $\sigma$ generates $\operatorname{Gal}(E/\mathbb F_q)$. Take $a_0,\ldots,a_d\in E$ with $d\ge 1$ and $a_0a_d\ne 0$. On $E$, the $\sigma$-linearized polynomial $L$ and its associated projective polynomial $P_L$ are given by

$$L(x)=\sum_{i=0}^{d} a_i\sigma^i(x),\qquad P_L(y)=\sum_{i=0}^{d} a_i y^{[i]},\qquad y^{[i]}=\prod_{j=0}^{i-1}\sigma^j(y).$$

Here $\sigma^0$ is the identity and $y^{[0]}=1$. Form the $d\times d$ companion matrix $C_L$ over $E$: its first $d-1$ columns have ones on the subdiagonal and zeros elsewhere, and its last column is $-(a_0,\ldots,a_{d-1})^{\mathsf T}/a_d$. Put

$$A_L=C_L\,\sigma(C_L)\cdots\sigma^{n-1}(C_L),\qquad r_\lambda=\dim_E\ker(A_L-\lambda I_d)\quad(\lambda\in\mathbb F_q),$$

where the automorphisms act entrywise, the factors are multiplied in the displayed order, and $I_d$ is the identity matrix. Then the numbers of distinct roots **in $E$** are

$$\#\{y\in E:P_L(y)=0\}=\sum_{\lambda\in\mathbb F_q}\frac{q^{r_\lambda}-1}{q-1},\qquad \#\{x\in E:L(x)=0\}=q^{r_1}.$$

Only scalars from the base field index the sum. Their eigenspace dimensions are taken over the extension field $E$; a scalar that is not an eigenvalue contributes zero.

## Depends on

- [Finite fields](../../../../FieldTheory/finite-fields/finite-field-existence.md) and [the cyclic Galois group of a finite field extension](../../../../FieldTheory/finite-fields/structure-of-finite-fields/galois-group-is-generated-by-frobenius.md)
- [Fixed subfield](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md) and [finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [The linear map of a $\sigma$-linearized polynomial](linearized-map.md) and [its associated projective polynomial](projective-polynomial.md)
- [The ordered product of conjugate companion matrices](companion-product.md)
- [Linear map](../../../modules/linear-map.md), over $\mathbb F_q$ for $L$ on $E$, and over $E$ for $A_L$ on $E^d$.
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md), for the kernel defining $r_\lambda$. This is a geometric dimension, not a root multiplicity of the characteristic polynomial.

## Proof depends on

- [Projective roots of prescribed norm and lines in a twisted kernel](norm-fiber.md), the correspondence in the proof of Proposition 3. For each nonzero $\lambda\in\mathbb F_q$ choose $\alpha\in E^\times$ of norm $\lambda$ (`FiniteField.unitsMap_norm_surjective`).
- [Twisting the coefficients](coefficient-twist.md) and [nullity of a twist and the eigenspace at its norm](twisted-nullity.md), for the dimension of the kernel in that correspondence and the untwisted case $\alpha=1$.
- [Determinant of the twisted companion product](companion-determinant.md), for the index $\lambda=0$ in Theorem 6, with `Algebra.norm_ne_zero_iff` and `Matrix.ker_toLin_eq_bot`.
- `Projectivization.card''` counts lines in a kernel; `Module.natCard_eq_pow_finrank` counts all its vectors. In both applications the kernel being counted is over $\mathbb F_q$.

## Related results

- [The adjugate of a linearized polynomial with one-dimensional kernel](https://github.com/facebookresearch/atlas-lean/blob/74b21fce9e26fd2affe376a50679ad8779569825/graph/roadmap/Algebra/polynomials/polynomial-maps-between-affine-spaces/adjugates-of-linearized-polynomials/one-dimensional-kernel.md) ([#42836](https://github.com/facebookresearch/atlas-lean/pull/42836)) exchanges a kernel and an image using the adjugate of the Dickson matrix. The matrix used for the root counts here is instead built from the companion matrix of $\sigma$-degree $d$.

## Sources

- Gary McGuire and John Sheekey, [*A Characterization of the Number of Roots of Linearized and Projective Polynomials in the Field of Coefficients*](https://arxiv.org/pdf/1806.05853v2), *Finite Fields and Their Applications* (2019). In arXiv:1806.05853v2, §§2–2.1, pp. 3–4, for the hypotheses; §2.2, p. 6, for $P_L$; §2.3, equation (2), p. 7, and Remark 5, p. 9, for $A_L$ and its determinant; §2.4, p. 9, for the twist; §3.1, proof of Proposition 3, p. 10, and §3.2, Theorem 5, pp. 11–12, for the two inputs; §3.3, Theorem 6, p. 12, for both numerical formulas.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [FiniteField.unitsMap_norm_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/GaloisField.lean#L216), [Algebra.norm_ne_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Norm/Basic.lean#L109-L110) and [Matrix.ker_toLin_eq_bot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/ToLinearEquiv.lean#L91-L93) for the norm and kernel facts; [Projectivization.card''](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Projectivization/Cardinality.lean#L99) and [Module.natCard_eq_pow_finrank](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finiteness.lean#L97-L100) for the cardinalities.
