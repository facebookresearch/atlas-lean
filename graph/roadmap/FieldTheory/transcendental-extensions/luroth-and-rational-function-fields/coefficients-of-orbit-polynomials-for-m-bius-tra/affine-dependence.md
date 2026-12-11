# A single nonconstant orbit coefficient parametrizes the others

Let $F$ be a field, $x$ an indeterminate, and $G$ a finite subgroup of $\operatorname{PGL}_2(F)$ of order $m$. Write $P_G(T)=\prod_{s\in G}(T-s(x))=\sum_{r=0}^m\alpha_r(x)T^r$. Choose any coefficient $u=\alpha_j(x)$ that is not in $F$. Every coefficient of $P_G$ has the form

$$\alpha_r(x)=\lambda_r u+\mu_r\qquad(\lambda_r,\mu_r\in F).$$

For a nonconstant $\alpha_r$ the scalar $\lambda_r$ is nonzero; a constant coefficient needs no $u$ term. In particular $P_G$ belongs to a linear one-parameter family: its coefficients are affine functions over $F$ of the same parameter $u$.

## Depends on

- [Projectivity and projective linear group](../../../../Geometry/affine-and-projective-geometry/projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md)
- [Rational function fields](../../exists-alg-equiv-apply-x-eq-moebius.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [One split denominator for the nonconstant orbit coefficients](one-denominator.md)
- [The extension degree given by a reduced rational function](../extension-degree.md), to test the degree of an invariant difference.
- [Artin's degree formula for a fixed field](../../../galois-theory/galois-correspondence-and-fixed-fields/artin-fixed-field-degree.md)
- [Tower law for degrees of field extensions](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- [Nonconstant rational functions are transcendental over the constants](../nonconstant-transcendental.md), since $x$ cannot satisfy an orbit polynomial all of whose coefficients are constant.

## Expansion

Formalize cancellation of the leading numerator terms with the shared denominator in Gow–McGuire, Lemma 14 (p. 24), and the choice of a nonconstant coefficient in Corollary 15 (pp. 24–25). Use coefficient invariance to conclude that the lower-degree difference is constant.

## Related results

- [The polynomial of the translates of a ring element](https://github.com/facebookresearch/atlas-lean/blob/d5e5adcbbd57c59eeab234ee7d9bb6ab2bb4464a/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/polynomial-of-translates.md)
- [The coefficients of the polynomial of translates are invariant](https://github.com/facebookresearch/atlas-lean/blob/d5e5adcbbd57c59eeab234ee7d9bb6ab2bb4464a/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/fixed-coefficients.md)

## Sources

- R. Gow and G. McGuire, [*Invariant Rational Functions, Linear Fractional Transformations and Irreducible Polynomials over Finite Fields*](https://arxiv.org/pdf/2105.11247v4), arXiv:2105.11247v4 (26 August 2021), §4.1, Lemma 14, p. 24, and §4.2, Corollary 15 and its proof, pp. 24–25. Published in *Finite Fields and Their Applications* 79 (2022), article 101991.
