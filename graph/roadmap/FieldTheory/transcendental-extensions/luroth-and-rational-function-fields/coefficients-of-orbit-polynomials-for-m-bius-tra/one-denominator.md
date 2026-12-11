# One split denominator for the nonconstant orbit coefficients

Let $F$ be a field and let $G\leq\operatorname{PGL}_2(F)$ be finite of order $m$. For an indeterminate $x$, each $s\in G$ gives a fractional linear function $s(x)$. Using a second indeterminate $T$, write

$$\prod_{s\in G}(T-s(x))=\sum_{r=0}^{m}\alpha_r(x)T^r\qquad\text{in }F(x)[T].$$

There is a single nonzero $A\in F[x]$ that splits over $F$ and has degree less than $m$, with the following property. For every $r$ with $\alpha_r(x)\notin F$, there is a polynomial $B_r\in F[x]$ satisfying

$$\alpha_r(x)=\frac{B_r(x)}{A(x)},\qquad \gcd(B_r,A)=1,\qquad \deg B_r=m.$$

Thus each displayed fraction is already in lowest terms. The numerator degree condition is only for nonconstant coefficients; the common denominator itself can be constant.

## Depends on

- [Projectivity and projective linear group](../../../../Geometry/affine-and-projective-geometry/projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md)
- [Rational function fields](../../exists-alg-equiv-apply-x-eq-moebius.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Bézout’s identity for a greatest common divisor](../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md), for coprimality of numerator and denominator in $F[x]$.

## Proof depends on

- [Artin's degree formula for a fixed field](../../../galois-theory/galois-correspondence-and-fixed-fields/artin-fixed-field-degree.md), applied to the action on $F(x)$.
- [The extension degree given by a reduced rational function](../extension-degree.md)
- [Tower law for degrees of field extensions](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- [Rational function fields](../../exists-alg-equiv-apply-x-eq-moebius.md)

## Expansion

Use the invariant coefficients of the orbit product and formalize the common-denominator construction in Gow–McGuire, Lemma 13 (pp. 23–24). Bound its degree using the identity transformation, then use the lower bound on the degree of a nonconstant invariant to rule out cancellation.

## Related results

- [The polynomial of the translates of a ring element](https://github.com/facebookresearch/atlas-lean/blob/d5e5adcbbd57c59eeab234ee7d9bb6ab2bb4464a/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/polynomial-of-translates.md)
- [The coefficients of the polynomial of translates are invariant](https://github.com/facebookresearch/atlas-lean/blob/d5e5adcbbd57c59eeab234ee7d9bb6ab2bb4464a/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/fixed-coefficients.md)

## Sources

- R. Gow and G. McGuire, [*Invariant Rational Functions, Linear Fractional Transformations and Irreducible Polynomials over Finite Fields*](https://arxiv.org/pdf/2105.11247v4), arXiv:2105.11247v4 (26 August 2021), §4.1, Lemma 13, pp. 23–24; §4, p. 21 for the orbit product. Published in *Finite Fields and Their Applications* 79 (2022), article 101991.
