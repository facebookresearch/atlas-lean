# A smooth affine hypersurface with the same integer solvability as a given polynomial

Encode polynomials with integer coefficients as natural numbers by a structural encoding, one that lists the coefficients and exponents, is primitive recursive and has primitive recursive decoding; the source fixes no encoding, and the page assumes one of this kind. There is a map sending each nonconstant polynomial $f \in \mathbb Z[x_1, \dots, x_n]$ to a polynomial $F \in \mathbb Z[x_1, \dots, x_{n+1}]$, computed by some multi-stack machine on codes ([mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)), such that:

1. the equation $f = 0$ is solvable in $\mathbb Z^n$ exactly when $F = 0$ is solvable in $\mathbb Z^{n+1}$;
2. the affine variety $\operatorname{Spec} \mathbb Q[x_1, \dots, x_{n+1}]/(F)$ is a [smooth](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md) variety over $\mathbb Q$ that is geometrically integral;
3. the total degree of $F$ is twice that of $f$.

## Depends on

- [Smooth morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Bertini's theorem with base points: almost every divisor in a linear system is smooth off the base locus](../../birational-geometry/bertini-theorem-away-from-the-base-locus.md)
- [Jacobian criterion for smoothness over a field](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/jacobian-criterion-over-a-field.md)

## Expansion

The source's proof is on p. 3. A good expansion adds pages for three facts that it uses without proof:

1. that a multi-stack machine decides, from the code of a polynomial $F \in \mathbb Z[x_1, \dots, x_{n+1}]$, whether $\operatorname{Spec} \mathbb Q[x_1, \dots, x_{n+1}]/(F)$ is smooth over $\mathbb Q$;
2. that a scheme of finite type over $\mathbb Q$ is smooth over $\mathbb Q$ exactly when its base change to $\mathbb C$ is smooth over $\mathbb C$;
3. that the map sending $f$ to $F = c\,(x_{n+1}^2 - x_{n+1}) + f^2$ is computable, where $c$ is the least positive integer for which this $F$ passes the test of item 1.

## Sources

- B. Poonen, *Automorphisms mapping a point into a subvariety*, Journal of Algebraic Geometry 20(4):785–794, 2011, doi:10.1090/S1056-3911-2011-00543-2 (not read; unverified); read in arXiv:0902.3571v1, <https://arxiv.org/abs/0902.3571v1>, whose numbering and page numbers are used: §4, Lemma 4.1 and its proof (p. 3).
