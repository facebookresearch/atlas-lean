# Hilbert’s three-square theorem for ternary quartics

Let $f\in\mathbb R[x,y,z]$ be homogeneous of degree four: every monomial with nonzero coefficient has total degree four. Suppose $f(a,b,c)\ge 0$ for every $(a,b,c)\in\mathbb R^3$. Then there are homogeneous quadratic forms $q_1,q_2,q_3\in\mathbb R[x,y,z]$ such that, as a polynomial identity,

$$
f=q_1^2+q_2^2+q_3^2.
$$

Zero summands are allowed. The hypothesis includes quartics that are strictly positive away from the origin as well as those with a nontrivial real zero. This existence theorem is due to David Hilbert (1888); the proof cited here is due to Albrecht Pfister and Claus Scheiderer.

## Depends on

- [Finite sums of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md) describes sums of squares in a ring; here the ring is $\mathbb R[x,y,z]$ and the squared polynomials are quadratic forms.
- Pfister–Scheiderer, introduction and §1 (pp. 1 and 4), use nonnegativity at all real points and homogeneity in the three variables.

## Proof depends on

- Proposition 2.4 (p. 7) supplies the representation when the quartic vanishes at a nonzero real point.
- Lemma 3.1 (p. 10) puts a strictly positive definite quartic into coordinates in which it has the shape $z^4+f_2z^2+f_3z+f_4$ with $f_j\in\mathbb R[x,y]$ homogeneous of degree $j$ and $f-z^4$ nonnegative.
- The continuation in §9.2 (p. 25), using the [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md) as outlined on pp. 3–4, carries a solution of the auxiliary equation from the real-zero end of the path to a representation of the generic normalized quartic.
- Lemma 3.6 (p. 11) preserves representability by three squares under coefficientwise limits of forms in the normalized family, removing the genericity restriction in §9.2.

## Expansion

Formalize existence of the three quadratic forms, with the equality in the real polynomial ring.

## Related results

- [Four orthogonal classes of three-square representations](https://github.com/facebookresearch/atlas-lean/blob/a3f4d3eb8894ff601f541a1b73a30c2a6e55392f/graph/roadmap/Algebra/zeros-of-polynomials/zeros-of-positive-semidefinite-ternary-forms/four-classes-of-quartic-square-representations/four-orthogonal-classes.md) studies equivalence of representations under additional hypotheses; those hypotheses are not needed for existence.

## Sources

- Albrecht Pfister and Claus Scheiderer, [*An elementary proof of Hilbert’s theorem on ternary quartics*](https://doi.org/10.1016/j.jalgebra.2012.07.042), *J. Algebra* **371** (2012), 1–25. Locators refer to [arXiv:1009.3144v1](https://arxiv.org/pdf/1009.3144v1): Hilbert’s statement and its attribution to 1888, p. 1; outline of Pfister–Scheiderer’s proof, pp. 3–4; Proposition 2.4, p. 7; Lemmas 3.1 and 3.6, pp. 10–11; conclusion in §9.2, p. 25.
