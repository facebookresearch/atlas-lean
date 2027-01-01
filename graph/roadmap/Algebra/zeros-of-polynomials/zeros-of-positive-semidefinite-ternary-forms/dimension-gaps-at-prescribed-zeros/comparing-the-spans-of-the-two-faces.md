# A strict dimension gap for ternary forms with prescribed zeros

Let $H_m$ be the real vector space of homogeneous polynomials of degree $m$ in three variables. Fix an integer $d\ge 3$ and a set $\Gamma$ of $s$ distinct points in $\mathbb{RP}^2$. Let $I_d(\Gamma)\subset H_d$ consist of the forms that vanish at every point of $\Gamma$. Assume that $\Gamma$ is **$d$-independent**, in the following sense:

1. The common zero set of $I_d(\Gamma)$ in $\mathbb{CP}^2$ is precisely $\Gamma$.
2. For each $P\in\Gamma$, the subspace of $H_d$ of forms vanishing to order at least two at $P$ and at least one at every other point of $\Gamma$ has real codimension $s+2$.

In $H_{2d}$, let $P(\Gamma)$ be the cone of forms nonnegative on $\mathbb R^3$ that vanish on $\Gamma$. Let $\Sigma(\Gamma)$ be the cone of forms vanishing on $\Gamma$ that can be written as finite sums of squares of real forms in $H_d$. Neither definition forbids additional zeros.

Put $N=\binom{d+1}{2}$. If $N+1\le s\le N+d-2$, then

$$
\dim_{\mathbb R}\operatorname{span}_{\mathbb R}P(\Gamma)
\;>\;
\dim_{\mathbb R}\operatorname{span}_{\mathbb R}\Sigma(\Gamma).
$$

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [The submodule of forms of a given degree](../../../polynomials/multivariate-polynomials-and-their-coefficients/forms-of-a-given-degree.md)
- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)
- [Order of vanishing at a point](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/multiplicity-of-a-hypersurface-at-a-point/order-at.md)
- [Scaling invariance of the order of vanishing](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/multiplicity-of-a-hypersurface-at-a-point/order-at-smul.md)
- [Finite sums of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Proof depends on

- [The monomial basis of a multivariate polynomial algebra](../../../polynomials/multivariate-polynomials-and-their-coefficients/basis-of-multivariate-monomials.md)
- The number of size-$m$ multisets on three indices, counted with repetitions (see `Sym.card_sym_eq_choose` below).
- Restriction of the monomial basis to the homogeneous submodule: index the degree-$m$ basis by the multiplicity vectors of multisets of $m$ variable indices.
- Full span of the nonnegative face in the degree-$2d$ double-vanishing space under $d$-independence (Blekherman, Iliman and Kubitzke, Proposition 1.3, p. 3). This is an outstanding proof obligation, not just the containment from double vanishing.
- [Finite generation of a positive-weight polynomial piece](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/finite-generation-of-a-weight-piece.md)
- [Evaluation at an affine point](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/eval-at.md)
- [Vanishing to order at least two via first partial derivatives](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/multiplicity-of-a-hypersurface-at-a-point/two-le-order-at-iff.md)
- [Termwise vanishing of a finite sum of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/ordered-zero-sum.md)
- [Homogeneous weights add under multiplication](../../../polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weight-of-a-product.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [Products of spanning families in an algebra](../../../modules/products-of-spanning-families.md)
- [Unordered pairs with repetition from a finite set](../../../../Combinatorics/elementary-enumeration/symmetric-powers-as-nondecreasing-finite-tuples/unordered-pairs-including-repetitions.md)
- [A linearly independent family is no larger than a finite spanning set](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Expansion

Separate the following tasks from pp. 2–3, 5–6 and 19 of the preprint by Blekherman, Iliman and Kubitzke. For the weighted polynomial results above, give each variable weight one.

- Formalize the common zero condition over the complex numbers and the independent real conditions at one marked point. Check that the orders of vanishing are independent of representatives. Restrict the monomial basis to exponent vectors of total degree $m$ by requiring all other coefficients to vanish. Identify the three exponents with the multiplicities of the three variable indices in a multiset of size $m$. Use the count for both $m=d$ and $m=2d$, and determine the dimension of $I_d(\Gamma)$ using the evaluation map.
- For Proposition 1.3 take a basis $q_i$ of $I_d(\Gamma)$ and work in an affine chart at each prescribed point $P$. Check that the differentials span the cotangent space. For every nonzero tangent vector $v$, establish strict positivity for the **sum** of Hessian terms, $D^2(\sum_i q_i^2)_P(v,v)=2\sum_i (Dq_i(P)v)^2>0$, not for each summand. Use this local bound and positivity off the prescribed points to control small perturbations by forms with double zeros and obtain full span. Express double vanishing in local coordinates and count the conditions at the prescribed points, as in Lemma 6.1.
- For the sums-of-squares face, pass from vanishing of a sum of squares to vanishing of each summand before squaring. Bound the span using products of basis elements of $I_d(\Gamma)$ indexed by unordered pairs, including repetitions.
- Compare the estimates in degree $2d$ throughout the stated interval, including both endpoints. Distinguish the strict part of Corollary 1.7 from its equality case.

## Related results

- [A nine-point certificate for a nonnegative ternary sextic](../nine-point-separation-certificates/separation-by-nine-cubic-intersections.md) separates a single sextic using evaluations at zeros of two auxiliary cubics; here the prescribed points are zeros of the forms in the faces themselves.

## Sources

- Grigoriy Blekherman, Sadik Iliman and Martina Kubitzke, [*Dimensional differences between faces of the cones of nonnegative polynomials and sums of squares*](https://arxiv.org/pdf/1305.0642v1), arXiv:1305.0642v1 (2013), pp. 1–2 for the forms and the faces, Definition 1.2, Proposition 1.3 and Corollary 1.7, p. 3, Lemma 2.1 and Corollary 2.2, p. 5, the proof of Proposition 1.3, pp. 5–6 (use the Hessian sum, not the individual strict inequalities on p. 6), and Lemma 6.1 with (6.1), p. 19.
- Journal edition: [*Int. Math. Res. Not. IMRN* 2015, no. 18, 8437–8470](https://doi.org/10.1093/imrn/rnu202) (not read; unverified).
- Mathlib: [Sym.card_sym_eq_choose](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Sym/Card.lean#L112 "Sym.card_sym_eq_choose") for counting multisets of variable indices in each degree.
