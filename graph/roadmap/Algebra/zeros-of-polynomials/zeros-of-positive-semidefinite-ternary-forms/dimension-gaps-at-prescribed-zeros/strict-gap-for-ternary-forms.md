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

- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md) distinguishes vanishing at prescribed real points from the common zero set taken over the complex numbers in the first independence condition.
- [Finite sums of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md) is used in the real polynomial ring; when a sum of real squares vanishes at a real point, each squared form vanishes there.

## Proof depends on

- Proposition 1.3 (v1, p. 3) identifies the span of the nonnegative face for a $d$-independent set with the space of degree-$2d$ forms vanishing to order at least two at every prescribed point.
- Lemma 6.1 (v1, p. 19) bounds the dimension of the nonnegative face from below by counting double-vanishing conditions and that of the sums-of-squares face from above by counting products of degree-$d$ forms through $\Gamma$.

## Expansion

Formalize the two independence conditions and compare the real linear spans of the two faces in the stated cardinality range.

## Related results

- [A nine-point certificate for a nonnegative ternary sextic](https://github.com/facebookresearch/atlas-lean/blob/d51761a2f35ce0742266c89a162d08820038fe48/graph/roadmap/Algebra/zeros-of-polynomials/zeros-of-positive-semidefinite-ternary-forms/nine-point-separation-certificates/separating-a-sextic-from-cubic-squares.md) separates a single sextic using evaluations at zeros of two auxiliary cubics; here the prescribed points are zeros of the forms in the faces themselves.

## Sources

- Grigoriy Blekherman, Sadik Iliman and Martina Kubitzke, [*Dimensional differences between faces of the cones of nonnegative polynomials and sums of squares*](https://doi.org/10.1093/imrn/rnu202), *Int. Math. Res. Not. IMRN* 2015, no. 18, 8437–8470. Locators refer to [arXiv:1305.0642v1](https://arxiv.org/pdf/1305.0642v1): prescribed-zero faces, p. 2; Definition 1.2, Proposition 1.3 and the strict inequality in Corollary 1.7, p. 3; Lemma 6.1, p. 19.
