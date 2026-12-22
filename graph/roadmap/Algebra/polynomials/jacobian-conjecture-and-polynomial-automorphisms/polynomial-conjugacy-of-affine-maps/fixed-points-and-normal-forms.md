# Fixed points and normal forms for affine automorphisms

Let $K$ be an algebraically closed field of characteristic zero and $n\ge 1$. Consider invertible affine maps on $K^n$, written $f(x)=Ax+b$ with $A\in\mathrm{GL}_n(K)$ and $b\in K^n$. The conjugating map need not be affine: $f$ and $g$ are polynomially conjugate if $h\circ f=g\circ h$ for some polynomial map $h:K^n\to K^n$ with a polynomial inverse.

**Theorem (Blanc, Theorem 1, part 1).** The existence of a fixed point separates two disjoint cases; no map in one case is polynomially conjugate to a map in the other.

**With a fixed point.** Suppose $f(x)=Ax+b$ and $g(x)=Bx+c$ each fix a point of $K^n$. They are polynomially conjugate if and only if $B=PAP^{-1}$ for some $P\in\mathrm{GL}_n(K)$. Thus the Jordan blocks of the linear parts, including their sizes, classify these maps.

**Without a fixed point.** Every such $f$ is polynomially conjugate to an almost-diagonal map of the form

$$
(x_1,x_2,\ldots,x_n)\longmapsto(x_1+1,\alpha_2x_2,\ldots,\alpha_nx_n),\qquad \alpha_i\in K^\times.
$$

Two maps in this form are polynomially conjugate exactly when their lists of scalars $\alpha_2,\ldots,\alpha_n$ agree up to permutation, with multiplicity. For $n=1$ the list is empty.

## Depends on

- [Field](../../../rings-and-fields/field.md) gives the base field $K$, and [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) gives the meaning of characteristic zero.
- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md) describes maps by their coordinate polynomials, and [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md) gives the substitution in the conjugacy equation.
- [Jordan normal form](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md) gives a block representative for a linear part under similarity; its characteristic polynomial splits over $K$.

## Proof depends on

- In Proposition 2, translating a fixed point of each map to the origin reduces both maps to their linear parts, and the derivative of a polynomial conjugator at the origin, computed by the chain rule of [Pderiv aeval](../../../not-yet-classified/pderiv-aeval/pderiv-aeval.md), then intertwines those parts by an invertible matrix.
- For a map without a fixed point, Proposition 3 uses the polynomial corrections of Lemma 1 to construct a triangular change of coordinates that removes the off-diagonal entries of its Jordan blocks while retaining the translation.
- For uniqueness in Proposition 3, Lemma 2 makes the nonzero entries of the conjugator’s [Jacobian matrix of a regular function](../../polynomial-maps-between-affine-spaces/jacobian.md) independent of the translated coordinate, so evaluation at the origin gives a similarity between the two diagonal linear parts. This also uses that the conjugator's [Jacobian determinant](../jacobian-det.md) is a nonzero constant. It is a unit of the polynomial ring, because the chain rule of [Pderiv aeval](../../../not-yet-classified/pderiv-aeval/pderiv-aeval.md), applied to the composite of the conjugator with its polynomial inverse, writes the identity matrix as the product of the two Jacobian matrices, the conjugator's one evaluated along the inverse.

## Expansion

Formalize conjugacy inside the group of polynomial automorphisms and show that similarity in the fixed-point case and the multiset of scalars in the fixed-point-free case give complete invariants.

## Related results

- [When a special plane automorphism has a closed conjugacy class](https://github.com/facebookresearch/atlas-lean/blob/6fda09d7c76d510668f1f4a5a953953d3cc7b518/graph/roadmap/Algebra/polynomials/polynomial-automorphisms-of-the-plane/closed-conjugacy-classes-of-special-plane-maps/criterion-for-a-closed-special-conjugacy-class.md) concerns closedness of a class in the special plane automorphism group, not equivalence of two affine maps under polynomial conjugacy.
- [Conjugacy of strictly triangular automorphisms of the polynomial plane](https://github.com/facebookresearch/atlas-lean/blob/d3a2b0bbd4e23aab62047087c58d1905db5669fc/graph/roadmap/Algebra/polynomials/polynomial-automorphisms-of-the-plane/strict-triangular-conjugacy-on-the-polynomial-plane.md) uses triangular conjugators for strictly triangular maps in dimension two.

## Sources

- Jérémy Blanc, [*Conjugacy classes of affine automorphisms of $\mathbb K^n$ and linear automorphisms of $\mathbb P^n$ in the Cremona groups*](https://doi.org/10.1007/s00229-005-0617-7), *Manuscripta Mathematica* **119** (2006), no. 2, 225–241; Zbl 1093.14017. Locators for [arXiv:math/0610196v1](https://arxiv.org/pdf/math/0610196v1): field and group conventions on pp. 1–2, almost-diagonal maps and Theorem 1, part 1 on p. 2; §3, Proposition 2 on p. 4 and Proposition 3 with Lemmas 1–2 on pp. 6–8.
