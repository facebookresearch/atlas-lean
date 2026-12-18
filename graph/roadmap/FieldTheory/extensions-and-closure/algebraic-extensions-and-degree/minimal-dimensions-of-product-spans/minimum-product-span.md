# The minimum dimension of a product span in a field extension

Let $K\subseteq L$ be commutative fields. Assume that each $x\in L$ algebraic over $K$ has separable minimal polynomial over $K$. The extension itself need not be algebraic. Fix positive integers $r,s\le\dim_K L$.

For $K$-linear subspaces $A,B\subseteq L$, write $\langle AB\rangle_K$ for the space of finite $K$-linear combinations of products $ab$ with $a\in A$ and $b\in B$. Set

$$
\mu_{K,L}(r,s)=\min_{\substack{\dim_K A=r\\ \dim_K B=s}}\dim_K\langle AB\rangle_K,
\qquad
\mathcal D_{K,L}=\{[H:K]:K\subseteq H\subseteq L,\ H\text{ a field},\ [H:K]<\infty\}.
$$

**Theorem (Eliahou–Kervaire–Lecouvey, 1.1).** The minimum product-span dimension is

$$
\mu_{K,L}(r,s)=\min_{h\in\mathcal D_{K,L}}
 h\left(\left\lceil\frac r h\right\rceil+\left\lceil\frac s h\right\rceil-1\right).
$$

Here $\lceil u\rceil$ is the least integer at least $u$. The right-hand minimum uses only degrees realized by intermediate fields: $H=K$ always contributes $1$, and $H=L$ is eligible if $[L:K]$ is finite. The formula gives a lower bound for every pair of the prescribed dimensions and asserts attainment by some pair; it does not classify the pairs that attain it.

## Depends on

- [Algebraic element](../algebraic-element-and-algebraic-extension.md) identifies which elements the hypothesis tests. The [Minimal polynomial of an algebraic element](../minimal-polynomial.md) must have no repeated roots in a splitting field. In the terminology of [Separable extension](../../separable-and-purely-inseparable-extensions/separable-extension.md), separability is required here only of the algebraic elements of $L$ over $K$.
- Over the [Field](../../../../Algebra/rings-and-fields/field.md) $K$, a [Submodule](../../../../Algebra/modules/submodule.md) of $L$ is a linear subspace. In this $K$-algebra `Submodule.mul_def` takes the span of the pairwise products; the product span need not equal the set of individual products.
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) applies to both factors and their product span, since products of basis vectors span it. A [Subfield](../../../../Algebra/rings-and-fields/subfield.md) of $L$ containing $K$ contributes its [Degree of a field extension](../degree-of-a-field-extension.md) when that degree is finite.

## Proof depends on

- For $W=\langle AB\rangle_K$, its stabilizer $H=\{x\in L:xW\subseteq W\}$ is a finite-degree intermediate field; the linear Kneser bound of Hou, Leung and Xiang, recalled as Theorem 3.1, applied to the $H$-spans of $A,B$ (whose product still spans $W$) gives the lower bound because their dimensions over $H$ are at least $\lceil r/[H:K]\rceil$ and $\lceil s/[H:K]\rceil$ (§3, pp. 3–4).
- Choose an intermediate field $H$ attaining the degree minimum, put $h=[H:K]$, $u=\lceil r/h\rceil$ and $v=\lceil s/h\rceil$, and use Lemma 4.1 and Proposition 4.2 to construct $H$-spaces of dimensions $u,v$ with product-span dimension at most $u+v-1$ by taking powers of a transcendental element or, by [Finitely many algebraic elements generate a finite extension](../finitely-generated-algebraic-extension-is-finite.md) and the [Primitive element theorem for finite separable field extensions](../../separable-and-purely-inseparable-extensions/primitive-element-theorem.md), of a generator of a sufficiently large finite separable subextension; the module formula in [Tower law for degrees of field extensions](../../../../LinearAlgebra/bases-and-dimension/tower-law.md) multiplies dimensions by $h$ on restriction to $K$, after which shrinking the factors to dimensions $r,s$ gives the upper bound (§4, pp. 4–5).
- [Saturating the factors by the stabilizer preserves their product span](stabilizer-saturation-product-span.md)
- [The ceiling-minimum upper bound for product spans](product-span-ceiling-upper-bound.md)

## Expansion

For the lower bound, show that the product-span stabilizer $H$ is an intermediate field of finite degree $h=[H:K]$. Use the product-span identity under saturation to apply the linear Kneser inequality of Hou–Leung–Xiang (Theorem 3.1) to the $H$-spans of the two factors. Show that their dimensions over $H$ are at least $\lceil r/h\rceil$ and $\lceil s/h\rceil$, respectively, and compare the resulting lower bound with the minimum over intermediate-field degrees. The ceiling-minimum upper-bound page covers the construction using a field that realizes the numerical minimum.

## Related results

- [Common-ratio bases for subspaces with minimal product span over a finite field of constants](https://github.com/facebookresearch/atlas-lean/blob/108dce89acca6f65a2e85a3fd0df01ae6e1a54dc/graph/roadmap/FieldTheory/transcendental-extensions/common-ratio-bases/minimal-product-span.md) describes bases of a pair satisfying a specified equality under additional hypotheses.
- [Function spaces whose products span twice their dimension](https://github.com/facebookresearch/atlas-lean/blob/28be385016487d67c3fae8ad860740778bef88e4/graph/roadmap/FieldTheory/transcendental-extensions/spaces-with-small-product-span/twice-the-dimension.md) studies the square of one space in a function field.
- [A common stabilizing subfield for small product spans with a fixed factor](https://github.com/facebookresearch/atlas-lean/blob/8274e2e2c9c3278321aee3753c325ff62ca5db86/graph/roadmap/FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/stabilizing-subfields-of-small-product-spaces/common-stabilizing-subfield.md) finds one field stabilizing deficient products as the second factor varies; it does not compute the minimum over both factors.

## Sources

- Shalom Eliahou, Michel Kervaire and Cédric Lecouvey, *On the product of vector spaces in a commutative field extension*, *Journal of Number Theory* **129** (2009), no. 2, 339–348, DOI `10.1016/j.jnt.2008.06.004`. Locators for [arXiv:0802.4186v1](https://arxiv.org/abs/0802.4186v1): definitions pp. 1–2; Theorem 1.1 p. 2; the recalled linear Kneser theorem and lower bound pp. 3–4; Lemma 4.1, Proposition 4.2 and attainment pp. 4–5.
