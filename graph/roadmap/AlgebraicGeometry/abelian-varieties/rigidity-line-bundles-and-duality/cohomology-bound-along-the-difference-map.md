# A cohomology bound along the difference map

Let $A$ be an abelian variety of dimension $g$ over an algebraically closed field $k$ and let $L$ be a line bundle on $A$ with zero-dimensional translation stabilizer. Set $D(x,y)=x-y$ on $A\times A$ and $F=L\boxtimes L^{-1}$. Then all the sheaves $R^q D_*F$ are supported on the translation stabilizer, and they vanish for $q>g$. Consequently

$$
H^n(A\times A,F)=0\qquad(n>g).
$$

In particular two different cohomology degrees of $L$ cannot both be nonzero.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md), for $L$
- [Theorem of the cube, theorem of the square and the seesaw principle](theorem-of-the-cube.md),
  for the stabilizer $K(L)$ in item 5
- [Cohomology](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/cohomology.md), for $H^r(A,L)$
- Here $F$ is the tensor product of the pullback of $L$ along the first projection and that of its dual along the second. The support of a sheaf consists of the points with nonzero stalk.

## Proof depends on

- [Translation stabilizer and the kernel after field extension](translation-stabilizer-and-the-kernel-after-field-extension.md)
- [Acyclicity of a nontrivial translation-invariant line bundle](acyclicity-of-a-nontrivial-translation-invariant-line-bundle.md)
- [Dual abelian variety](dual-abelian-variety.md), for translation invariance of $t_a^*L\otimes L^{-1}$.
- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md), for coherence of proper higher direct images and Serre duality.
- For a flat projective family over a noetherian base and a line bundle on the total space, if fibre cohomology vanishes in every degree above $b$ at a point, the higher direct image stalks there vanish above $b$. This includes $b=-1$ by cohomology and base change in descending degrees.
- Coherent cohomology vanishes above the dimension. A coherent sheaf with finite support on closed points has no higher cohomology.
- [Cohomology of a sheaf from its direct images in two degenerate cases](../../../Topology/sheaves-on-spaces/direct-and-inverse-images-of-sheaves/cohomology-from-direct-images-in-two-degenerate-cases.md), case 2, since every $R^qD_*F$ has finite support.
- Over a field the coherent Künneth formula identifies $H^n(A\times A,F\boxtimes G)$ with the direct sum of $H^i(A,F)\otimes H^j(A,G)$ for $i+j=n$, for line bundles $F,G$. Here $\boxtimes$ is the tensor product of the pullbacks by the two projections.
- The canonical bundle of an abelian variety is trivial by translation of a basis of cotangent vectors at the origin.

## Expansion

Check the direction of subtraction and of Serre duality. Identify $D$ with a projection by a change of variables. Restrict $F$ to the fibre $(a+y,y)$ and apply acyclicity off the stabilizer. It suffices to check closed points because the supports are closed and the base is of finite type over $k$. Use the second degenerate case of Leray for the bound, then pair $H^i(A,L)$ with $H^{g-j}(A,L^{-1})$ for $i>j$.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), for the setting of the vanishing theorem.
