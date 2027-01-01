# Euler characteristic of the normalized Poincaré bundle

Let $A$ be an abelian variety of dimension $g$ over an algebraically closed field $k$. Let $P$ be the normalized Poincaré line bundle on $A\times A^\vee$, trivial along the two zero sections, and let $q$ be projection onto $A^\vee$. Then $R^i q_* P=0$ for $i\ne g$ and $R^g q_*P$ is isomorphic to the skyscraper sheaf with fibre $k$ at the origin. In particular

$$
\chi(A\times A^\vee,P)=(-1)^g.
$$

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md), for $P$
- [Dual abelian variety](dual-abelian-variety.md), for $A^\vee$ and the Poincaré bundle
- [Cohomology](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/cohomology.md), for $H^r(A\times A^\vee,P)$
- The normalized Poincaré bundle is the universal rigidified family of line bundles in the identity component of the Picard scheme. A skyscraper with fibre $k$ at the origin is the pushforward of the structure sheaf of that reduced point.

## Proof depends on

- [Dual abelian variety](dual-abelian-variety.md), for the rigidified Picard functor and the identity $m^*Q\simeq Q\boxtimes Q$ for a translation-invariant bundle $Q$ and addition $m$.
- A nontrivial translation-invariant line bundle has zero cohomology in all degrees. For a translation-invariant $Q$ with some cohomology, Künneth applied to the pullbacks by addition and projection forces the least nonvanishing degree to equal twice itself. If $H^0(A,Q)\ne0$ the same comparison gives $h^0(A,Q)=1$, and the zero set of the unique section up to scale is translation invariant, hence empty, so $Q$ is trivial.
- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md), for the degenerate Leray case in item 1 and flat base change in item 2.
- For a projective flat family and a line bundle, the derived direct image over the local ring of a base point can be computed by a bounded finite free complex compatible with base change in this smooth projective setting. Splitting off unit entries gives a minimal complex with differentials zero modulo the maximal ideal.
- At a smooth closed point of dimension $g$ the local ring $R$ is regular. For a finite length module $M$, $\operatorname{Ext}^j_R(M,R)$ vanishes except at $j=g$, where its length equals that of $M$, by resolving the residue field by a regular system of parameters and using a composition series.
- For a bounded free cochain complex $F$ the hyper-Ext spectral sequence has terms $\operatorname{Ext}^j_R(H^i(F),R)$ contributing to degree $j-i$ of its dual.
- [The skyscraper sheaf at a point](../../../Topology/sheaves-on-spaces/skyscraper-sheaves/the-skyscraper-sheaf-at-a-point.md) and [acyclicity of flasque sheaves](../../../Topology/sheaves-on-spaces/flasque-sheaves/subsingleton-sheaf-h-succ-of-is-flasque.md), since the restriction maps of a skyscraper are surjective.
- [Cohomology of a sheaf from its direct images in two degenerate cases](../../../Topology/sheaves-on-spaces/direct-and-inverse-images-of-sheaves/cohomology-from-direct-images-in-two-degenerate-cases.md), case 2, to compute the Euler characteristic from the direct images.
- [Global sections of a proper, geometrically reduced and geometrically connected scheme over a field](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-schemes-over-a-field/constant-global-sections-over-a-field.md), for $H^0(A,\mathcal O_A)=k$.

## Expansion

Check the projection convention against the source. Show that the cohomology sheaves are supported at the origin by taking derived fibres. In a minimal complex there the first free module has rank one. Show the entries of the first differential span the cotangent space modulo the square of the maximal ideal: otherwise a nonzero tangent vector would allow the constant section $1$ to lift, trivializing the corresponding first-order deformation. Apply finite length duality to the complex to compute the top stalk. Treat $g=0$ directly.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), for the setting of the degree formula.
