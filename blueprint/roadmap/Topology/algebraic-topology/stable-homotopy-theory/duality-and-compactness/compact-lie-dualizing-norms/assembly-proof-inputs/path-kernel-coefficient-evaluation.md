# Path-kernel evaluation of spectral coefficients

For D in Fun(S,Sp_U) and I_s(t)=Sigma-infinity-plus Map_S(s,t), there is a natural equivalence colim_(t in S)(D(t) smash I_s(t))≃D(s). On a path u:s→t the evaluation cocone uses D(u^(-1)):D(t)→D(s). The family I is covariant in s by inversion: gamma:s→s' sends a path u:s→t to u∘gamma^(-1):s'→t; its t-transport is postcomposition. With these conventions I is Delta!S, the sphere left Kan extended along Delta:S→S×S, and the equivalence is natural in s and D.

## Proof sketch

Expand the smash with Sigma-infinity-plus of a path space as its space-indexed colimit. Fubini identifies the total colimit with the colimit over the infinity-groupoid of pairs (t,u:s→t), namely S_{s/}, of D(t). This groupoid is contractible: id_s is initial and, since every morphism is invertible, also final up to equivalence. Transport along u^(-1) gives the coherent cocone and identifies its colimit with D(s). For gamma:s→s', reindexing u as u gamma^(-1) changes the evaluation by D(gamma), proving covariance. The comma groupoid of Delta at (s,t) is equivalent to Map_S(s,t), identifying the same kernel with Delta!S. These are the unraveling of p!(D_S smash F)=D_S in NS I.4.1(iv).

## Depends on

- [Point-induced spectral local systems](point-induced-spectral-local-system.md)
- [Spectra parametrized by a space](../../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectra.md)
- [The smash product of spectra](../../../smash-product-of-spectra.md)
- [Pushforward of a parametrized spectrum](../../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectrum-pushforward.md)

## Proof depends on

- [Pointwise left Kan extension](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-left-kan-extension.md)
- [Higher Yoneda evaluation for arbitrary presheaves](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-evaluation.md)
- [Representables generate presheaves under small colimits](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/presheaves-generated-by-representables.md)
- [Colimits in functor infinity-categories are pointwise](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Expansion

1. Identify the comma groupoid of the diagonal at $(s,t)$ with the
   path space from $s$ to $t$ and specify the two transport maps.
2. Replace the smash with the suspended path space by its indexed
   colimit, and compute the total colimit over the contractible undergroupoid.
3. Check that reindexing in $s$ transports the inverse-path evaluation
   cocone by $D(\gamma)$, naturally in the coefficient $D$.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(iv), Delta!S family and coefficient evaluation, author p. 29.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Theorem 5.1.5.6; Lemma 5.1.5.2, representable/category-of-elements evaluation, pp. 321–324.
