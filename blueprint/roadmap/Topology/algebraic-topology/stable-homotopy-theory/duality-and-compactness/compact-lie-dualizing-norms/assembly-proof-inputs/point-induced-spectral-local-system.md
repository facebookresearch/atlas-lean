# Point-induced spectral local systems

For a U-small Kan complex S, a point s:*→S and W in Sp_U, let s!W be left Kan extension of W along s. At t in S it is (s!W)(t) ≃ Sigma-infinity-plus Map_S(s,t) smash W. For every X in C_S there is a natural equivalence of mapping spectra Map_C_S(s!W,X) ≃ Map_Sp_U(W,X(s)). The functor s!:Sp_U→C_S is left adjoint to evaluation s*.

## Proof sketch

The comma infinity-groupoid (s/t) is the path space Map_S(s,t). Pointwise left Kan extension is the colimit of the constant W over that space, which is Sigma-infinity-plus Map_S(s,t) smash W. The Kan adjunction gives mapping-space adjunctions after every stable shift of W and therefore the displayed mapping-spectrum equivalence. This is the s!⊣s* adjunction used in NS I.4.1(i), not an action of the underlying discrete path set.

## Depends on

- [Spectra parametrized by a space](../../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectra.md)
- [Suspension spectra](../../../suspension-spectra.md)
- [The smash product of spectra](../../../smash-product-of-spectra.md)
- [The mapping spectrum of a stable ∞-category](../../../../../../CategoryTheory/higher-categories/stable-infinity-categories/mapping-spectrum.md)

## Proof depends on

- [Pointwise left Kan extension](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-left-kan-extension.md)
- [Colimits in functor infinity-categories are pointwise](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)
- [Higher Yoneda evaluation for arbitrary presheaves](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-evaluation.md)

## Expansion

1. Identify the comma groupoid of the point at $t$ with the path space
   $\operatorname{Map}_S(s,t)$, including its transport in $t$.
2. Identify the Kan colimit of the constant spectrum with its tensor by
   the pointed suspension of that path space in the chosen spectrum model.
3. Lift the mapping-space adjunction through all shifts to the mapping-spectrum
   adjunction and check its compatibility with evaluation at $s$.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(i) and proof, author pp. 27–28; point-family Delta!S in proof of (iv), p. 29.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Pointwise Kan-extension formula, §4.3.2, and Theorem 5.1.5.6 with Lemmas 5.1.5.2–5, pp. 321–324.
