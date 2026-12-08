# Borel completion of finite-family circle spectra

Let $\mathcal F$ be the family of all finite subgroups of $\mathbb T$.
The underlying Borel functor
$U_{\mathbb T}:\mathbb T\mathrm{Sp}_{\mathcal F}\to\operatorname{Fun}(B\mathbb T,\mathrm{Sp})$
has a fully faithful right adjoint
$\beta_{\mathbb T}$. For each $n\geq 1$, after forgetting residual actions,
$(\beta_{\mathbb T}Y)^{C_n}\simeq (Y|_{C_n})^{hC_n}$ as spectra.

## Proof sketch

Use the finite-family extension of Theorem II.2.7: on fibrant
representatives the Borel completion is modeled by mapping out of a free
contractible $\mathbb T$-space. Restricting this space to $C_n$ gives a free
contractible $C_n$-space; at the level of spectra its categorical fixed
points compute the homotopy fixed points of the restricted action. The unit
is an underlying Borel equivalence and completion gives the fully faithful
right adjoint.

## Depends on

- [Finite-family genuine circle spectra](finite-family-genuine-circle-spectra.md)
- [Homotopy fixed points of a spectrum with group action](../../../stable-structure/homotopy-groups-and-t-structures/homotopy-fixed-points-of-spectrum.md)
- [Adjunction of infinity-categories](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)

## Proof depends on

- [Borel completion and its fixed-point comparison](../../../../homotopy-theory/equivariant-homotopy-theory/fixed-points-and-burnside-rings/geometric-and-categorical-fixed-points/borel-completion-fixed-point-comparison.md)

## Expansion

Construct the continuous-circle Borel model and its unit,
and verify the derived fixed-point comparison as spectra at every finite
subgroup. This comparison is stated after forgetting the quotient action;
a refinement over $B(\mathbb T/C_n)$ requires a separate action comparison.

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published text](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), Theorem II.2.7 and proof, pp. 250–251; Definition II.2.15(ii) and the finite-family extension immediately following it, p. 256.
