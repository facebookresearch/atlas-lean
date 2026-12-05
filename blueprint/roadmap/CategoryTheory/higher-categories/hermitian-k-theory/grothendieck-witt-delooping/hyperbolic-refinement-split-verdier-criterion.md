# Split Verdier criteria for hyperbolic refinements

For exact $g:C→D$ and Poincaré Q on C, its right-adjoint hyperbolic refinement g^hyp:(C, Q)→Hyp(D) is a split Poincaré–Verdier projection exactly when g is a split raw Verdier projection and Q vanishes on the objects l(d) and $D_Q(r(d))$, where l, r are its left and right adjoints. Dually, for Φ on D, $g_hyp:Hyp(C)→(D, Φ)$ is a split inclusion exactly when g is a split Verdier inclusion and Φ vanishes on the images of g and $D_Φg$.

## Proof sketch

The refined projection has underlying (g, g^opD_Q). Its left adjoint is (d, d′)↦$l(d)⊕D_Q(r(d′))$. Full faithfulness is the orthogonality of the two summands, computed by adjunction and the bilinear form. The fibre of the structure comparison is $Q(l(d))⊕Q(D_Q(r(d′)))$, so the split Poincaré criterion gives exactly the stated vanishing. Apply the dual construction to the inclusion.

## Depends on

- [The two-sided hyperbolic adjunction](hyperbolic-forgetful-two-sided-adjunction.md)
- [The split Poincaré–Verdier criterion](../poincare-verdier-sequences/split-poincare-verdier-criterion.md)
- [The duality represented by a nondegenerate bilinear functor](../duality-and-forms/represented-bilinear-duality.md)

## Expansion

1. Construct the actual coherent infinity-category, mapping-spectrum, finite-diagram and realization constructions used by this source result; retain every inherited model and exactness prerequisite.
2. Expand the cited proof route at its full stated domain. Include the Poincaré/enriched/spectral comparison.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Lemma1.5.1 with proof, pp.27–28.
