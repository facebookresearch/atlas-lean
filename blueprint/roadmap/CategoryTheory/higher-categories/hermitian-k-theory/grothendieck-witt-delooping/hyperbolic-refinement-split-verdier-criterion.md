# Split Verdier criteria for hyperbolic refinements

Let $g\colon\mathcal C\to\mathcal D$ be exact and let $(\mathcal C,Q)$ be Poincaré. The right-adjoint hyperbolic refinement $g^{\mathrm{hyp}}\colon(\mathcal C,Q)\to\operatorname{Hyp}(\mathcal D)$ is a split Poincaré–Verdier projection exactly when $g$ is a split raw Verdier projection and $Q$ vanishes on $l(d)$ and $D_Q(r(d))$ for all $d$, where $l,r$ are its left and right adjoints. Dually, for Poincaré $(\mathcal D,\Phi)$, $g_{\mathrm{hyp}}\colon\operatorname{Hyp}(\mathcal C)\to(\mathcal D,\Phi)$ is a split Poincaré–Verdier inclusion exactly when $g$ is a split Verdier inclusion and $\Phi$ vanishes on the images of $g$ and $D_\Phi g$.

## Proof sketch

The refined projection has underlying (g, g^opD_Q). Its left adjoint is (d, d′)↦$l(d)\oplus D_{Q}(r(d′))$. Full faithfulness is the orthogonality of the two summands, computed by adjunction and the bilinear form. The fibre of the structure comparison is $Q(l(d))\oplus Q(D_{Q}(r(d′)))$, so the split Poincaré criterion gives exactly the stated vanishing. Apply the dual construction to the inclusion.

## Depends on

- [The two-sided hyperbolic adjunction](hyperbolic-forgetful-two-sided-adjunction.md)
- [The split Poincaré–Verdier criterion](../poincare-verdier-sequences/split-poincare-verdier-criterion.md)
- [The duality represented by a nondegenerate bilinear functor](../duality-and-forms/represented-bilinear-duality.md)

## Expansion

1. Apply the adjoint form comparison to the raw left and right adjoints. Identify the two required vanishing conditions on the indicated images and dual images, and dualize to obtain the criterion for inclusions.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Lemma 1.5.1 with proof, pp. 27–28.
