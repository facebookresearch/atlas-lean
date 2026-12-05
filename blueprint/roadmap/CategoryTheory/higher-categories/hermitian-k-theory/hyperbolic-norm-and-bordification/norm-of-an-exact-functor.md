# The Poincare norm of an exact functor

For Poincaré $(\mathcal C,Q)$ and $(\mathcal D,\Phi)$ and an arbitrary exact functor $f\colon\mathcal C\to\mathcal D$, its Poincaré norm $N_f$ is the composite of the right-adjoint hyperbolic refinement $(\mathcal C,Q)\to\operatorname{Hyp}(\mathcal D)$ with the hyperbolic counit $\operatorname{Hyp}(\mathcal D)\to(\mathcal D,\Phi)$. Its underlying functor is $f\oplus(D_\Phi\circ f^{\mathrm{op}}\circ D_Q^{\mathrm{op}})$ and the composite carries the form transformation given by the adjunctions.

## Construction

Refine $f$ by the right-hand hyperbolic adjunction and compose with the counit of the left-hand adjunction. Unfolding the two maps gives the direct sum with the dual conjugate and the cross-term hyperbolic form.

## Depends on

- [Poincare infinity-categories](../poincare-infinity-category.md)
- [The two-sided hyperbolic adjunction](../grothendieck-witt-delooping/hyperbolic-forgetful-two-sided-adjunction.md)
- [Hyperbolic and forgetful maps](../hyperbolic-forgetful-maps.md)

## Expansion

1. Compose the right-adjoint hyperbolic refinement with the left-adjoint counit. On the underlying functor compute the two summands, one the original functor and the other its dual conjugate, and retain the induced form transformation.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Construction 3.1.7, p. 70.
