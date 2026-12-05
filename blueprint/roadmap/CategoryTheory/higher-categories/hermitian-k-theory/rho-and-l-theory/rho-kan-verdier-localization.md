# Rho form spaces satisfy Verdier localization

For a Poincaré–Verdier sequence $(\mathcal C,Q)\to(\mathcal D,\Phi)\to(\mathcal E,\Psi)$, the simplicial-space map $\operatorname{Pn}\rho(\mathcal D,\Phi)\to\operatorname{Pn}\rho(\mathcal E,\Psi)$ is a Kan fibration with fibre $\operatorname{Pn}\rho(\mathcal C,Q)$. Its realization is a fibre sequence. The functor $(\mathcal C,Q)\mapsto|\operatorname{Pn}\rho(\mathcal C,Q)|$ is Verdier-localising, bordism invariant and preserves filtered colimits.

## Proof sketch

Use the relative Poincaré horn filler. Cotensors and Pn preserve limits, identifying the fibre. Realization of the full simplicial Kan-fibration sequence preserves its fibre. The simplex-and-boundary description identifies its groups with the shifted $L_{0}$ cobordism groups, hence gives bordism invariance. Finite diagrams and Pn give filtered continuity.

## Depends on

- [Poincaré surgery fills rho horns](rho-horn-poincare-surgery.md)
- [The rho and ad constructions](rho-ad-construction.md)
- [Poincaré objects preserve limits](../poincare-category-constructions/poincare-objects-preserve-limits.md)
- [Poincaré objects preserve filtered colimits](../poincare-category-constructions/poincare-objects-preserve-filtered-colimits.md)

## Expansion

1. Use the relative surgery fillers to lift horns against the quotient, with the zero fibre computed by the kernel category. Apply the realization theorem for such a fibration, and check bordism invariance and filtered colimits from the finite face diagrams.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Theorem 4.4.2 with full proof, pp. 103–105.
