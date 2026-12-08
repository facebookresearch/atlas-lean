# Poincaré surgery fills rho horns

For a Poincaré–Verdier projection $p\colon(\mathcal D,\Phi)\to(\mathcal E,\Psi)$ with kernel $(\mathcal C,Q)$, take a relative $n$-horn lifting problem for $\operatorname{Pn}\rho(p)$, $n\ge1$: a Poincaré horn in the source and a Poincaré simplex in the quotient restricting to its image. There is a filler in the source. Lift the hermitian data first, then repair nondegeneracy by surgery supported in the common kernel of the quotient and horn restrictions. This kernel is the metabolic category $\operatorname{Met}(\mathcal C,Q[1-n])$.

## Proof sketch

Express the reverse face poset as the cone on its boundary. Lift the underlying arrow and form using the compact boundary realization. The algebraic Thom comparison presents its defect as the target of a Poincaré arrow. The total-fibre cube calculation identifies the common kernel as metabolic. Surgery on its canonical Lagrangian kills that target and preserves the restriction to the horn and the image under $p$.

## Depends on

- [The rho and ad constructions](rho-ad-construction.md)
- [The metabolic cube sequence for rho](rho-metabolic-total-fibre-sequence.md)

## Proof depends on

- [Lifting compact hermitian data across a quotient](compact-hermitian-quotient-lift.md)
- [The algebraic Thom isomorphism](../duality-and-forms/algebraic-thom-isomorphism.md)
- [Isotropic objects and Lagrangians](../duality-and-forms/isotropic-and-lagrangian-object.md)
- [Relative surgery preserves a quotient and a horn](../surgery-segal-and-relative-lifting/relative-surgery-kernel-preservation.md)
- [Surgery data and Poincare Q1 objects](../algebraic-surgery-and-null-diagrams/surgery-to-poincare-q-one-equivalence.md)
- [Hermitian lifts across the full simplex boundary](../hermitian-localization-and-boundary-lifts/rho-hermitian-relative-boundary-lift.md)

## Expansion

1. Use compact lifting for the prescribed horn and quotient restrictions. Identify the common kernel by the total-fibre cube and find its metabolic Lagrangian; use surgery supported in this kernel to repair nondegeneracy without changing either restriction.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Proof of Theorem 4.4.2, pp. 103–105.
