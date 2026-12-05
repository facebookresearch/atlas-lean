# The metabolic cube sequence for rho

Let $(\mathcal C,Q)$ be Poincaré and $n\ge0$. On $\operatorname{Fun}(\mathcal P([n])^{\mathrm{op}},\mathcal C)$ give $f$ the total fibre of $Q[1]\circ f^{\mathrm{op}}$. The resulting Poincaré category is the iterated metabolic category $\operatorname{Met}^{(n+1)}(\mathcal C,Q[1])$. There is a Poincaré–Verdier sequence $\rho_n(\mathcal C,Q)\to(\operatorname{Fun}(\mathcal P([n])^{\mathrm{op}},\mathcal C),Q_{\mathrm{tf}})\to(\mathcal C,Q[1])$, with last map evaluation at $\varnothing$. The cube constructions and their décalage are compatible as simplicial Poincaré categories.

## Proof sketch

Iterate the arrow/metabolic construction in each cube direction. Evaluation at∅ is the iterated metabolic projection. Its kernel consists of cubes vanishing at∅; restriction to nonempty faces identifies the kernel quadratic functor with the cotensor limit Q. Commuting cubes with arrow diagrams identifies the décalage with the metabolic functor.

## Depends on

- [The rho and ad constructions](rho-ad-construction.md)
- [The arrow–metabolic Poincaré equivalence](../quadratic-proof-inputs/arrow-metabolic-poincare-equivalence.md)
- [The split metabolic Poincaré–Verdier sequence](../duality-and-forms/metabolic-split-poincare-verdier-sequence.md)
- [Restriction and Kan extension characterize Poincaré–Verdier sequences](../poincare-verdier-sequences/poincare-verdier-structure-criterion.md)

## Expansion

1. Identify the Boolean cube with a product of arrow indices and iterated total fibres with the iterated metabolic form. Compute the fibre of empty-set evaluation and the décalage using the added cube coordinate, checking face and degeneracy maps.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Lemma 3.6.13 with full proof, pp. 92–93.
