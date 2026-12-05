# The hyperbolic criterion for bordism invariance

For a group-like additive functor $F\colon\mathrm{Cat}^{\mathrm p}_\infty\to\mathcal E$, the following conditions are equivalent:

1. It is bordism invariant.
2. It inverts the cylinder $(\mathcal C,Q)\to Q_1(\mathcal C,Q)$ for every Poincaré $(\mathcal C,Q)$.
3. It vanishes on every metabolic Poincaré category.
4. It vanishes on every $\operatorname{Met}(\mathcal C,Q)$.
5. It vanishes on every $\operatorname{Hyp}(\mathcal C)$ for small stable $\mathcal C$.

## Proof sketch

The cylinders are bordism equivalences, and inverting them kills the metabolic term by the split $Q_1$-diamond. Metabolic categories are bordism equivalent to zero. The hyperbolic value $F(\operatorname{Hyp}(\mathcal C))$ is a retract of $F(\operatorname{Met}(\operatorname{Hyp}(\mathcal C)))$ via the double hyperbolic object. Conversely the norm homotopy of Proposition 3.1.8 identifies the maps of cobordant functors when hyperbolic values vanish.

## Depends on

- [Bordism equivalences and additive invariance](bordism-equivalence-and-invariance.md)

## Proof depends on

- [The split Poincaré diamond for Q1](../grothendieck-witt-delooping/poincare-q-one-split-diamond.md)
- [Isotropic decomposition for additive invariants](../grothendieck-witt-delooping/isotropic-additive-decomposition.md)
- [Metabolic and hyperbolic values of additive invariants](../grothendieck-witt-delooping/metabolic-hyperbolic-additive-invariant-equivalence.md)
- [The norm measures the difference of cobordant functors](cobordism-difference-of-poincare-functors.md)

## Expansion

1. Use the cylinder and split diamond for vanishing on metabolic Q-objects. Use the retract of the double hyperbolic term, and use the norm homotopy of Proposition 3.1.8 to show that vanishing on hyperbolics identifies maps of cobordant functors.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Lemma 3.5.6 with proof, p. 87.
