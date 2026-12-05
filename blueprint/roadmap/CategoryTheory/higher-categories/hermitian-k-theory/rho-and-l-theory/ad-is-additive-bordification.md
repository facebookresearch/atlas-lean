# The spectral ad construction is bordification

On additive functors $F\colon\mathrm{Cat}^{\mathrm p}_\infty\to\mathrm{Sp}$, the operation $F\mapsto\operatorname{ad}F$ preserves additivity and colimits. Its vertex transformation $b_F\colon F\to\operatorname{ad}F$ is an equivalence if $F$ is bordism invariant, and $\operatorname{ad}(F_{\mathrm{hyp}})\simeq 0$ for every such $F$. Thus $b_F$ exhibits $\operatorname{ad}F$ as the reflection of $F$ into the bordism-invariant additive functors.

## Proof sketch

Finite face diagrams preserve split Poincaré–Verdier squares, and spectral colimits preserve finite exact limits, proving additivity. For bordism-invariant F, the middle cube term is metabolic and vanishes, so Fρ is constant. For $F_{\mathrm{hyp}}$ the metabolic cube décalage is split over zero after the metabolic/hyperbolic comparison; its realization vanishes. Apply the independently proved bordification recognition principle.

## Depends on

- [The rho and ad constructions](rho-ad-construction.md)

## Proof depends on

- [The metabolic cube sequence for rho](rho-metabolic-total-fibre-sequence.md)
- [Recognition of additive bordification](../hyperbolic-norm-and-bordification/additive-bordification-recognition.md)
- [Strongly finite diagrams preserve Poincaré–Verdier sequences](../hermitian-additivity/strongly-finite-diagrams-poincare-verdier.md)
- [Spectral colimits commute with finite exact limits](../stable-completions/spectral-colimits-finite-exactness.md)
- [Metabolic and hyperbolic values of additive invariants](../grothendieck-witt-delooping/metabolic-hyperbolic-additive-invariant-equivalence.md)
- [The hyperbolic criterion for bordism invariance](../hyperbolic-norm-and-bordification/bordism-invariance-hyperbolic-criterion.md)

## Expansion

1. Use strongly finite cotensor preservation for additivity. Apply a bordism-invariant functor to the vertex evaluations and use the contractible indexing shapes; on hyperbolic functors use the total-fibre metabolic cube and its décalage to show the realization vanishes. Apply bordification recognition to the resulting unit.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Proposition 3.6.12 and its proof, pp. 92–93.
