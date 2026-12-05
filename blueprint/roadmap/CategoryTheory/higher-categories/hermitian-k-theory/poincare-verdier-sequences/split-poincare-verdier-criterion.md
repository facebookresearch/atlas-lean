# The split Poincaré–Verdier criterion

A Poincaré functor (f,η):(C,Q)→(D,Φ) is a split Poincaré–Verdier inclusion exactly when f is fully faithful, has a right adjoint, and η:Q→f^*Φ is an equivalence. A Poincaré functor (p,ϑ):(D,Φ)→(E,Ψ) is a split projection exactly when p has a fully faithful left adjoint g and the adjunction-unit composite g^*Φ→g^*p^*Ψ≃Ψ is an equivalence. The opposite dualities supply the other underlying adjoints.

## Proof sketch

Conjugation by the perfect dualities exchanges a left adjoint with a right adjoint. Apply the fibre/cofibre criterion. For a fully faithful left adjoint to p, restriction along g computes p_!Φ; for an inclusion with a right adjoint, the restricted structure computes the kernel structure. This retains the direction of the hermitian refinement: it does not claim that every opposite adjoint is Poincaré.

## Depends on

- [Restriction and Kan extension characterize Poincaré–Verdier sequences](poincare-verdier-structure-criterion.md)
- [Duality-preserving hermitian functors](../duality-and-forms/duality-preserving-hermitian-functor.md)

## Expansion

1. Conjugate each underlying adjoint by the perfect dualities.
2. Calculate its comparison of forms and the full-faithfulness unit or counit.
3. Apply the fibre/cofibre criteria to the split sequences.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1. — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Observation 1.2.1, Proposition 1.2.2 and Corollary 1.2.3, pp. 19–20.
