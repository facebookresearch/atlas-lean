# Representing family cells in the smaller universe

Every F(U,U₀)-CW classical spectrum E in U has a U₀-indexed F(U,U₀)-CW representation E₀ with an equivalence i_!E₀→E and corresponding cells. It is unique up to equivalence.

## Proof sketch

Build a representing closed sequential cell filtration. The induction starts at zero; at each successor lift the attaching map from a wedge of orbit spheres using D07b, form the cofiber in U₀, and use prolongation's sphere/cofiber compatibility. Sequential closed colimits produce E₀. D07b gives uniqueness of the representation up to equivalence. The genuine classical CW/cofiber/colimit inputs are H01/H04/H06, which the point-set universe formula does not supply.

## Depends on

- [The admissible family of a universe inclusion](admissible-universe-change-family.md)
- [Spectrifying classical universe prolongation](../classical-index-maps/strict-spectrum-universe-prolongation.md)

## Proof depends on

- [Mapping comparison on the admissible universe family](family-classical-universe-change-mapping-comparison.md)

## Sources

- L. G. Lewis Jr., J. P. May and M. Steinberger, with J. E. McClure, Equivariant Stable Homotopy Theory, Lecture Notes in Mathematics 1213, Springer, 1986 — [checked source](https://www.math.uchicago.edu/~may/BOOKS/equi.pdf), II Theorem2.6(ii) and complete cell-induction proof, pp.64–65.

## Expansion

- Actual classical strict spectrification: Construct L left adjoint to forgetting strictness; Prove the inclusion/intersection hypotheses under which L preserves the maps used in the source; Link actual scalar suspension and cofiber constructors before strict universe prolongation.
- The genuine compact-Lie stable-model and triangulated realization: Actual compact-Lie stable model construction with the specified universe-dependent weak equivalences; Classical/orthogonal recognition and Quillen comparison under their true source hypotheses; Invertibility of indexed representation suspensions; Correct compact orbit detectors and their localizing generation; distinguish orthogonal point-set generators from homotopy-category generators; Exact tensor-compatible triangulated structure and justified coproduct preservation; Fix the standard indexed representation-sphere evaluation/coevaluation and actual suspension-compatibility maps used by the canonical b and double-V reduction.
- Stable induction, sphere and scalar comparisons: Construct spectrum induction/coinduction/restriction with the intended universes; Prove induction commutes with the selected suspension spectrum and scalar representation-sphere operations; Pass natural based homotopies through the actual model to equality in its stable category; Use the true induction shearing formula; coinduction projection is a consequence of Wirthmuller and is not a point-set input; Use the canonical subgroup induction and function-spectrum adjunction units/counits, not arbitrary twisted adjunctions; Construct the chosen Atiyah coevaluation and evaluation, their adjoint q_at, the canonical closed-adjunction γ and shearing χ; b_geo=χ^{-1}q_at^{-1}γ^{-1} must be the same comparison used by τ and ξ; Verify FHM Lemma6.1 identifies τ_0 with the dual orbit-collapse/desuspended t and formal ξ_0 with the dual subgroup-unit/desuspended u_W using the same sphere identifications.
