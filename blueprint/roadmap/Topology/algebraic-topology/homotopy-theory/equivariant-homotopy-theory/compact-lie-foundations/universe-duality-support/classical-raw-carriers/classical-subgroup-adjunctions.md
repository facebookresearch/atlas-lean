# The actual classical subgroup adjunctions

With the specified common indexing set and actual spectrification, Ind is left adjoint and Coind right adjoint to subgroup restriction. Their canonical units/counits are induced-space evaluation at [e,x], action [g,y]↦gy, and function-spectrum evaluation at e. These are the exact adjunctions required by F10's canonical b.

## Proof sketch

On prespectra use the balanced-space mapping bijection and the coordinate-compatible function-space bijection; their formulas commute with every structure map. Combine the left bijection with L_G⊣ell and the full strict inclusion. The right object is strict by R11, so its bijection restricts directly. The derived exact/Quillen claims remain H01/H06 and are not asserted by this mapping-set construction.

## Depends on

- [The classical strict-spectrum forgetful functor](classical-strict-forgetful-functor.md)
- [Chosen classical spectrification data](classical-spectrification-data.md)
- [Classical subgroup restriction on a common indexing set](classical-subgroup-index-restriction.md)
- [Classical subgroup induction before and after spectrification](classical-subgroup-induction-spectrum.md)
- [Classical subgroup coinduction with its coordinate action](classical-subgroup-coinduction-spectrum.md)
- [The induced-space mapping adjunction](../homogeneous-space-maps/induced-space-map-adjunction.md)
- [adjunction](../../../../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)

## Sources

- L. G. Lewis Jr., J. P. May and M. Steinberger, with J. E. McClure, Equivariant Stable Homotopy Theory, LNM1213, Springer1986 — [checked source](https://www.math.uchicago.edu/~may/BOOKS/equi.pdf), II Proposition4.3 and the actual canonical action/coaction maps.

## Expansion

- Actual classical strict spectrification: Construct L left adjoint to forgetting strictness; Prove the inclusion/intersection hypotheses under which L preserves the maps used in the source; Link actual scalar suspension and cofiber constructors before strict universe prolongation.
- Stable induction, sphere and scalar comparisons: Construct spectrum induction/coinduction/restriction with the intended universes; Prove induction commutes with the selected suspension spectrum and scalar representation-sphere operations; Pass natural based homotopies through the actual model to equality in its stable category; Use the true induction shearing formula; coinduction projection is a consequence of Wirthmuller and is not a point-set input; Use the canonical subgroup induction and function-spectrum adjunction units/counits, not arbitrary twisted adjunctions; Construct the chosen Atiyah coevaluation and evaluation, their adjoint q_at, the canonical closed-adjunction γ and shearing χ; b_geo=χ^{-1}q_at^{-1}γ^{-1} must be the same comparison used by τ and ξ; Verify FHM Lemma6.1 identifies τ_0 with the dual orbit-collapse/desuspended t and formal ξ_0 with the dual subgroup-unit/desuspended u_W using the same sphere identifications.
