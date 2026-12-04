# The corrected geometric partial-counit triangle

For the canonical F10 choice b_geo and the corresponding ξ_X, with X a based H-CW space, L#(ξ_X)∘τ_{L#Σ_H^∞X}=id. Equivalently the specialization of FHM(6.14) commutes. Together with F11 this gives the inverse of the canonical ω on suspension orbit generators, conditional on the selected stable-model inputs.

## Proof sketch

Write E=Σ_H^∞X. First replace the spectrum argument E in the WHOLE FHM(6.14) diagram by Σ^V E, and also suspend the whole resulting diagram by V; these are two separate operations which clear its two negative-L factors. Use the supplied indexed-V suspension/desuspension equivalence and the same induction/restriction/suspension comparison maps as F10 to relate the required diagrams. The needed compatibility is checked by the source's explicit sphere routes, not assumed for an arbitrary ξ or b. Only after these reductions apply Σ_H^∞ to S13 with H-space X∧S^W. Its bottom composite corresponds to Σ^Vτ, and the suspended ξ for argument Σ^V E corresponds to (σ∧id)u_{X∧S^W}. Track the two source routes: (i) Σ_H^∞Σ^V Ind_H^G(X∧S^W)→Σ^V Ind_H^G(Σ^V X∧S^{−L}) internally expands S^W as S^V∧S^{−L}; (ii) Σ^V Ind_H^G(Σ^V X∧S^{−L})→Σ_H^∞Ind_H^G(Σ^V X∧S^W) leaves Σ^V X alone, uses π̄ to move the outer S^V inside, and contracts S^{−L}∧S^V to S^W. These routes use the fixed F10 inverse-sphere identifications and enter the upper-right diagram chase. S12 changes the two-L transposition into σ∧id, while the L/W interchange comes from applying S13 to X∧S^W. Their permutations cancel as on May p.141, proving FHM(6.14). F03 then gives the inverse. The geometric b choice is essential; arbitrary b=−id fails even for the trivial group.

## Depends on

- [The partial counit on a suspension spectrum](wirthmuller-suspension-partial-counit.md)
- [The canonical shifted-adjunction comparison map](../../../../../../../CategoryTheory/monoidal-categories/duality-and-adjoints/fhm-comparison-support/wirthmuller-adjunction-comparison-map.md)
- [The partial-counit criterion for the comparison inverse](../../../../../../../CategoryTheory/monoidal-categories/duality-and-adjoints/fhm-comparison-support/partial-counit-inverse-criterion.md)

## Proof depends on

- [Stable partial naturality of the geometric partial counit](wirthmuller-partial-counit-naturality.md)
- [The tangent-sign and transposition homotopy](../homogeneous-space-maps/tangent-sign-transposition-homotopy.md)
- [The subgroup unit and pretransfer compatibility homotopy](../homogeneous-space-maps/subgroup-unit-pretransfer-compatibility.md)

## Sources

- J. P. May, The Wirthmuller isomorphism revisited, Theory and Applications of Categories 11, no. 5 (2003), 132–142 — [checked source](https://tac.mta.ca/tac/volumes/11/5/11-05.pdf), proof of Theorem1.1, p.141, both V-reductions and the final two sphere-isomorphism routes; Lemma4.6 p.140; Remark4.7 p.141.
- H. Fausk, P. Hu and J. P. May, Isomorphisms between left and right adjoints, Theory and Applications of Categories 11, no. 4 (2003), 107–131, revised 21 May 2003 — [checked source](https://tac.mta.ca/tac/volumes/11/4/11-04.pdf), Proposition6.3/diagram(6.14), pp.122–123.

## Expansion

- The genuine compact-Lie stable-model and triangulated realization: Actual compact-Lie stable model construction with the specified universe-dependent weak equivalences; Classical/orthogonal recognition and Quillen comparison under their true source hypotheses; Invertibility of indexed representation suspensions; Correct compact orbit detectors and their localizing generation; distinguish orthogonal point-set generators from homotopy-category generators; Exact tensor-compatible triangulated structure and justified coproduct preservation; Fix the standard indexed representation-sphere evaluation/coevaluation and actual suspension-compatibility maps used by the canonical b and double-V reduction.
- Stable induction, sphere and scalar comparisons: Construct spectrum induction/coinduction/restriction with the intended universes; Prove induction commutes with the selected suspension spectrum and scalar representation-sphere operations; Pass natural based homotopies through the actual model to equality in its stable category; Use the true induction shearing formula; coinduction projection is a consequence of Wirthmuller and is not a point-set input; Use the canonical subgroup induction and function-spectrum adjunction units/counits, not arbitrary twisted adjunctions; Construct the chosen Atiyah coevaluation and evaluation, their adjoint q_at, the canonical closed-adjunction γ and shearing χ; b_geo=χ^{-1}q_at^{-1}γ^{-1} must be the same comparison used by τ and ξ; Verify FHM Lemma6.1 identifies τ_0 with the dual orbit-collapse/desuspended t and formal ξ_0 with the dual subgroup-unit/desuspended u_W using the same sphere identifications.
