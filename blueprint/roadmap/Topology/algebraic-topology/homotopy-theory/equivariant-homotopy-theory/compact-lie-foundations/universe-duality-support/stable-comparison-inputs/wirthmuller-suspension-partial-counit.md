# The partial counit on a suspension spectrum

Use supplied stable models D_G(U) and D_H(res_HU), with U containing an indexed representation V in which G/H embeds and otherwise unrestricted. Instantiate F01 with the canonical subgroup adjunctions: the induction unit/counit are induced by the mapping bijection of S02, and the restriction/coinduction counit is evaluation at e with its canonical adjunct unit. Use restriction F, induction L_!, coinduction R, and the following fixed geometric b. Use the standard indexed representation-sphere dualities of the supplied model and res_HV=L_tan⊕W to set d=S^W∧S^{−res_HV}; the unit S^{L_tan}∧d→1_H is the specified sphere cancellation through this decomposition. Put E_orb=Σ_G^∞(G/H)_+, B=Σ_G^∞(G_+∧_H S^W), Z=S^{−V}∧B. Let q_at:Z→D_GE_orb be adjoint to the chosen Atiyah evaluation, γ:D_GE_orb→R1_H the canonical closed-adjunction isomorphism, and χ:L_!d→Z the fixed induction-shearing/sphere isomorphism. Choose b_geo=χ^{-1}q_at^{-1}γ^{-1}:R1_H→L_!d in F01/F02. For a based H-CW X, define ξ_X:F L_!(Σ_H^∞X∧d)→Σ_H^∞X by May Definition4.2: suspend by V, use these same shearing/cancellation identifications, apply Σ_H^∞u_{X∧S^W}:Σ_H^∞Ind_H^G(X∧S^W)→Σ_H^∞(X∧S^V), and invert V-suspension.

## Construction

The chosen Atiyah coevaluation is t:S^V→Th(ν) followed by the Thom diagonal Th(ν)→(G/H)_+∧Th(ν). The chosen evaluation Th(ν)∧(G/H)_+→S^V is the Pontryagin–Thom map for (s,id)Δ:G/H→ν×G/H, whose normal bundle is (G/H)×V, followed by projection collapsing the orbit. These are the actual maps of LMS III5.1; their triangle identities make q_at invertible. S04 identifies Th(ν) with G_+∧_H S^W. χ first uses the specified sphere interchange in d and then induction shearing to move S^{−V} out; all inverse-sphere evaluations are the same standard indexed-V duality used by the geometric ξ. The canonical γ is independent of Wirthmuller, by the closed restriction/induction adjunction. Thus b_geo is determined by the chosen dual pair, not an arbitrary automorphism of R1_H. FHM Lemma6.1 identifies its τ_0 with the dual of the orbit-collapse counit, hence the desuspended t, and its formal ξ_0 with the dual of the subgroup unit ζ, hence the desuspended u_{S^W} of May Construction4.1. This is the collapse/evaluation compatibility required by the subsequent equations. The actual stable duality/model and scalar comparisons remain H04/H06; the complete-only old frontier is an anchor, not a proof that every supplied incomplete-universe model exists.

## Depends on

- [The closed-monoidal Wirthmuller comparison data](../../../../../../../CategoryTheory/monoidal-categories/duality-and-adjoints/fhm-comparison-support/wirthmuller-context-data.md)
- [The canonical shifted-adjunction comparison map](../../../../../../../CategoryTheory/monoidal-categories/duality-and-adjoints/fhm-comparison-support/wirthmuller-adjunction-comparison-map.md)
- [Invertibility of the tangent sphere in the restricted universe](tangent-sphere-invertibility.md)
- [The induced-space mapping adjunction](../homogeneous-space-maps/induced-space-map-adjunction.md)
- [Chosen homogeneous embedding and compatible normal tube](../homogeneous-space-maps/homogeneous-embedding-normal-tube-data.md)
- [The homogeneous normal Thom space](../homogeneous-space-maps/homogeneous-normal-thom-comparison.md)
- [Pontryagin–Thom collapse of the chosen orbit tube](../homogeneous-space-maps/homogeneous-pontryagin-thom-collapse.md)
- [The slice collapse with an H-space coefficient](../homogeneous-space-maps/induced-subgroup-slice-collapse.md)
- [Shearing a G-space factor through induction](../homogeneous-space-maps/induced-space-shearing-homeomorphism.md)
- [point set compact lie suspension spectrum](../../geometric-fixed-point-support/normal-thom-diagrams/point-set-compact-lie-suspension-spectrum.md)
- [compact lie spectrum universe setting](../../../equivariant-duality/compact-lie-spectrum-universe-setting.md)
- [Classical subgroup restriction on a common indexing set](../classical-raw-carriers/classical-subgroup-index-restriction.md)
- [Classical subgroup induction before and after spectrification](../classical-raw-carriers/classical-subgroup-induction-spectrum.md)
- [Classical subgroup coinduction with its coordinate action](../classical-raw-carriers/classical-subgroup-coinduction-spectrum.md)
- [The actual classical subgroup adjunctions](../classical-raw-carriers/classical-subgroup-adjunctions.md)

## Proof depends on

- [equivariant atiyah duality](../../../equivariant-duality/equivariant-atiyah-duality.md)
- [equivariant atiyah duality for orbits](../../../equivariant-duality/equivariant-atiyah-duality-for-orbits.md)

## Sources

- J. P. May, The Wirthmuller isomorphism revisited, Theory and Applications of Categories 11, no. 5 (2003), 132–142 — [checked source](https://tac.mta.ca/tac/volumes/11/5/11-05.pdf), §1 p.134 formulas(1.1)–(1.2); §4 opening p.137/Construction4.1 pp.137–138; Definition4.2 p.138.
- H. Fausk, P. Hu and J. P. May, Isomorphisms between left and right adjoints, Theory and Applications of Categories 11, no. 4 (2003), 107–131, revised 21 May 2003 — [checked source](https://tac.mta.ca/tac/volumes/11/4/11-04.pdf), §6 formulas(6.2)–(6.3) p.120; Lemma6.1 and(6.8), pp.121–122.
- L. G. Lewis Jr., J. P. May and M. Steinberger, with J. E. McClure, Equivariant Stable Homotopy Theory, Lecture Notes in Mathematics 1213, Springer, 1986 — [checked source](https://www.math.uchicago.edu/~may/BOOKS/equi.pdf), III Theorem5.1 and Corollary5.2, actual coevaluation/evaluation and dual of the orbit-collapse counit.

## Expansion

- The genuine compact-Lie stable-model and triangulated realization: Actual compact-Lie stable model construction with the specified universe-dependent weak equivalences; Classical/orthogonal recognition and Quillen comparison under their true source hypotheses; Invertibility of indexed representation suspensions; Correct compact orbit detectors and their localizing generation; distinguish orthogonal point-set generators from homotopy-category generators; Exact tensor-compatible triangulated structure and justified coproduct preservation; Fix the standard indexed representation-sphere evaluation/coevaluation and actual suspension-compatibility maps used by the canonical b and double-V reduction.
- Stable induction, sphere and scalar comparisons: Construct spectrum induction/coinduction/restriction with the intended universes; Prove induction commutes with the selected suspension spectrum and scalar representation-sphere operations; Pass natural based homotopies through the actual model to equality in its stable category; Use the true induction shearing formula; coinduction projection is a consequence of Wirthmuller and is not a point-set input; Use the canonical subgroup induction and function-spectrum adjunction units/counits, not arbitrary twisted adjunctions; Construct the chosen Atiyah coevaluation and evaluation, their adjoint q_at, the canonical closed-adjunction γ and shearing χ; b_geo=χ^{-1}q_at^{-1}γ^{-1} must be the same comparison used by τ and ξ; Verify FHM Lemma6.1 identifies τ_0 with the dual orbit-collapse/desuspended t and formal ξ_0 with the dual subgroup-unit/desuspended u_W using the same sphere identifications.
