# Compactness of a restricted orbit generator

For closed H,J≤G with G compact Lie, res_H Σ_G^∞(G/J)_+ is compact in the classical stable H-category indexed on res_HU.

## Proof sketch

Illman Corollary7.2 gives a G-CW structure via Theorem7.1, whose proof first constructs a good triangulation of the smooth orbit space from Verona, lifts its barycentric subdivision by Theorems4.1/5.5, and then uses Proposition6.1. For the compact smooth H-space G/J, compactness of its orbit space and I08 make the weak triangulation finite; I05 then gives finite based H-CW type. Its suspension spectrum is compact by finite-cell induction. The exact restricted-universe/suspension comparison is H06, the stable compactness input H04, and the remaining actual orbit-triangulation/slice/covering proof support is H05. F05 then yields coproduct preservation of coinduction, without importing it into this proof.

## Depends on

- [Compact orbit detectors and localizing generators](compact-equivariant-orbit-generators.md)
- [compact lie g cw complex](../../normal-isotropy-homotopy-support/compact-lie-g-cw-complex.md)
- [point set compact lie suspension spectrum](../../geometric-fixed-point-support/normal-thom-diagrams/point-set-compact-lie-suspension-spectrum.md)

## Proof depends on

- [Finite equivariant triangulations give finite G-CW spaces](../compact-orbit-cw-support/finite-equivariant-triangulation-cw-structure.md)
- [Compact subsets of a weak simplicial realization have finite support](../compact-orbit-cw-support/compact-subset-weak-simplicial-finite-support.md)

## Sources

- J. P. May, The Wirthmuller isomorphism revisited, Theory and Applications of Categories 11, no. 5 (2003), 132–142 — [checked source](https://tac.mta.ca/tac/volumes/11/5/11-05.pdf), §1 p.134, compactness under f* paragraph.
- M. A. Mandell and J. P. May, Equivariant orthogonal spectra and S-modules, Memoirs of the American Mathematical Society 159, no.755 (2002) — [checked source](https://www.math.uchicago.edu/~may/BOOKS/MM.pdf), V§2 p.72; VI Theorems1.2–1.3 pp.84–85, finite H-CW triangulation dependency.
- S. Illman, The Equivariant Triangulation Theorem for Actions of Compact Lie Groups, Mathematische Annalen262 (1983),487–501 — [checked source](https://gdz.sub.uni-goettingen.de/mets/PPN235181684_0262.xml), Theorem7.1/Corollary7.2 p.500; Theorems4.1/5.5 pp.493–498; Proposition6.1 p.498; source-proof history pp.488–489.

## Expansion

- The genuine compact-Lie stable-model and triangulated realization: Actual compact-Lie stable model construction with the specified universe-dependent weak equivalences; Classical/orthogonal recognition and Quillen comparison under their true source hypotheses; Invertibility of indexed representation suspensions; Correct compact orbit detectors and their localizing generation; distinguish orthogonal point-set generators from homotopy-category generators; Exact tensor-compatible triangulated structure and justified coproduct preservation; Fix the standard indexed representation-sphere evaluation/coevaluation and actual suspension-compatibility maps used by the canonical b and double-V reduction.
- Finite H-CW triangulation of restricted compact smooth orbits: Use actual Illman Theorem7.1/Corollary7.2 p.500, Theorems4.1/5.5 and Proposition6.1; the primary article is now read; Close the generalized isovariant Covering Homotopy Theorem quoted from Bredon II.7.3 on p.490, retaining the condition that every open subset of the source orbit space is paracompact; Close the compact-group slice theorem for completely regular G-spaces (Bredon II.4/II.5 as cited on p.490); the smooth subgroup slice of S06 is a different input; Read/verify Verona, Triangulation of stratified fibre bundles, Manuscripta Math.30 (1980),425–445, Theorem3.1/Corollaries3.7–3.8, and the orbit prestratification input it uses; these source locators are cited by Illman, not falsely claimed to have been read here; Lift a good orbit triangulation using Theorem4.1/5.5 before applying the now explicit finite-CW and compact-finite-support helpers I05/I08.
- Stable induction, sphere and scalar comparisons: Construct spectrum induction/coinduction/restriction with the intended universes; Prove induction commutes with the selected suspension spectrum and scalar representation-sphere operations; Pass natural based homotopies through the actual model to equality in its stable category; Use the true induction shearing formula; coinduction projection is a consequence of Wirthmuller and is not a point-set input; Use the canonical subgroup induction and function-spectrum adjunction units/counits, not arbitrary twisted adjunctions; Construct the chosen Atiyah coevaluation and evaluation, their adjoint q_at, the canonical closed-adjunction γ and shearing χ; b_geo=χ^{-1}q_at^{-1}γ^{-1} must be the same comparison used by τ and ξ; Verify FHM Lemma6.1 identifies τ_0 with the dual orbit-collapse/desuspended t and formal ξ_0 with the dual subgroup-unit/desuspended u_W using the same sphere identifications.
