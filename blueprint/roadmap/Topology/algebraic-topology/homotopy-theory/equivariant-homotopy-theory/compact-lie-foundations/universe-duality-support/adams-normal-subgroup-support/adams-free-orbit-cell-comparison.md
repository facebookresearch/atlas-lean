# The Adams transfer comparison on a free orbit cell

For D=Σ_G^∞(G/H)_+ with H∩N=e, the J-adjoint of τ_D in D09 is an equivalence. Put K=HN/N≅H and let L_K=T_{eK}(J/K), identified with the N-trivial tangent of G/HN. After the actual Wirthmuller and quotient identifications, this J-map factors as Σ_J^∞(J/K)_+→^{ψ}F_K[J,S^{L_K}]→^{F_K[J,η]}F_K[J,i_H^*i_{H!}S^{L_K}], where i_H:res_HU^N→res_HU and η is its adjunction unit, viewed as a K-map through H≅K. Both ψ and F_K[J,η] are equivalences under the recorded model/family inputs; the final map is not asserted to be the identity.

## Proof sketch

D06 identifies τ on the orbit with Ind_{HN}^G of the HN/H pretransfer, with tangent A from D06c (LMS7.6). Wirthmuller H≤HN and S11 identify its adjoint with the coaction unit. The actual diagram on printed p.102 uses Wirthmuller HN≤G and K≤J, the quotient-orbit identification D06b, and the tangent L_K to express the J-adjoint as ψ followed by F_K[J,η]. Here ψ is the canonical Wirthmuller equivalence of LMS Definition6.8 for K≤J. D07d, including H07, gives res_HU^N≅res_HU because H∩N=e. U09/LMS Corollary1.8 makes the unit η:S^{L_K}→i_H^*i_{H!}S^{L_K} a K-equivalence; D07b is the corresponding admissible-universe mapping comparison. The actual derived coinduction in H06 preserves that equivalence. This final universe-unit factor is essential even after all three Wirthmuller comparisons. Exactness/coproducts and F06 extend from free orbit cells once the full model is admitted. The existing Wirthmuller theorem, restricted-completeness and full Adams statement remain held and unchanged.

## Depends on

- [The Adams transfer map before taking fixed points](adams-free-spectrum-transfer-map.md)
- [The free-orbit subgroup inside the Adams semidirect product](adams-free-orbit-subgroup-embedding.md)
- [The quotient of a normal-free orbit](normal-free-orbit-quotient.md)
- [The tangent of the normal-free homogeneous orbit](normal-free-orbit-tangent-identification.md)

## Proof depends on

- [compact lie wirthmuller isomorphism](../../../equivariant-duality/compact-lie-wirthmuller-isomorphism.md)
- [The slice-collapse and orbit-collapse composite](../homogeneous-space-maps/orbit-unit-collapse-transfer-composite.md)
- [Extending an isomorphism from a localizing generating set](../../../../../../../CategoryTheory/monoidal-categories/duality-and-adjoints/fhm-comparison-support/exact-natural-transformation-isomorphism-locus.md)
- [The admissible family of the N-fixed universe](normal-free-admissible-universe-family.md)
- [Mapping comparison on the admissible universe family](family-classical-universe-change-mapping-comparison.md)
- [Coherent independence of the classical universe isometry](../classical-index-maps/coherent-classical-universe-isometry-independence.md)

## Sources

- L. G. Lewis Jr., J. P. May and M. Steinberger, with J. E. McClure, Equivariant Stable Homotopy Theory, Lecture Notes in Mathematics 1213, Springer, 1986 — [checked source](https://www.math.uchicago.edu/~may/BOOKS/equi.pdf), II Lemma7.6 and complete proof of Theorem7.1, printed pp.100–102, final diagram/factorization and unit argument on p.102; Corollary1.8 p.62.
- J. P. May, The Wirthmuller isomorphism revisited, Theory and Applications of Categories 11, no. 5 (2003), 132–142 — [checked source](https://tac.mta.ca/tac/volumes/11/5/11-05.pdf), §2 pp.135–136, full normal-subgroup shift and change-of-universe order.

## Expansion

- The genuine compact-Lie stable-model and triangulated realization: Actual compact-Lie stable model construction with the specified universe-dependent weak equivalences; Classical/orthogonal recognition and Quillen comparison under their true source hypotheses; Invertibility of indexed representation suspensions; Correct compact orbit detectors and their localizing generation; distinguish orthogonal point-set generators from homotopy-category generators; Exact tensor-compatible triangulated structure and justified coproduct preservation; Fix the standard indexed representation-sphere evaluation/coevaluation and actual suspension-compatibility maps used by the canonical b and double-V reduction.
- Stable induction, sphere and scalar comparisons: Construct spectrum induction/coinduction/restriction with the intended universes; Prove induction commutes with the selected suspension spectrum and scalar representation-sphere operations; Pass natural based homotopies through the actual model to equality in its stable category; Use the true induction shearing formula; coinduction projection is a consequence of Wirthmuller and is not a point-set input; Use the canonical subgroup induction and function-spectrum adjunction units/counits, not arbitrary twisted adjunctions; Construct the chosen Atiyah coevaluation and evaluation, their adjoint q_at, the canonical closed-adjunction γ and shearing χ; b_geo=χ^{-1}q_at^{-1}γ^{-1} must be the same comparison used by τ and ξ; Verify FHM Lemma6.1 identifies τ_0 with the dual orbit-collapse/desuspended t and formal ξ_0 with the dual subgroup-unit/desuspended u_W using the same sphere identifications.
- Completeness after closed-subgroup restriction: For compact Lie closed H≤G, prove that every finite H-representation occurs in a finite restriction of a G-representation; Use that theorem to prove that res_HU is H-complete for complete G-universe U; For H∩N=e apply it to the embedded H≤G/N and the actual quotient universe U^N; Apply the same closed-subgroup restricted-completeness input to (Γ,Π,U') before identifying F(U', (U')^Π) with F_Γ(Π), and to H≅K for the final η unit.
- Full compact-Lie Wirthmuller proof for the Adams orbit-cell inputs: Close F10–F12 and apply the exact partial-counit inverse criterion; Prove F09/F09b and hence coinduction coproduct preservation; Apply the compact-generator criterion without blanket dualizability; Use the result for H≤HN, HN≤G and HN/N≤G/N in the Adams cell diagram; For Adams's final diagram use ψ then F_K[J,η] with η:S^L→i_H^*i_{H!}S^L; establish η through H07/D07d and Corollary1.8/U09, not by declaring the adjoint an identity.
