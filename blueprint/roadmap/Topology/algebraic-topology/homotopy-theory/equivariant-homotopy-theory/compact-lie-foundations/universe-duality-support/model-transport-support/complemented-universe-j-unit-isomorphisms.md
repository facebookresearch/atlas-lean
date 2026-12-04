# The J-unit isomorphisms for complemented universes

Let U'=U⊕C with C=U^⊥, and E an L_U-spectrum in MM's equivariant model. The unit maps i_!JE←Ji_!JE→Ji_!E are isomorphisms. Label the two old-U copies as U_1 (the old unit) and U_2 (the E input), and the new unit as U'_0. Their isometry-space presentations are A_1=I(U_1⊕U_2⊕C,U')/I(U_1,U_1), A_2=I(U'_0⊕U_1⊕U_2⊕C,U')/(I(U'_0,U'_0)×I(U_1,U_1)), and A_3=I(U'_0⊕U_2⊕C,U')/I(U'_0,U'_0). In each presentation the surviving right L_U(1)-action and base map to I(U,U') use U_2: second input of A_1, third of A_2, second of A_3.

## Proof sketch

The underlying right-module/space-over-isometries presentation of JE is L(2)/L(1)⋉_{L(1)}E with λ given by restriction to its second input. Using M03 and the iterated half-smash formula, i_!JE, Ji_!JE and Ji_!E are A_1⋉_{L_U(1)}E, A_2⋉_{L_U(1)}E and A_3⋉_{L_U(1)}E. All base maps restrict the isometry to the unchanged E-input U_2, and the right unary action is precomposition on that input only. A_2→A_1 drops the first U'_0 (the new J-unit); A_2→A_3 drops U_1 (the old J-unit). Both restrictions preserve the base map to I(U,U') and the right action. M04 proves these restriction maps are homeomorphisms; the induced twisted half-smash maps are therefore isomorphisms in the supplied model. The first is λ_{i_!JE}, the second J i_!(λ_E), as in the complete proof on MM p.97. H02/H10 and the ordinary λ supplier remain required; no generic actual equivariant J-carrier is inferred.

## Depends on

- [representation g universe](../../point-set-universe-models/representation-g-universe.md)
- [Spectrifying classical universe prolongation](../classical-index-maps/strict-spectrum-universe-prolongation.md)
- [canonical l spectrum unit map](../../../../../stable-homotopy-theory/spectrum-models-and-adjunctions/ekmm-topological-module-model/carrier-foundations/operadic-smash-and-function-spectra/canonical-l-spectrum-unit-map.md)

## Proof depends on

- [Balanced isometry composition across universes](arbitrary-universe-balanced-isometry-composition.md)
- [Restriction on a balanced universe-isometry orbit](arbitrary-universe-isometry-orbit-restriction.md)

## Sources

- M. A. Mandell and J. P. May, Equivariant orthogonal spectra and S-modules, Memoirs of the American Mathematical Society 159, no.755 (2002) — [checked source](https://www.math.uchicago.edu/~may/BOOKS/MM.pdf), VI Lemma2.4 p.88 and complete proof VI§6 pp.96–97, all A_i right actions, base restrictions and the two dropped unit inputs.

## Expansion

- Parameterized twisted half-smash and its invariance: Construct ψ⋉E over ψ:Y→I(U,U') with its parameterized complement-sphere Thom spaces and right adjoint; Prove the finite G-CW strong-retract input of LMS II Lemma1.6; Discharge VI Lemma2.16's passage from levelwise bundle homotopies through spectrification, including its right-adjoint comparison; raw prespectra need not be inclusion prespectra; Prove the iterated twisted-half-smash comparison used by MM VI§6.
- Actual equivariant S-module/orthogonal comparison carriers: Actual G-equivariant L-spectrum/S-module constructors with their universe actions; The source's (F,V) and (N,N#) Quillen comparisons; Tensor-closed universe for MM VI Theorem1.3; Complement U'=U⊕U^⊥ and the new J i* U right adjoint for VI Theorem2.1; Do not replace those models by an ordinary underlying category equivalence.
