# Étale localization of a quasi-finite branch

For a finite-type separated morphism X→Y of noetherian schemes and an isolated point x of its fiber over y, an elementary étale neighborhood(Y′,y′)→(Y,y) gives an open-and-closed finite Y′-subscheme V⊂X×Y Y′ whose fiber over y′ is a single point x′ above x, with the same residue field.

## Proof sketch

On affine neighborhoods use the finite-subalgebra localization from algebraic Zariski-main. The finite fiber algebra has an idempotent component selecting the marked point; choose an integral element supported on that component. Its monic equation factors modulo the base prime into a power of T and a factor prime to T. Lift these coprime factors through the coefficient factorization algebra localized at their resultant: the Jacobian is the Sylvester matrix, so the map is étale and preserves the chosen residue field. Evaluation splits both algebras into the selected factor and its complement. The localization element is a unit on the selected fiber; integrality makes the image of its zero set closed on the base, so shrink away that image. The selected factor then coincides with the finite algebra. Separatedness makes the resulting finite open branch closed. The source henselization proof gives the same branch by finite-presentation descent.

## Depends on

## Proof depends on

- [The finite-subalgebra algebraic Zariski-main theorem](../../../RingTheory/algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/zariski-main-theorem/finite-subalgebra-localization.md)

## Sources

- Grothendieck–Dieudonné, Éléments de géométrie algébrique IV, Quatrième partie, Publications Mathématiques de l’IHÉS32 (1967),5–361 — [source edition](https://www.numdam.org/item/PMIHES_1967__32__5_0.pdf), Theorem18.12.1/Remark18.12.2 and full henselization/descent proof, original printed p.181.
- The Stacks Project, checked classical Zariski-main proof aids — [source edition](https://stacks.math.columbia.edu/tag/02LQ), 00UJ/00UI/00UH, complete finite-subalgebra/coprime-factor/resultant construction;02LK/02LL/02LN for geometric localization.
