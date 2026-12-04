# The universal absolute de Rham DG algebra

For a commutative ring B and a strict nonnegative DG Z-algebra E, every ring homomorphism f:B→E^0 extends uniquely to a DG-algebra morphism Omega_B→E from the absolute de Rham algebra. No characteristic or smoothness assumption is required.

## Proof sketch

The map b↦d_E(f(b)) is a Z-derivation with values in E^1 viewed as a B-module through f. The Kähler universal property gives the degree-one map. Strict odd-square vanishing lets it extend to the exterior algebra, together with f on coefficients. Multiplication and unit are built into that extension. Differential compatibility is checked on coefficient generators and their differentials, using d_E²=0, then on products by graded Leibniz. The same generators force uniqueness.

## Depends on

- [Strictness of the ordinary de Rham algebra](strict-native-de-rham-algebra.md)
- [De Rham Complex](../../../../../RingTheory/not-yet-classified/complex/de-rham-complex.md)

## Proof depends on

- [The two de Rham differential constructions agree](../../../../../RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/native-de-rham-differential-comparison.md)

## Sources

- Illusie, “Complexe de de Rham-Witt et cohomologie cristalline,” Annales scientifiques de l’É.N.S.12(1979),501–661 — [source edition](https://www.numdam.org/item/ASENS_1979_4_12_4_501_0.pdf), Preliminary0§3.1.1 and I.§1, especially Theorem1.3, Definitions1.4/1.12 and Proposition1.6.
- Atlas maintained native de Rham source at public b8fb963cde568fcf83ffb3550b6d49c6e354c15d — [source edition](https://github.com/facebookresearch/atlas-lean/blob/b8fb963cde568fcf83ffb3550b6d49c6e354c15d/MathlibExt/RingTheory/DeRhamSource/Complex.lean), deRhamComplex and its generator rule; Basic.lean deRhamDifferential_unique; Kaehler/DeRham.lean deRham_mul, degree preservation, scalar linearity and generator formula.
