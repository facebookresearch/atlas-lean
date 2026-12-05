# The universal absolute de Rham DG algebra

For a commutative ring $B$ and a strictly graded-commutative nonnegative differential graded $\mathbb Z$-algebra $E$, every unital ring homomorphism $f:B\to E^0$ extends uniquely to a differential graded $\mathbb Z$-algebra homomorphism $\Omega^\bullet_{B/\mathbb Z}\to E$. No smoothness or characteristic assumption is needed.

## Proof sketch

The map $b\mapsto d_E(f(b))$ is a $\mathbb Z$-derivation with values in the $B$-module $E^1$, where $B$ acts through $f$. It therefore determines the map on Kähler differentials. Strict odd-square vanishing makes the images of degree-one elements square to zero, so the degree-one map extends to the exterior algebra along $f$. On coefficients the extension commutes with the differential by construction, and on exact one-forms because $d_E^2=0$. The graded Leibniz rule gives the equality on products. These same generators force uniqueness.

## Depends on

- [Strictness of the ordinary de Rham algebra](strict-native-de-rham-algebra.md)
- [The relative de Rham complex](../../../../../RingTheory/not-yet-classified/complex/de-rham-complex.md)

## Proof depends on

- [The relative de Rham differential is uniquely determined on generators](../../../../../RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/native-de-rham-differential-comparison.md)

## Sources

- Illusie, “Complexe de de Rham-Witt et cohomologie cristalline,” Annales scientifiques de l’É.N.S. 12 (1979), 501–661 — [journal edition](https://www.numdam.org/item/ASENS_1979_4_12_4_501_0.pdf), § 0, (3.1.1), p. 534: the extension and its uniqueness for any commutative base, specialized to $\mathbb Z$.
