# Representability criterion for higher adjoints

A functor F:C → D has a right adjoint if and only if, for every object d of D, the
presheaf c ↦ Map_D(Fc,d) on C is representable. Dually, F has a left adjoint if and only
if each functor c ↦ Map_D(d,Fc) is corepresentable.

## Proof sketch

The representable right fibration D_/d → D pulls back along F to the presheaf in the
statement. A representable pullback supplies the required Cartesian lift in the
correspondence associated with F; making these lifts for all objects gives the right
adjoint. Apply opposites for the left-adjoint criterion.

## Depends on

- [Adjunction of infinity-categories](../functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)
- [Space-valued presheaves on a small infinity-category](infinity-presheaf-category.md)
- [Is Right Fibration](../../../../Topology/not-yet-classified/bgtcontravariant-presheaves/is-right-fibration.md)
- [Infinity-categories of cones and cocones](../functors-and-equivalences/functors-and-adjunctions/cone-infinity-category.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.2.4.2, complete proof.
