# Dentability is equivalent to arbitrarily small slices

A nonempty bounded subset \(C\) of a real Banach space is dentable if and only if it has slices of arbitrarily small norm diameter. In the complex case the same statement uses slices defined by the underlying real dual.

## Proof outline

Take a denting witness for the open ball of radius \(\varepsilon/2\) and strictly separate it from the closed convex hull of the complement in \(C\). The slice cut out by this separation is contained in the ball and has diameter at most \(\varepsilon\). If the complement is empty, any slice works. Conversely, a point in a slice of diameter less than \(\varepsilon\) is separated by the slicing functional from the closed convex hull of the points outside its open \(\varepsilon\)-ball.

## Depends on

- [Dentability of nonempty bounded sets](dentable-set.md)
- [Slices of a bounded set](slice-of-bounded-set.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

- [Strict separation of a point from a closed convex set](../../../duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Remark 2.2 for the closed convex case.
- J. García-Lirola and M. Raja, [*Maps with the Radon–Nikodým Property*](https://doi.org/10.1007/s11228-017-0428-5), Set-Valued and Variational Analysis 26 (2018), 77–93, Definition 1.1 and the proof of Proposition 2.1. Specialize the proof to the identity map on the underlying real space and a fixed nonempty bounded test set; the test set need not be closed or convex.
