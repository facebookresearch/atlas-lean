# Classical barrels and the seminorm criterion agree

For a real or complex locally convex space E, every barrel is a zero-neighborhood if and only if every lower semicontinuous seminorm is continuous.

## Proof sketch

The closed unit ball of a lower semicontinuous seminorm is a barrel; if it is a neighborhood, the seminorm is continuous by scaling. Conversely the gauge of a barrel is a lower semicontinuous seminorm with that barrel as its closed unit ball. Its continuity makes the barrel a neighborhood.

## Depends on

- [Barrels in a locally convex space](barrel.md)
- [The seminorm criterion for barrelledness](seminorm-barrelled-space.md)

## Proof depends on

- [The gauge of an absorbing disk](../foundations/disk-gauge.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Barrelled.lean), Implementation details: exact mathematical comparison stated, with the native proof gap explicitly TODO.
- Alexandre Grothendieck, Produits tensoriels topologiques et espaces nucléaires, Memoirs of the American Mathematical Society 16 (1955), fourth printing 1966 — [source edition](https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/PTT.pdf), Introduction III.1, p.7, closed disk gauges.
