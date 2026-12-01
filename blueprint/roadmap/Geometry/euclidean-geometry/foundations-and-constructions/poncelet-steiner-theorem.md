# Poncelet–Steiner theorem

Let $S$ be a finite set of at least two distinct points in the Euclidean plane. Every point in its straightedge-and-compass closure $C(S)$ is obtainable using an unmarked straightedge alone, provided that one circle of positive radius and its center are supplied in addition to $S$.

The supplied circle may be intersected by constructed lines, but no new circle is drawn. Auxiliary points may be chosen from prescribed nonempty open subsets of an already constructed line, of the supplied circle, or of the plane, outside specified finitely many points and lines. “Open” is relative to the chosen line, circle or plane. For every permitted choice, each step must be defined, with any intersection used to mark a point nonempty and finite, and the procedure must return the same required point. This is not a claim about a bare straightedge, a circle with unknown center, or the ability to draw arbitrary circular arcs with a straightedge.

## Proof sketch

The source first constructs parallels and bisected segments, then uses these to simulate intersections involving circles. The precise auxiliary-choice model and its admissible configurations are part of the expansion below, not additional information secretly supplied about the target point.

## Depends on

- [Straightedge-and-compass point constructions](straightedge-and-compass-closure.md), for the constructions to be simulated.

## Proof depends on

None beyond the construction conventions above.

## Expansion

Specify the finite straightedge procedure model with a supplied centered circle, including auxiliary choices on lines, on the supplied circle and in the plane, nonempty allowed-choice sets, finite nonincidence exclusions, success of every step and independence of the output from those choices. The deterministic closure used for compass constructions cannot simply be reused: beginning with only the center and one marked point of the circle would keep every deterministically generated line on the same diameter. Break the source's parallel, midpoint and intersection constructions into lemmas with their exceptional configurations handled, then prove that each permitted straightedge-and-compass operation can be simulated.

## Sources

- [Poncelet–Steiner theorem](https://en.wikipedia.org/wiki/Poncelet%E2%80%93Steiner_theorem), statement, “Constructive proof: Outline” and “Some preliminary constructions”. The proof exposition follows Howard Eves (1963); the theorem was proved by Jakob Steiner (1833), following Poncelet's conjecture.
