# Inner fibrations induce Kan fibrations on right mapping spaces

If p:C→E is an inner fibration of quasi-categories, then Hom^R_C(x,y)→Hom^R_E(p(x),p(y)) is a Kan fibration for all x,y∈C. Right mapping spaces commute with strict pullbacks of simplicial sets.

## Proof sketch

The induced map $C_{/y}→E_{/p(y)}×_E C$ is a right fibration. Restricting over x gives a right fibration between Kan complexes and hence a Kan fibration. The right mapping-space definition is a finite-limit construction, so it commutes with pullbacks.

## Depends on

- [Right mapping-space model](right-mapping-space.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Lemma 2.4.4.1, p130, full right-fibration proof; Proposition 2.1.2.1 and Lemma 2.1.3.3. The pullback assertion follows directly from the displayed slice/fibre definition.
