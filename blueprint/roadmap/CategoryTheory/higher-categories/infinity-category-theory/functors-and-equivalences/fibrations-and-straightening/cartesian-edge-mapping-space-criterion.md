# Cartesian edges are detected by coherent mapping-space pullbacks

For an inner fibration p:C→E of quasi-categories and u:y→z in C, u is p-cartesian exactly when, for every x∈C, composition with u gives a homotopy-cartesian square Map_C(x,y)→Map_C(x,z) over Map_E(p(x),p(y))→Map_E(p(x),p(z)). The square is formed in coherent Kan mapping-space models. Taking opposites gives the cocartesian criterion.

## Proof sketch

The Cartesian-edge definition says that $C_{/u}→C_{/z}×_{E_{/p(z)}}E_{/p(u)}$ is a trivial fibration. It is a right fibration, so this is equivalent to each fibre over x being a contractible Kan complex. Those fibre maps are the coherent right-mapping/slice square in the statement; they are Kan fibrations and are trivial exactly when the square is a homotopy pullback. The opposite argument is identical.

## Depends on

- [Right mapping-space model](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/mapping-spaces-and-cores/right-mapping-space.md)
- [Cartesian fibration of quasi-categories](cartesian-fibration.md)

## Proof depends on

- [Inner fibrations induce Kan fibrations on right mapping spaces](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/mapping-spaces-and-cores/right-mapping-space-inner-fibration.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 2.4.4.3, pp131–132, complete edge-slice/right-fibration proof and its final paragraph specifying the actual coherent Kan square.
