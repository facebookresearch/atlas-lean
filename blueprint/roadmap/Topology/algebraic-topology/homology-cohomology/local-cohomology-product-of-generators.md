# Local cross products of integral cohomology generators

Write $P_d=(\mathbb R^d,\mathbb R^d\setminus\{0\})$ for $d>0$.
For $a,b>0$, the relative cohomology cross product is the map

$$
H^a(P_a;\mathbb Z)\otimes H^b(P_b;\mathbb Z)
\longrightarrow H^{a+b}(P_{a+b};\mathbb Z)
$$

obtained by pulling the two classes back along the coordinate
projections and cupping with their respective supports. The union
of the two relative subspaces is the complement of $(0,0)$.
The groups on either side are infinite cyclic, and the cross product
of two generators is a generator.

## Depends on

- [Relative singular cohomology](relative-cohomology.md): the factors and the target are cohomology groups of pairs.
- [The cup product](cup-product.md): the exterior product uses the cup product of the two projection pullbacks.

## Proof depends on

- [Small singular chains for a cover](singular-cohomology/subdivision-and-small-cochains/support-preserving-small-chain-retraction.md): use excision for the relative cochains and the open sets specifying their supports.
- [The cohomology long exact sequence of a pair](singular-cohomology/relative-cochain-sequence/full-native-cohomology-sequence-comparison.md): the groups of the punctured pairs reduce to the cohomology of spheres.
- [The Eilenberg–Zilber theorem](eilenberg-zilber-theorem.md): the relative cross product is induced by the chain comparison for products.

## Expansion

Construct the relative cup product for two open relative subspaces
using small chains on their union. Compare the punctured pairs by
excision and radial retraction with the cubes $(I^d,\partial I^d)$.
In the cubical pairs, pass to spheres by collapsing the boundaries,
or use the relative Künneth formula for the two finite CW pairs.
Each factor has one free relative cohomology group, in top degree,
so the exterior product identifies the tensor of the generators
with a generator in total top degree. Check that the comparison
commutes with the projection pullbacks and the relative products.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, 2015 reprinting, §3.2, “A Künneth Formula,” Theorem 3.18, and the proof of Theorem 3.19, which uses this cross product for cubes.
