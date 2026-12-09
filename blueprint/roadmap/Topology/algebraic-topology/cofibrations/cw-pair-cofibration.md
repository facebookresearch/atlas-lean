# A CW subcomplex is a cofibration

If $A$ is a subcomplex of a CW complex $X$, the inclusion $A\hookrightarrow
X$ has the homotopy extension property for every target space.

## Depends on

- [CW complexes](../cellular-methods/cw-complex.md): the chosen cells and skeleta determine the CW pair.
- [Homotopy extension](cofibration.md)

## Expansion

First construct a deformation retraction of $D^n\times I$ onto
$D^n\times\{0\}\cup \partial D^n\times I$. Extend it cell by cell outside
the subcomplex and combine the deformations on the skeleta.
Use the weak topology and the fact that products with the compact interval
preserve the skeletal colimit to obtain a deformation retraction of $X\times I$ onto $X\times\{0\}\cup A\times I$.
Precomposition with that retraction solves the homotopy extension problem.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Chapter 0, Proposition 0.16.
