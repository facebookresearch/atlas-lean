# Minimum-weight triangulation is strongly NP-hard

Given a finite planar point set $S$ with rational coordinates and a rational threshold $B$, does some straight-line triangulation with vertex set exactly $S$ have total Euclidean edge length at most $B$? Each edge contributes its actual length, not a rounded length.

This decision problem is strongly NP-hard under polynomial-time many-one reductions: hardness already holds for the point sets on polynomially bounded grids constructed by Mulzer and Rote.

## Depends on

- [Minimum-weight triangulation on the given vertices](minimum-weight-triangulation-on-the-given-vertices.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [The reduction from embedded positive planar 1-in-3-SAT to triangulation](positive-planar-one-in-three-sat-to-triangulation.md)

## Sources

- W. Mulzer and G. Rote, [“Minimum-weight triangulation is NP-hard”](https://doi.org/10.1145/1346330.1346336), *Journal of the ACM* 55(2) (2008). See the [author version](https://arxiv.org/abs/cs/0601002v3), Theorem 8.1 and its proof (strong NP-hardness, grid size, and the “at most” decision threshold), and §9.2 (coordinate precision).
