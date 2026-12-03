# Classification of compact surfaces

Let $S$ be a nonempty, compact, connected Hausdorff
space that is a topological manifold of dimension $2$ with boundary, with charts in the closed
half-plane $\{x \in \mathbb{R}^2 : x_1 \ge 0\}$. Then $S$ is homeomorphic to the unit sphere in
$\mathbb{R}^3$, or there are natural numbers $p$ and $n$ for which one of the following holds:
$p \ge 1$ or $n \ge 1$, and $S$ is homeomorphic to the quotient of the closed unit disc by the
orientable gluing relation with parameters $p$ and $n$; or $p \ge 1$, and $S$ is homeomorphic to
the quotient of the closed unit disc by the non-orientable gluing relation with parameters $p$
and $n$. Each quotient is taken by the equivalence relation that the gluing relation generates,
with the quotient topology.

## Reading the first saddle

For a compact connected **smooth** surface with $b$ boundary circles, the classification up to unmarked diffeomorphism uses $b$, orientability and Euler characteristic. The characteristic is $2-2g-b$ for $g$ handles and $2-k-b$ for $k\geq1$ crosscaps. A polygon word computes invariants of a model; it does not show that an arbitrary smooth surface has that model.

Here is the step in the smooth proof where the choice of level matters. Cap the boundary circles by discs and choose a Morse function with distinct critical values. Cut at a regular level just above the lowest saddle, **before the next critical value**. Immediately below, each contributing component is a disc around a minimum. In the chart $f-f(p)=-x^2+y^2$, the four ends of the critical level return in pairs outside the chart. Thickening this picture gives three possibilities. Two incoming circles can merge to one: filling them by their discs gives a disc with two minima. One incoming circle can split into two: filling it gives an annulus. Or one circle can return as one with a half twist: the band between the levels is a Möbius band minus an open disc, and filling the incoming circle gives a Möbius band. The disc leaves the capped component unchanged. Capping the upper pieces removes one saddle, so one can classify them by induction. On undoing the caps, the annulus either joins two components or adds a handle to one. Across a single join one may reorient a whole piece. At two cuffs of the same oriented piece one cannot reverse just one induced boundary orientation: matching opposite boundary orientations gives a torus summand, and changing one match gives a Klein-bottle summand. The Möbius band adds one crosscap. With no saddles the regular locus is connected and splits into open basins of the maxima, so there is only one maximum; applying this to the negative function gives one minimum. The closed surface then consists of two discs joined along their circle, hence is a smooth sphere. Removing the original caps recovers the boundary circles, not a specified parametrisation of them.

It is not enough that the *sublevel* contain just one saddle. Take a disc rising from one minimum, a splitting pair of pants, and two upper discs ending at maxima of different heights. Use product height in the joining collars and quadratic height at the extrema. The underlying closed surface is a sphere: filling all three cuffs of a pair of pants gives a sphere. At a regular level between the maxima one outgoing circle has already been capped. The sublevel is now a **disc with one minimum**, one saddle and one maximum, not the annulus just above the saddle or the disc obtained by merging two minima.

## Sources

- Jean Gallier & Dianna Xu, *A Guide to the Classification Theorem for Compact Surfaces*, https://www.cis.upenn.edu/~jean/surfclassif-root.pdf. Problem `topological_classification_of_surfaces` of the lean-eval benchmark.
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=282), Orsay M1, 2025–26, Theorem 7.12 and the saddle bands of Lemma 7.15, pp. 282–287. In the induction take the regular cut before the next critical value, as required for the product band on p. 286.
