# Differential topology
For a first reading, start with [charts and atlases](https://facebookresearch.github.io/atlas-lean/mathlib/Geometry/differential-topology/charts-atlases-and-structure-groupoids/index.html). A chart on a finite-dimensional real manifold without boundary identifies a neighbourhood with an open subset of Euclidean space. In a smooth atlas the changes of coordinates on overlaps are smooth in both directions. A [map between manifolds](https://facebookresearch.github.io/atlas-lean/mathlib/Geometry/differential-topology/smooth-maps-between-manifolds/index.html) is smooth if, around each point and its image, its expression in charts from the smooth atlases is smooth. Changing either chart composes that expression with a smooth change of coordinates, so the test is independent of the charts. The derivatives of chart changes identify [tangent vectors](https://facebookresearch.github.io/atlas-lean/mathlib/Geometry/differential-topology/tangent-bundles/index.html), so the [differential and chain rule](https://facebookresearch.github.io/atlas-lean/mathlib/Geometry/differential-topology/derivatives-and-tangent-maps-on-manifolds/index.html) make sense without a metric or an embedding. These links lead to the Mathlib index on this site. For an exposition, see [Paulin’s notes, §§2.3 and 3.3–3.4](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=13).

Smooth manifolds and smooth maps between them: immersions, submersions, transversality, Morse theory, neighbourhood theorems and smooth structures, the de Rham theorem, and Chern–Weil forms.

## Sources

For the compact-support topic: Tau Ceti Project, [differential geometry roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md), §§6.4, 7.3 and 9.

## Topics and articles

- [Local primitives of closed forms](local-primitives-of-closed-forms.md)
- [Classification of one-manifolds](classification-of-one-manifolds/README.md)
- [Groups of diffeomorphisms](diffeomorph/README.md)
- [Immersions](immersions/README.md)
- [Regular level sets](regular-level-sets/README.md)
- [Sard's theorem](sard-s-theorem/README.md)
- [Mapping degree by integration](mapping-degree-by-integration/README.md)
- [Sets with smooth boundary in boundaryless manifolds](sets-with-smooth-boundary-in-boundaryless-manifo/README.md)
- [Stokes’ theorem on a manifold with smooth boundary](stokes-theorem-on-manifolds-with-boundary/README.md)
- [Morse theory](morse-theory/README.md)
- [Compactly supported forms and wedge duality](compactly-supported-forms-and-duality/README.md)
- [Submersions](submersions/README.md)
- [Thom transversality theorem](thom-transversality-theorem/README.md)
- [A closed simply connected topological 4-manifold with no smooth structure](four-manifold-not-smooth.md)
- [Collar neighborhood theorem (topological form)](topological-collar-neighborhood-of-smoot.md)
- [Hadamard–Caccioppoli global inverse theorem](hadamard-caccioppoli-global-inverse.md)
- [Hairy ball theorem](hairy-ball-even-sphere-ambient.md)
- [Lie group](lie-group.md)
- [Smooth retraction onto a closed embedded manifold in $\mathbb{R}^n$](tubular-smooth-retraction.md)
- [Existence of smooth partitions of unity](partition-of-unity-existence.md)
- [Differential of a smooth map at a point, acting on derivations](differential-smooth-map.md)
- [Periods of differential forms](periods-of-differential-forms/README.md)

## Sources

- The smooth-boundary Stokes topic follows the outward-first convention and the half-space proof in [the differential-geometry roadmap, §§5.1–5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L1648-L1752).
- For periods: Tau Ceti Project, [*Differential geometry*, layer 8, §§8.1–8.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#layer-8-the-de-rham-theorem).

- [Stokes theorem on manifolds with boundary](outward-first-boundary-orientation.md)

- [Charts, atlases and structure groupoids](charts-atlases-and-structure-groupoids/README.md)

- [Derivatives and tangent maps on manifolds](derivatives-and-tangent-maps-on-manifolds/README.md)

- [Diffeomorphisms and local diffeomorphisms](diffeomorphisms-and-local-diffeomorphisms/README.md)

- [Integral curves and flows](integral-curves-and-flows/README.md)

- [Integral curves of vector fields](integral-curves-of-vector-fields/README.md)

- [Lie groups as smooth manifolds](lie-groups-as-smooth-manifolds/README.md)

- [Local coordinates of smooth bundle sections](local-coordinates-of-smooth-bundle-sections/README.md)

- [Quotient manifolds](quotient-manifolds/README.md)

- [Real projective space](real-projective-space/README.md)

- [Smooth bump functions and partitions of unity](smooth-bump-functions-and-partitions-of-unity/README.md)

- [Smooth manifolds with boundary and corners](smooth-manifolds-with-boundary-and-corners/README.md)

- [Smooth maps between manifolds](smooth-maps-between-manifolds/README.md)

- [Smooth sections and local frames](smooth-sections-and-local-frames/README.md)

- [Smooth structure on Grassmannians](smooth-structure-on-grassmannians/README.md)

- [Tangent spaces and point derivations](tangent-spaces-and-point-derivations/README.md)

- [Tensoriality of operators on sections](tensoriality-of-operators-on-sections/README.md)

- [Is Outward](is-outward.md)

- [Is Smooth Orientation](is-smooth-orientation.md)

- [Basis Sign](basis-sign.md)

- [Inward Differential](inward-differential.md)

- [Outward-first orientation of a smooth boundary](outward-first-boundary-orientation-2.md)

- [Boundary Form Calculus](boundary-form-calculus.md)

- [Form](form.md)

- [Local C1](local-c1.md)

- [Boundary Tangent](boundary-tangent.md)

- [Chart Domain](chart-domain.md)

- [Chart Form](chart-form.md)

- [Coordinate Wedge](coordinate-wedge.md)

- [Exterior Derivative](exterior-derivative.md)

- [Trace](trace.md)

- [Forms on a manifold with smooth boundary: coordinate expansion and boundary tangent space](boundary-form-calculus-2.md)

- [Boundary Form C1 Calculus](boundary-form-c1-calculus.md)

- [Calculus of real differential forms up to a smooth boundary](boundary-form-c1-calculus-2.md)
