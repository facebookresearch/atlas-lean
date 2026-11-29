# Reading guide: rotating black holes

A short guide to the planned roadmap pages on Kerr black holes and to what the Lean libraries already provide. Pages are planned pages unless they carry a Lean link; references below are related material, not proofs of these statements.

## Conventions and assumptions

- Units $G = c = 1$, signature $(-, +, +, +)$, Boyer–Lindquist coordinates, mass $M > 0$, angular momentum $J = aM$, with $a > 0$ meaning rotation toward increasing $\phi$.
- The Kerr metric models an isolated, uncharged, stationary rotating body in vacuum with zero cosmological constant. Its use for astrophysical black holes rests on the uniqueness theorems and their hypotheses, and on the weak cosmic censorship conjecture for excluding $|a| > M$; these are research inputs, not claims of the pages.
- Endpoints are stated explicitly: $a = 0$ (Schwarzschild, where $r_- = 0$ is a singularity rather than a horizon), $|a| = M$ (extremal), and $|a| > M$ (no horizon).

## Planned pages

| Page | Kind | Status |
|---|---|---|
| [Kerr metric in Boyer–Lindquist coordinates](../../blueprint/roadmap/Physics/physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md) | definition | ready to state |
| [Horizons and extremality](../../blueprint/roadmap/Physics/physical-cosmology/rotating-black-holes/kerr-horizons-and-extremality.md) | theorem | ready to state |
| [Ergosurface and ergoregion](../../blueprint/roadmap/Physics/physical-cosmology/rotating-black-holes/kerr-ergoregion.md) | theorem | ready to state |
| [Frame dragging](../../blueprint/roadmap/Physics/physical-cosmology/rotating-black-holes/kerr-frame-dragging.md) | theorem | ready to state |
| [Innermost stable circular orbit](../../blueprint/roadmap/Physics/physical-cosmology/rotating-black-holes/kerr-equatorial-isco.md) | theorem | still to break down: needs geodesic first integrals for Killing fields and the equatorial radial equation |

The orbit page's proof also uses [proper time and freely falling test particles](../../blueprint/roadmap/Physics/physical-cosmology/general-relativity-foundations/geodesic-motion-proper-time.md) from the general-relativity foundations.

## Existing library material

- No Lean library at the checked revisions states the Kerr metric, its horizons, ergoregion or circular orbits.
- Related: [Physlib (Alpha) Schwarzschild interior of an incompressible sphere](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Relativity/General/Schwarzschild/IncompressibleSphere.lean) (static, non-rotating); [Mathlib Levi-Civita connection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.lean) (connection of a metric, the starting point for curvature).
- Separate planned pages, not duplicated here: the Penrose-process kinematics (negative Killing energy where the Killing field is spacelike) and the Christodoulou irreducible mass with the Kerr horizon area.

## Follow-ups

- The Kerr metric is Ricci-flat, as a theorem page depending on the Einstein field equation page.
- Carter's constant and separability of Kerr geodesics; non-equatorial and spherical photon orbits.
- Global structure: identification of $r = r_+$ as the event horizon and $r = r_-$ as a Cauchy horizon in the maximal analytic extension.
- Hawking's area theorem, after which the extractable rotational energy bound follows from the irreducible mass.

## Sources

- R. P. Kerr, Physical Review Letters 11 (1963), 237–238. https://doi.org/10.1103/PhysRevLett.11.237
- R. H. Boyer and R. W. Lindquist, Journal of Mathematical Physics 8 (1967), 265–281. https://doi.org/10.1063/1.1705193
- B. Carter, Physical Review 174 (1968), 1559–1571. https://doi.org/10.1103/PhysRev.174.1559
- J. M. Bardeen, W. H. Press and S. A. Teukolsky, The Astrophysical Journal 178 (1972), 347–369. https://doi.org/10.1086/151796
- S. A. Teukolsky, "The Kerr metric", Classical and Quantum Gravity 32 (2015), 124006. https://doi.org/10.1088/0264-9381/32/12/124006
