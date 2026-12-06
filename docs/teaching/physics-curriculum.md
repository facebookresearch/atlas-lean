# Astrophysics in the physics curriculum

[MIT 8.284, Modern Astrophysics](https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/readings/) begins with positions, distances, spectra and orbital masses, then uses mechanics, thermodynamics and quantum theory to explain stars, remnants, interstellar gas and galaxies. This roadmap follows the same distinction between what a telescope measures and what can be inferred only after choosing a physical model.

1. **Inference from a telescope.** The [stellar observables](../../blueprint/roadmap/Physics/astrophysics/stellar-observables/README.md) show how a half-angle fixes a geometric distance, how a known luminosity allows a photometric distance, and why a circular binary's two velocity amplitudes determine only a projected total mass without inclination.
2. **From material laws to a star.** The [stellar structure guide](physics-stellar-structure.md) maps course topics to equilibrium, transport and compact-remnant models and distinguishes inputs from predictions.
3. **From light to a galaxy.** The [galaxies and radiation guide](physics-galaxies-and-radiation.md) identifies what radiative transfer and gravitational models add to the measured light and velocities.
4. **From redshift to a cosmological distance.** The [physical cosmology course](physics-physical-cosmology.md) follows a light ray through an expanding background and tests the linear Hubble approximation against an exact dust solution.

## One-semester course

[**Reading an unresolved sky: syllabus and worked problems**](physics-astrophysical-inference.md) starts with what reaches the detector and ends with the masses that the observations leave undetermined. Use the [double-lined binary lab](physics-spectroscopic-binary-lab.md) to test the circular model first on four synthetic velocity pairs, then on a published velocity series. The [astrophysics graph](../../blueprint/roadmap/Physics/astrophysics/README.md), the two crosswalks above and, for cosmology, the [expanding-universe topic](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/README.md) supply the models; the syllabus distinguishes proofs, deferred statements, model predictions and data.

## Reusing the existing libraries

For example, upstream Physlib already [defines FLRW distances and proves their derivatives](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/Cosmology/FLRW/Distances.lean). These are distances in a homogeneous spacetime, not a Euclidean stellar-parallax theorem. On the Atlas side, the binary mass calculation uses the [existing period law](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/period-sq.md); it adds the relation to the two measured radial velocities rather than restating Kepler’s theorem.

The [physics curriculum tracking issue](https://github.com/facebookresearch/atlas-lean/issues/12363) collects the companion reading guides for the Feynman volumes, Penrose, The Theoretical Minimum and the undergraduate physics degree comparison. See the [upstream Physlib revision examined](https://github.com/leanprover-community/physlib/tree/044fec03c76fa14d51aa542517618eeb2151d4e4) and [the Physlib version pinned by the Atlas baseline](https://github.com/leanprover-community/physlib/tree/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2) before treating a declaration name as an available import.
