# Reading guide: Oppenheimer's papers on compact objects and molecules

A guide from four papers of J. R. Oppenheimer and his coauthors to the roadmap: what each paper establishes, how its notation maps to modern notation, which assumptions separate the 1939 models from current physics, and what observations can and cannot test. Only gravitational and molecular physics is in scope.

## Source and method

- Every citation below was checked against the publisher's DOI record, including the full author list. The Oppenheimer–Snyder paper was read in full from the publisher's free-to-read copy. For Oppenheimer–Volkoff the guide relies on the publisher's abstract, so the sequence page states only what an open source establishes; the quantitative values that rest on the paper's computations are described in its Expansion, with the supporting passages quoted.
- Library references below use Mathlib at `fc4f59e577fe` and Physlib at the Atlas pin `7d983883c51c`. The [finite-radius stellar equilibrium page](../../blueprint/roadmap/Physics/astrophysics/compact-stars/neutron-star-maximum-mass.md) states the Tolman–Oppenheimer–Volkoff model for a class of equations of state. Here the neutron-core sequence specializes it to a cold ideal neutron gas; the dust-collapse papers address a different, time-dependent problem.
- The pages are planned statements. A page marked *not ready* is a node still to break down; its Expansion section lists the prerequisites a good expansion adds.

## The papers

| Paper | Coauthors | Locator | Roadmap pages |
|---|---|---|---|
| "On the Stability of Stellar Neutron Cores", *Phys. Rev.* 54 (1938), 540 | Robert Serber | [doi:10.1103/PhysRev.54.540](https://doi.org/10.1103/PhysRev.54.540) | None; see below |
| "On Massive Neutron Cores", *Phys. Rev.* 55 (1939), 374–381 | George M. Volkoff | [doi:10.1103/PhysRev.55.374](https://doi.org/10.1103/PhysRev.55.374) | [cold ideal neutron gas](../../blueprint/roadmap/Physics/physical-cosmology/relativistic-stellar-collapse/ideal-neutron-gas-equation-of-state.md); [neutron-core sequence](../../blueprint/roadmap/Physics/physical-cosmology/relativistic-stellar-collapse/oppenheimer-volkoff-neutron-core-sequence.md) (not ready) |
| "On Continued Gravitational Contraction", *Phys. Rev.* 56 (1939), 455–459 | Hartland Snyder | [doi:10.1103/PhysRev.56.455](https://doi.org/10.1103/PhysRev.56.455) | [dust collapse model](../../blueprint/roadmap/Physics/physical-cosmology/relativistic-stellar-collapse/oppenheimer-snyder-dust-collapse.md); [surface clocks](../../blueprint/roadmap/Physics/physical-cosmology/relativistic-stellar-collapse/oppenheimer-snyder-surface-clocks.md); [horizons](../../blueprint/roadmap/Physics/physical-cosmology/relativistic-stellar-collapse/oppenheimer-snyder-horizons.md) (not ready) |
| "Zur Quantentheorie der Molekeln", *Ann. Phys.* 389 (1927), 457–484 | Max Born | [doi:10.1002/andp.19273892002](https://doi.org/10.1002/andp.19273892002) | None; guide only, see below |

The companion paper to Oppenheimer–Volkoff, R. C. Tolman, "Static Solutions of Einstein's Field Equations for Spheres of Fluid", *Phys. Rev.* 55 (1939), 364–373 ([doi:10.1103/PhysRev.55.364](https://doi.org/10.1103/PhysRev.55.364)), supplies the exact static solutions that the 1939 abstract uses for comparison; it is cited, not extracted.

**Oppenheimer–Serber (1938).** A primary source on whether stars could hold neutron cores, and not duplicated by the later papers. It is a one-page letter without an abstract, its full text has no open, legitimate copy, and its estimates depend on nuclear-force data of 1938. It is therefore cited here for history and not stated as a page.

## Relation to the stellar-structure pages

The generic Tolman–Oppenheimer–Volkoff equation, and questions about relativistic stellar equilibrium for general equations of state, belong with general stellar structure, not with this collapse topic. The neutron-core sequence page is only the instance for the ideal neutron gas: it writes out the Tolman–Oppenheimer–Volkoff system it assumes as an explicit model, establishes existence and finite radius for that gas from a review that covers the completely degenerate Fermi gas, and describes in its Expansion what further pages need for the maximum mass, the count of equilibria at each mass, the high-density tail and stability, each with its supporting passage. A page stating the equations as the static, spherically symmetric reduction of the Einstein equation would replace the model assumption with a dependency.

The collapse pages use the [Schwarzschild metric](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/schwarzschild-metric.md), [Kruskal–Szekeres coordinates](../../blueprint/roadmap/Physics/physical-cosmology/black-holes/kruskal-szekeres-coordinates.md) and the general-relativity foundations pages on the Einstein equation and on free fall.

## Original and modern notation

| Quantity | 1939 papers | Roadmap pages |
|---|---|---|
| Signature | $(+,-,-,-)$, $ds^2 = e^\nu dt^2 - e^\lambda dr^2 - r^2 d\Omega^2$ | $(-,+,+,+)$, $G = c = 1$ |
| Gravitational radius | $r_0 = 2mG/c^2$ | $2M$ |
| Exterior metric | $e^\nu = e^{-\lambda} = 1 - r_0/r$ | $1 - 2M/r$ |
| Comoving coordinates (collapse) | $\tau$, $R$; $d\tau^2 - e^{\bar\omega}dR^2 - e^{\omega}d\Omega^2$ | $\tau$, $R$; $-d\tau^2 + a(\tau)^2(dR^2 + R^2d\Omega^2)$ |
| Areal radius of a shell | $e^{\omega/2} = (F\tau + G)^{2/3}$, $G = R^{3/2}$ | $r = a(\tau)R$, $a = (1 - \tau/\tau_c)^{2/3}$ |
| Energy function | $f(R)$ in $e^{\bar\omega} = e^\omega\omega'^2/(4f^2)$, set to $1$ | $1 + 2E(R) = f^2$; $E = 0$, marginally bound |
| Equation of state (cores) | cold Fermi gas of neutrons (abstract; the 1939 parametrization was not checked against the text) | $\varepsilon(t) = K(\sinh t - t)$, $p(t) = \frac{K}{3}(\sinh t - 8\sinh\frac t2 + 3t)$, energy density with rest mass included |
| Central label | not checked against the text | $t_0$, with $t = 4\operatorname{arsinh}(p_F/m_n c)$ |

A point that the notation hides: the 1939 collapse paper solves only the case $f = 1$, a dust ball falling from rest at infinity with a spatially flat interior. The model that most textbooks present under the same name starts from rest at a finite radius, with a closed Friedmann interior. Both models match a dust interior to a Schwarzschild exterior, but the clock and horizon formulas used here assume the spatially flat interior; they should not be transferred to the closed model without a separate calculation.

## Model assumptions against modern physics

- **Neutron cores.** The 1939 equation of state is a zero-temperature gas of free neutrons: no protons or electrons, no beta equilibrium, no nuclear interaction. The 1939 bound, no static solution above about three quarters of a solar mass (about $0.7$ solar masses in the companion collapse paper), is a property of that gas. Modern equations of state include strong short-range repulsion and beta equilibrium; they are stiffer and support about two solar masses or more. The 1939 abstract anticipated the direction of the error only qualitatively, arguing that real matter would, if massive enough, contract indefinitely.
- **Dust collapse.** Pressure, rotation, radiation and mass loss are all set to zero, and the ball is exactly homogeneous. Homogeneity is not generic: inhomogeneous dust collapse can expose regions of diverging density to distant observers (D. Christodoulou, "Violation of cosmic censorship in the gravitational collapse of a dust cloud", *Comm. Math. Phys.* 93 (1984), 171–195, [doi:10.1007/BF01223743](https://doi.org/10.1007/BF01223743)), so the clean horizon structure here is a property of the model. The abstract gives a time of order a day for total comoving collapse; after Eq. (37), the paper gives “about a day” for loss of communication in its example. For the stated density (one gram per cubic centimetre) and mass ($10^{33}$ g), the solution gives about $891.6$ s to zero areal radius. The surface crosses its gravitational radius only $4GM/(3c^3)\simeq3.3$ microseconds earlier. Neither time supports the paper's day estimate.

## Clocks, trajectories and horizons

The collapse pages keep four objects apart:

1. **The surface's trajectory** crosses $r = 2M$ at a finite comoving time $\tau_H$, and reaches the end of collapse $4M/3$ later.
2. **Exterior Schwarzschild time** along the surface diverges as the surface approaches $2M$. The exterior coordinate chart does not contain the crossing or the subsequent surface events; comoving time remains finite at the crossing.
3. **The event horizon** is global: it forms at the centre of the dust when the surface is still at $9M/2$ and grows to meet the surface at $2M$. Before $\tau_H$ it passes through dust that contains no trapped sphere.
4. **The apparent horizon in the dust** is the inner boundary of the trapped round spheres on each comoving slice: it meets the surface at $\tau_H$ and then moves inward.

The historical paper and the modern horizon construction use different time coordinates. To locate the last escaping signal from an interior shell, trace the outgoing radial null ray to the surface; a divergence of a coordinate time alone does not identify an event horizon.

## Observational limits

- **Masses.** Pulsar timing measures neutron-star masses of $2.01 \pm 0.04\,M_\odot$ (Antoniadis et al. 2013, *Science* 340, 1233232) and $2.08 \pm 0.07\,M_\odot$ (Fonseca et al. 2021, *ApJ Letters* 915, L12). These exclude the ideal neutron gas as a description of neutron stars, while leaving general relativity's maximum-mass phenomenon intact.
- **Radii.** The radius of the maximum-mass ideal-gas star is among the values the sequence page's Expansion leaves to a certified computation. Radius measurements depend on atmosphere and geometry models; see the review of Özel and Freire, "Masses, Radii, and the Equation of State of Neutron Stars", *Annu. Rev. Astron. Astrophys.* 54 (2016), 401–440, arXiv:1603.02698v1, [doi:10.1146/annurev-astro-081915-023322](https://doi.org/10.1146/annurev-astro-081915-023322).
- **Horizons.** An event horizon is defined by the whole future of the spacetime and cannot be verified by any observation completed in finite time. Very-long-baseline images of black-hole shadows (The Event Horizon Telescope Collaboration, *ApJ Letters* 875 (2019), L1) constrain compactness and are consistent with horizons; they do not measure one. The redshift e-folding time in retarded time at infinity is $4GM/c^3$, about $20$ microseconds per solar mass.

## Born–Oppenheimer: the non-gravitational representative

The 1927 paper uses the smallness of the electron-to-nucleus mass ratio as an expansion parameter for molecular energy levels, as the introduction of Spohn and Teufel summarizes it; its exact expansion parameter and the orders at which electronic, vibrational and rotational energies enter are to be confirmed against the 1927 text before any page states them. A future page would state the modern time-dependent theorem of Spohn and Teufel (*Comm. Math. Phys.* 224 (2001), 113–132, arXiv:math-ph/0104024v2, Theorem 1): under a uniform spectral gap, the full molecular evolution agrees with the band-diagonal evolution up to errors of order $\varepsilon = (m_e/M_{\mathrm{nuc}})^{1/2}$ on nuclear time scales. It shares no mathematics with the collapse pages and has no page in this roadmap: no existing Physics field folder fits molecular adiabatic dynamics without a taxonomy change. It is recorded here as a named target, a theorem page for a future molecular quantum dynamics topic, because no page in the graph covers it and molecular physics uses it throughout.

## Reusing the existing libraries

- Physlib's Friedmann module states the first- and second-order Friedmann equations (`FirstOrderFriedmann`, `SecondOrderFriedmann` in `Physlib.Cosmology.FLRW.Basic`) and dust density scaling (`density_scaling_dust` in `Physlib.Cosmology.FLRW.MatterContent`). Its Einstein–de Sitter model (`FLRW.einsteinDeSitter` and `FLRW.friedmannSolution_einsteinDeSitter` in `Physlib.Cosmology.FLRW.SpecificCases.EinsteinDeSitter`), with $a = (t/t_0)^{2/3}$ and dust density $1/(6\pi G t^2)$, is the Oppenheimer–Snyder interior under $t = \tau_c - \tau$. A formal interior can reuse it; the gluing to Schwarzschild needs a hypersurface and junction-condition API that neither library has.
- Mathlib supplies the ODE existence, uniqueness and Gronwall estimates (`Mathlib.Analysis.ODE.PicardLindelof`, `Mathlib.Analysis.ODE.Gronwall`) that the regular-centre problem of the sequence page will use once its singular start at $r = 0$ is handled. A Born–Oppenheimer page would need unbounded self-adjoint operators on $L^2(\mathbb R^n) \otimes \mathcal H_e$ and direct integrals, which go beyond what Mathlib provides.

## Prerequisites for further pages

| Page | What must be stated first |
|---|---|
| Neutron-core sequence | A page stating the Tolman–Oppenheimer–Volkoff equation; continuous dependence on the central parameter; a certified enclosure of the maximum (or the 1939 text with a locator); the singular solution $m = 3r/14$, $\varepsilon = 3/(56\pi r^2)$ of the $p = \varepsilon/3$ system and its linearization; the radial pulsation problem with a dedicated source for the turning-point theorem |
| Collapse horizons | Conformal compactification and future null infinity for the glued spacetime; causal pasts and the event horizon for a $C^{1,1}$ metric; trapped surfaces and null expansions; the paper's coordinate transformation as a page |
| Born–Oppenheimer (guide-only target) | A field or topic folder for molecular quantum dynamics; direct integrals of operators; smoothness of the band projection under a gap; the commutator and Duhamel estimates; the effective Hamiltonian with Berry connection as a separate theorem |
