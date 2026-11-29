# Physics: binary black-hole coalescence

This guide follows a binary black-hole merger through the graph, from the slow inspiral to the ringing remnant, and uses the first observed event, GW150914, as a worked example. Each stage says what is stated precisely, under which assumptions, and what is still to be broken down.

## The stages

| Stage | Page | Status | What it states |
|---|---|---|---|
| Masses | [Chirp mass of a binary](../../blueprint/roadmap/Physics/physical-cosmology/binary-black-hole-coalescence/chirp-mass-of-a-binary.md) | planned | The chirp mass, its symmetry and scaling, the bound by $4^{-3/5}$ times the total mass, and the detector-frame convention. |
| Radiation | [Quadrupole luminosity of a circular binary](../../blueprint/roadmap/Physics/physical-cosmology/binary-black-hole-coalescence/quadrupole-luminosity-of-a-circular-binary.md) | still to break down | Given the quadrupole formula, the luminosity and angular-momentum loss of a circular Newtonian binary (Peters and Mathews), radiated at twice the orbital frequency. |
| Inspiral | [Leading-order quadrupole chirp](../../blueprint/roadmap/Physics/physical-cosmology/binary-black-hole-coalescence/leading-order-quadrupole-chirp.md) | planned | The frequency evolution, cycle count and maximal solution of the adiabatic quadrupole model, whose endpoint $t_c$ is a property of the model rather than the moment of merger, with its validity conditions and the conventional end near the test-particle ISCO frequency. |
| Merger | [Numerical-relativity coalescence problem](../../blueprint/roadmap/Physics/physical-cosmology/binary-black-hole-coalescence/numerical-relativity-coalescence-problem.md) | still to break down | The strong-field merger as an initial-boundary value problem: constraint-satisfying initial data, hyperbolic gauge, boundary treatment, waveform extraction at null infinity and frame conventions. No closed form is claimed. |
| Energy | [Radiated energy and the remnant-mass bound](../../blueprint/roadmap/Physics/physical-cosmology/binary-black-hole-coalescence/radiated-energy-and-remnant-mass-bound.md) | still to break down | Radiated energy as the drop in Bondi mass, and the area-theorem bound on the remnant mass for a Kerr remnant, under stated hypotheses. |
| Ringdown | [Damped Kerr ringdown model](../../blueprint/roadmap/Physics/physical-cosmology/binary-black-hole-coalescence/damped-kerr-ringdown-model.md) | still to break down | Damped sinusoids at the remnant's quasi-normal-mode frequencies, held as an input from the Kerr perturbation eigenvalue problem, their scaling with mass, and the mass–spin inversion of the published least-damped-mode fits, which are empirical approximations rather than theorems. |
| Observables | [Derived-observable map of a coalescence](../../blueprint/roadmap/Physics/physical-cosmology/binary-black-hole-coalescence/coalescence-derived-observable-map.md) | still to break down | The map from component masses, remnant mass and spin, and redshift to detector-frame chirp mass, mass deficit, area margin, ISCO frequency, leading-order cycle count and duration, and least-damped ringdown frequency and damping time, with GW150914's published medians as a worked example. |

"Still to break down" marks a node whose page names the prerequisite pages a good expansion adds; such nodes are not offered as formalization tasks.

## How the stages connect

The chirp mass is the only mass parameter of the leading-order chirp, which follows from the quadrupole luminosity under an adiabatic sequence of circular orbits. That description ends well before contact, near the ISCO frequency; from there on only the full vacuum Einstein equations apply, solved numerically. Their outputs, the radiated energy and the remnant's mass and spin, are constrained by the Bondi mass-loss formula and Hawking's area theorem, and they fix the ringdown frequencies. The derived-observable map collects these formulas into one function of the source parameters. The general linearized theory of gravitational waves is the page [plane gravitational waves in linearized gravity](../../blueprint/roadmap/Physics/physical-cosmology/plane-gravitational-waves-in-linearized-gravity.md); the pages here do not restate it. The Kerr geometry and its quasi-normal-mode spectrum are inputs to the ringdown and energy pages and belong with the Kerr geometry itself.

## GW150914 as an example

At GW150914's published median source parameters the map gives a detector-frame chirp mass of $30.6\, M_\odot$, a mass deficit of $3\, M_\odot$, an ISCO frequency of about 62 Hz, about 8.4 leading-order cycles lasting about 0.16 s between 35 and 150 Hz, and a least-damped ringdown mode near 250 Hz with a 4.0 ms damping time. These values illustrate the formulas and are not independent tests: medians of separate marginals are not a joint parameter point, the published remnant and radiated-energy values come from numerical-relativity fits to the same posterior, and the published ringdown prediction was computed from that posterior with the same fits. The page states these caveats and what interval and unit work a formal version needs.

## Sources

The original observation is B. P. Abbott et al. (LIGO Scientific Collaboration and Virgo Collaboration), "Observation of Gravitational Waves from a Binary Black Hole Merger", *Physical Review Letters* 116 (2016), 061102, [doi:10.1103/PhysRevLett.116.061102](https://doi.org/10.1103/PhysRevLett.116.061102), with the ringdown prediction in "Tests of General Relativity with GW150914", *Physical Review Letters* 116 (2016), 221101, [doi:10.1103/PhysRevLett.116.221101](https://doi.org/10.1103/PhysRevLett.116.221101). Each page lists its theoretical sources with DOIs.
