# Foucault (1851) and Boltzmann (1872): a source guide

Two nineteenth-century results, in chronological order, with the sources each formal statement follows, what the library already has, the planned statements, and what is still missing. Planned statements are formalization targets; none is proved.

## 1851: Foucault pendulum

Source: L. Foucault, *Démonstration physique du mouvement de rotation de la Terre au moyen du pendule*, Comptes rendus hebdomadaires des séances de l'Académie des sciences 32, 135–138 (1851). Derivation followed: R. Fitzpatrick, *Newtonian Dynamics*, [Foucault Pendulum](https://farside.ph.utexas.edu/teaching/336k/lectures/node59.html), Eqs. (438)–(453).

Assumptions: small amplitude and velocity, constant Earth rotation, centrifugal term absorbed into effective gravity, no damping. Threshold cases: no precession at the equator, one turn per sidereal day at the poles, opposite senses in the two hemispheres.

Existing:

- [Algebraic decomposition of the acceleration in a rotating frame](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-decomposition.md) — prerequisite
- [`ClassicalMechanics.SimplePendulum.periodFormula_tendsto_smallAnglePeriod`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/PeriodFormula.lean#L206) — adjacent (non-rotating simple pendulum)

Planned statements, prerequisites first:

- [Small-amplitude equations of the Foucault pendulum](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/foucault-pendulum-small-amplitude-equations.md)
- [Precession of the Foucault pendulum's plane of oscillation](../../blueprint/roadmap/Physics/classical-mechanics/rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/foucault-pendulum-precession.md)

Missing:

- Amplitude-dependent precession of the elliptical spherical pendulum
- Rotating-frame derivation with Earth-fixed suspension and non-spherical Earth

## 1872: Boltzmann H-theorem

Source: L. Boltzmann, *Weitere Studien über das Wärmegleichgewicht unter Gasmolekülen*, Sitzungsberichte der Kaiserlichen Akademie der Wissenschaften in Wien 66, 275–370 (1872). Derivations followed: M. Kardar, MIT 8.333 [Lecture 9](https://ocw.mit.edu/courses/8-333-statistical-mechanics-i-statistical-mechanics-of-particles-fall-2013/resources/lecture-9-kinetic-theory-of-gases-part-3/), Section III.E; C. Villani, *A review of mathematical topics in collisional kinetic theory* (2002), [doi:10.1016/S1874-5792(02)80004-0](https://doi.org/10.1016/S1874-5792(02)80004-0).

Assumptions: spatially homogeneous gas, elastic binary collisions, cutoff kernel, positive and sufficiently integrable densities. The theorem is about the Boltzmann equation, which builds in molecular chaos; it is not a claim that reversible microscopic dynamics are irreversible.

Existing:

- [Maxwell–Boltzmann speed distribution](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/kinetic-theory-of-gases/mb-speed.md) — adjacent (Maxwell–Boltzmann speed density)
- [Nonuniqueness of global renormalized periodic hard-sphere Boltzmann flow](../../blueprint/roadmap/Analysis/partial-differential-equations/viscous-dispersive-and-kinetic-evolution/nonuniqueness-of-periodic-hard-sphere-boltzmann-flow.md) — adjacent (spatially inhomogeneous Boltzmann flow)
- [`CanonicalEnsemble.helmholtzFreeEnergy`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/StatisticalMechanics/CanonicalEnsemble/Basic.lean#L686) — adjacent (equilibrium entropy and free energy)

Planned statements, prerequisites first:

- [Elastic Boltzmann collision operator](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md)
- [Boltzmann's H-theorem for the spatially homogeneous equation](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/boltzmann-h-theorem.md)
- [Equality in the H-theorem forces a Maxwellian](../../blueprint/roadmap/Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/h-theorem-equality-is-maxwellian.md) (still to expand)

Missing:

- Classification of collision invariants (prerequisite, named in the not-ready page)
- Existence and positivity of solutions of the homogeneous equation
- Spatially inhomogeneous equation, molecular chaos and derivation from particle dynamics (out of scope)
