# Radiation, galaxies and lensing in the Atlas graph

This guide maps the radiation-and-observation, galactic-dynamics and gravitational-lensing parts of a first graduate or advanced undergraduate astrophysics sequence onto the Atlas graph and the Lean libraries. The topic selection follows the published syllabi of [MIT 8.901 Astrophysics I](https://ocw.mit.edu/courses/8-901-astrophysics-i-spring-2006/pages/syllabus/) (radiative transfer, the interstellar medium) and [MIT 8.902 Astrophysics II](https://ocw.mit.edu/courses/8-902-astrophysics-ii-fall-2023/pages/syllabus/) (potential theory, the collisionless Boltzmann equation, dark matter, distances and redshift). Stellar structure and evolution, and the standard FLRW examples, are treated elsewhere.

How to read it:

- **Reuse** names an existing graph article or Lean declaration that states the result as listed. A Lean-linked article credits a declaration; the site shows its status.
- **Partial** names what exists and what is still missing.
- **Planned** articles state a result precisely, with hypotheses and sources. They are formalization targets, not proofs. Articles marked *not ready* still need the prerequisite pages named in their Expansion section.
- **Gap** is a result not yet written as an article, with the statement a good page would give.
- Every planned article is an idealized model: plane-parallel gray or Milne–Eddington atmospheres, spherical or razor-thin mass models, thin lenses. Fitting such a model to observed spectra, rotation curves or image positions is data analysis, which none of these articles states.

Coverage was checked against Physlib, PhyslibAlpha and QuantumInfo module and declaration names, the Atlas PhyslibExt modules and all graph article titles. A result missing here may still exist under another name.

## Radiation and observation

| Topic | Status | Where it is stated | Sources |
|---|---|---|---|
| Optical depth of an absorbing layer and Beer–Lambert transmission | reuse | Graph, Lean-linked: [Optical depth of an absorbing layer](../../blueprint/roadmap/EarthScience/atmosphere-and-climate/optical-depth-and-transmission/optical-depth.md), [transmission multiplies across layers](../../blueprint/roadmap/EarthScience/atmosphere-and-climate/optical-depth-and-transmission/transmission-mul-layers.md); Lean: [`EarthScience.opticalDepth`](../../PhyslibExt/EarthScience/OpticalDepth.lean) | as cited on those pages |
| Formal solution of the transfer equation without scattering | reuse | Graph, Lean-linked: [Explicit solution of the nonscattering transfer equation](../../blueprint/roadmap/EarthScience/atmosphere-and-climate/radiative-transfer-without-scattering/explicit-form.md); Lean: [`EarthScience.RadiativeTransfer.explicit_form`](../../PhyslibExt/EarthScience/RemoteSensing.lean) | as cited there |
| Transfer with isotropic scattering in a gray slab: well-posedness | partial | Graph article, not ready: [Well-posedness of radiative transfer in a scattering gray slab](../../blueprint/roadmap/Analysis/partial-differential-equations/radiative-transfer-in-a-gray-slab/well-posedness-of-radiative-transfer-in-a-scattering-gray-slab.md) | as cited there |
| Planck law and its Rayleigh–Jeans bound | reuse | Lean, Physlib: [`spectralRadiance`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Blackbody/PlancksLaw.lean#L100); PhyslibAlpha: [`spectralRadiance_lt_rayleighJeans`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean#L207). No graph article for either. | — |
| Hemispheric flux of a Lambertian emitter, σT⁴ | reuse | Graph, Lean-linked: [Hemispheric integration of Lambertian intensity gives σT⁴](../../blueprint/roadmap/EarthScience/atmosphere-and-climate/stefan-boltzmann-flux-of-a-lambertian-surface/integrated-blackbody-flux-eq.md) | as cited there |
| Wien's displacement law | gap | Proposed theorem: the wavelength form of the Planck function has a unique maximum at λT = hc/(x k), with x the positive root of x = 5(1 − e⁻ˣ). | — |
| Gray atmosphere, T⁴ = ¾ T_eff⁴(τ + ⅔) | planned | [Temperature of a gray atmosphere in the Eddington approximation](../../blueprint/roadmap/Physics/astrophysics/radiation-and-observation/gray-atmosphere-in-the-eddington-approximation.md) | Srinivasan, *Stellar Atmospheres*, Lecture 05 |
| Exact gray atmosphere (Hopf function) | gap | Proposed theorem: the Milne problem J = Λ[J] on the half-line has the solution J ∝ τ + q(τ) with q increasing from 1/√3 to the Hopf constant ≈ 0.7104. | — |
| Eddington–Barbier relation and linear limb darkening | planned | [The Eddington–Barbier relation](../../blueprint/roadmap/Physics/astrophysics/radiation-and-observation/eddington-barbier-relation.md) (proof uses the Lean-linked explicit-solution page); exact for a source function linear in optical depth, an approximation otherwise | Srinivasan, *Stellar Atmospheres*, Lecture 05 (intensity form) and Lecture 10 (flux form) |
| Line formation: Milne–Eddington absorption line, residual intensity and flux | planned | [Residual intensity of a Milne–Eddington absorption line](../../blueprint/roadmap/Physics/astrophysics/radiation-and-observation/milne-eddington-absorption-line.md) | Srinivasan, Lectures 9 and 10 |
| Line formation with line scattering; curve of growth; Voigt profile | gap | Proposed definition and theorems: the Milne–Eddington equation with thermalization parameter, the equivalent-width integral and its linear, flat and square-root regimes. | Srinivasan, Lecture 9 |
| Distance–redshift relation: redshift, comoving and transverse comoving distance | reuse | Lean, Physlib (no graph article): [`redshift`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/Distances.lean#L101), [`comovingDistance`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/Distances.lean#L73), [`transverseComovingDistance`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/Distances.lean#L176) | — |
| Luminosity distance and the Hubble law to second order, d_L = (c/H₀)(z + ½(1 − q₀)z²) | planned | [The luminosity distance to second order in redshift](../../blueprint/roadmap/Physics/astrophysics/radiation-and-observation/luminosity-distance-to-second-order-in-redshift.md) | Visser, arXiv:gr-qc/0309109v4, Section 4 |
| Angular-diameter distance and Etherington reciprocity d_L = (1 + z)² d_A | gap | Proposed theorem: with d_A = a(t_e) S_K(χ), the two distances differ by exactly (1 + z)², and in the Einstein–de Sitter model d_A has its maximum at z = 5/4. | — |

## Galactic dynamics

| Topic | Status | Where it is stated | Sources |
|---|---|---|---|
| Newton's shell theorems; circular velocity v_c² = GM(<r)/r | planned | [Gravitational field and circular velocity of a spherical mass distribution](../../blueprint/roadmap/Physics/astrophysics/galactic-dynamics/circular-velocity-of-a-spherical-mass-distribution.md). Related existing articles cover a point mass and a uniform sphere only: [gradient of the point-mass potential](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/has-gradient-at-point-mass-potential.md), [uniform-sphere potentials match at the surface](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/uniform-sphere-potential-matches-at-surf.md). | Bovy, Sections 2.2 and 2.4 |
| Flat rotation curves and the singular isothermal sphere | planned | [A spherical system has a flat rotation curve exactly when its density falls as the inverse square of radius](../../blueprint/roadmap/Physics/astrophysics/galactic-dynamics/flat-rotation-curve-and-the-singular-isothermal-sphere.md) | Bovy, Section 2.4.5 |
| Rotation-curve mass degeneracy: disk versus sphere | planned, not ready | [The Mestel disk has a flat rotation curve](../../blueprint/roadmap/Physics/astrophysics/galactic-dynamics/mestel-disk.md); needs the Hankel-transform potential of razor-thin disks and two Bessel integrals | Bovy, Section 7.3.3.1 |
| Spherical Jeans equation, mass estimator, mass–anisotropy degeneracy | planned, not ready | [The spherical Jeans equation and the mass estimator](../../blueprint/roadmap/Physics/astrophysics/galactic-dynamics/spherical-jeans-equation-and-mass-estimator.md); needs the collisionless Boltzmann equation and the general Jeans equations | Bovy, Section 5.4 |
| Jeans instability, Jeans length and mass | planned | [Jeans instability of a uniform self-gravitating medium](../../blueprint/roadmap/Physics/astrophysics/galactic-dynamics/jeans-instability-of-a-uniform-medium.md) | MIT 8.902 Fall 2004 notes, Section 1.12 |
| Scalar virial theorem for a self-gravitating system | gap | Proposed theorem: for N point masses with bounded orbits, the long-time average of 2K + W tends to 0. | Bovy, Section 5.2 |
| Local stability of rotating disks (Toomre's criterion) | gap | Proposed theorem: the WKB dispersion relation of a thin fluid disk, (ω − mΩ)² = κ² − 2πGΣ|k| + c_s²k², is stable for all k iff c_sκ/(πGΣ) ≥ 1. | MIT 8.902 Fall 2004 notes, Section 1.12 |
| Dark-matter halo profiles (NFW) and rotation-curve decomposition | gap | Model definitions: the NFW density and its enclosed mass; fitting to measured curves is data analysis. | — |

## Gravitational lensing

| Topic | Status | Where it is stated | Sources |
|---|---|---|---|
| Thin-lens map, convergence, shear and magnification; weak-lensing limit | planned | [Magnification of a thin gravitational lens from its convergence and shear](../../blueprint/roadmap/Physics/astrophysics/gravitational-lensing/magnification-from-convergence-and-shear.md) | Narayan and Bartelmann, arXiv:astro-ph/9606001v2, Section 3.2 |
| Point-mass lens: Einstein radius, two images, microlensing magnification | planned | [Images and magnifications of a point-mass lens](../../blueprint/roadmap/Physics/astrophysics/gravitational-lensing/point-mass-lens.md) | Narayan and Bartelmann, Sections 2.1.4–2.1.5 |
| Singular-isothermal-sphere lens | planned | [Lensing by a singular isothermal sphere](../../blueprint/roadmap/Physics/astrophysics/gravitational-lensing/singular-isothermal-sphere-lens.md) | Narayan and Bartelmann, Section 3.1; Bovy, Section 15.1.3 |
| Deflection of light by a point mass, 4GM/(c²b) | gap | Proposed theorem: the weak-field deflection of a null geodesic in the Schwarzschild metric, to first order in GM/(c²b). | Narayan and Bartelmann, Section 2.1.1 |
| Fermat potential and time delays | gap | Proposed theorem: images are the stationary points of the time-delay function. | Narayan and Bartelmann, Section 3.3 |
| Mass-sheet degeneracy | gap | Proposed theorem: κ ↦ λκ + (1 − λ) with the source plane rescaled by λ, leaves image positions and magnification ratios unchanged. | — |

## Sources

- S. Srinivasan, *Stellar Atmospheres*, lecture notes, IRyA, Universidad Nacional Autónoma de México, 2020, [Lecture 05](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture05.pdf), [Lecture 9](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture09.pdf) and [Lecture 10](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture10.pdf).
- M. Visser, *Jerk, snap and the cosmological equation of state*, [arXiv:gr-qc/0309109v4](https://arxiv.org/abs/gr-qc/0309109v4).
- J. Bovy, *Dynamics and Astrophysics of Galaxies*, open online textbook, <https://galaxiesbook.org>.
- MIT OpenCourseWare, *8.902 Astrophysics II*, Fall 2004, [lecture notes](https://ocw.mit.edu/courses/8-902-astrophysics-ii-fall-2004/).
- R. Narayan and M. Bartelmann, *Lectures on Gravitational Lensing*, [arXiv:astro-ph/9606001v2](https://arxiv.org/abs/astro-ph/9606001v2).
