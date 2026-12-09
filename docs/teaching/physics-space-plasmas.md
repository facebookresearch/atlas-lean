# From particle orbits to collective plasma waves

Why can two electrons in the same region of space call for different models? To predict the orbit of a single test electron in Earth's magnetic field, one can prescribe the field and ignore that electron's effect on it. To predict a wave in an electron gas, one cannot prescribe the current independently of the wave: the field moves the electrons, and their current enters Maxwell's equations.

This upper-division path assumes undergraduate electromagnetism and thermal physics, velocity integrals, vector calculus and complex plane waves. Its level and order follow [NTU PH3407, learning outcomes 2–4 and 6, course content 2–4 and 6](https://www.ntu.edu.sg/docs/librariesprovider123/obtl/pap/ph3407.pdf?sfvrsn=414cb0d6_8) and [UCLA EC ENGR M185 / Physics M122, senior-level course description](https://catalog.registrar.ucla.edu/course/2023/ecengrm185?siteYear=2023). The sources at each stop support the physics; the catalogs set the scope.

## 1. Follow one particle: what stays constant?

Start with the [charged-particle orbits](../../blueprint/roadmap/Physics/fields-electromagnetism/charged-particle-motion/README.md). For a nonrelativistic test particle with mass $m>0$, charge $q\ne0$, $E=0$ and a constant nonzero field $B$, the force $qv\times B$ does no work and has no component along $B$. Thus the kinetic energy and $v_\parallel$ are exact invariants. The perpendicular velocity rotates at angular frequency $|q||B|/m$; the particle's orbit projected perpendicular to $B$ has radius $r_L=m|v_\perp|/(|q||B|)$. Adding a constant perpendicular electric field gives the [crossed-field drift](../../blueprint/roadmap/Physics/fields-electromagnetism/charged-particle-motion/e-cross-b-drift.md), not a self-consistent plasma wave.

Now follow a particle along a slowly strengthening, static magnetic field in Earth's magnetosphere. Energy remains exact for $E=0$, but $v_\parallel$ need not stay constant. If the particle samples only a small fractional change of field in a gyroperiod and across a gyroradius, its magnetic moment $\mu=m|v_\perp|^2/(2|B|)$ is approximately conserved. Increasing $|B|$ then converts parallel kinetic energy to perpendicular kinetic energy; a particle can turn back when $v_\parallel$ reaches zero. This is magnetic mirroring, not a new exact invariant for arbitrary fields. See Fitzpatrick, [Motion in Uniform Fields](https://farside.ph.utexas.edu/teaching/plasma/lectures/node16.html), Eqs. (2.1)–(2.3); [Invariance of Magnetic Moment](https://farside.ph.utexas.edu/teaching/plasma/Plasmahtml/node20.html); and [Van Allen Radiation Belts](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node23.html), opening discussion.

## 2. Replace orbits by a fluid: what do the fields see?

Read [Velocity moments of a plasma species](../../blueprint/roadmap/Physics/fields-electromagnetism/space-plasma/species-velocity-moments.md); its $n,u,P$ refer to one species, indexed here by $s$. Counting particles gives $n_s$; weighting by velocity gives particle flux $n_s u_s$; weighting by *pairs of velocities relative to the mean* gives pressure. The first two moments supply charge and current. For example, equal densities of singly charged ions and electrons give zero net charge, but a moving electron population and resting ions give a nonzero current. Maxwell's source equations therefore distinguish two locally neutral populations with different relative flows.

To use a momentum-flux measurement, first [subtract the flux carried by bulk motion](../../blueprint/roadmap/Physics/fields-electromagnetism/space-plasma/bulk-and-centered-momentum-flux.md). For a finite table of velocities the [bin summary](../../blueprint/roadmap/Physics/fields-electromagnetism/space-plasma/finite-bin-pressure-summary.md) gives a direct calculation. The [two-block update](../../blueprint/roadmap/Physics/fields-electromagnetism/space-plasma/merging-velocity-bin-summaries.md) computes the same tensor without keeping all the bins. Two mono-velocity populations can each have zero pressure yet yield nonzero pressure together if their means differ.

With no particle sources, a species obeys $\partial_t n_s+\nabla\cdot(n_su_s)=0$. For smooth collisionless flow with $n_s>0$, the momentum equation is

$$
m_s n_s(\partial_t+u_s\cdot\nabla)u_s=q_s n_s(E+u_s\times B)-\nabla\cdot P_s.
$$

Here $P_s$ is the **centered** pressure tensor (Fitzpatrick's bold lowercase $\mathbf p_s$); his uppercase $\mathbf P_s$ also includes the bulk momentum flux. Taking moments has not supplied an evolution law for the pressure tensor: the next equation involves a third moment. Neglecting pressure is a **cold-fluid closure**, not a consequence of setting the collision rate to zero. Compare Fitzpatrick, [Moments of Kinetic Equation](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node47.html), Eqs. (4.35)–(4.38), and [Fluid Closure](https://farside.ph.utexas.edu/teaching/plasma/Plasmahtml/node52.html).

## 3. Perturb an equilibrium: which terms survive?

Use [First-order charge and current about a resting plasma](../../blueprint/roadmap/Physics/fields-electromagnetism/space-plasma/linearized-species-sources.md). With uniform electron density $n_0$, resting electrons, fixed neutralizing ions and no equilibrium fields, the current to first order is $J_1=-en_0u_1$. The perturbation magnetic force $u_1\times B_1$ is quadratic in amplitude; a nonzero *background* field would instead supply a first-order term $u_1\times B_0$. For a plane wave proportional to $e^{i(kz-\omega t)}$, the time and longitudinal derivatives become $-i\omega$ and $ik$. A nonzero wave amplitude must then solve a homogeneous linear algebra problem; the frequencies and wavenumbers admitting such a solution form the dispersion relation. See Fitzpatrick, [Plane Waves in Homogeneous Plasmas](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node63.html), Eqs. (5.1)–(5.11).

## 4. Worked capstone: a crest and a packet near the cutoff

Take the [free-electron transverse-wave law](../../blueprint/roadmap/Physics/fields-electromagnetism/electromagnetic-waves-in-matter/free-electron-plasma-dispersion.md) as input, not as something to derive a second time. The gas is uniform, cold, collisionless and unmagnetized, the positive background is fixed, and the wave is a small transverse perturbation. Keep the density, and hence $\omega_p>0$, fixed; $c>0$. On the positive-frequency, positive-wavenumber propagating branch,

$$
\omega(k)=\sqrt{\omega_p^2+c^2 k^2},\qquad k>0.
$$

A crest has constant $kz-\omega t$, so its speed is $v_p=\omega/k$. The [narrow-band packet](../../blueprint/roadmap/Physics/waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md) uses the slope instead. Differentiating the squared law gives $2\omega\,d\omega/dk=2c^2 k$. Consequently

$$
v_p=\frac{\omega}{k}>c,\qquad v_g=\frac{c^2k}{\omega}<c,\qquad v_p v_g=\frac{\omega}{k}\frac{c^2k}{\omega}=c^2.
$$

Both speeds are positive because $k>0$. Check an interior point: if $ck=3\omega_p/4$, then $\omega=5\omega_p/4$, so the crest moves at $5c/3$ and the envelope at $3c/5$ to first order in its bandwidth. Their product is $c^2$, not $c$.

**Contrast with the cutoff.** As $k\downarrow0$, $\omega\to\omega_p$, $v_g\to0$ and $v_p\to+\infty$. At $k=0$ the oscillation is spatially uniform: there are no successive crests to track, $\omega/k$ is undefined, and so is the product of speeds. The smooth positive-frequency branch extended to signed $k$ has derivative **zero** there; it is not the derivative that is undefined. Below cutoff, $0<\omega<\omega_p$ gives $k^2<0$, so there is no real propagating wavenumber on this branch.

A monochromatic crest is a phase label, not the arrival of a change. A modulation needs a band of wavenumbers; near a nonzero carrier its envelope moves at the group speed to first order, not at the phase speed. This does not identify every possible signal front with an envelope maximum. The diverging ratio at cutoff is no superluminal signal. Compare Fitzpatrick, [Electromagnetic Waves in Unmagnetized Plasmas](https://farside.ph.utexas.edu/teaching/315/Waveshtml/node75.html), Eqs. (9.27)–(9.34) and the discussion between (9.31) and (9.32).

**What would justify using the curve?** For a radio pulse crossing a patch of the ionosphere, density sets a *local* plasma frequency. Ask whether density varies little over a wavelength, whether collisions and electron gyromotion are slow compared with the wave, and whether ion motion and thermal corrections matter. The wavelength grows near cutoff, so local uniformity there deserves particular scrutiny. The algebraic identity above is exact for the stated law. Neither that identity nor a cutoff observed in a single spectrum establishes those assumptions for an actual layer. Fitzpatrick's [ionosphere example](https://farside.ph.utexas.edu/teaching/315/Waveshtml/node75.html) follows Eq. (9.53).

## Optional extension: keep the distribution

When velocity spread matters, two distributions with the same density and mean flow need not respond alike. Instead of closing the moment hierarchy, the collisionless Vlasov equation transports the distribution along particle trajectories in phase space. Coupling its charge and current moments back to Maxwell's equations gives a kinetic model, not a collection of independent orbits in prescribed fields. See Fitzpatrick, [Plasma Fluid Theory, Introduction](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node44.html), Eqs. (4.1)–(4.3). A kinetic dispersion calculation is not needed for the capstone.

## What the formal results cover

[Gauss's and Ampère's laws in pinned Physlib](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/ThreeDimension/MaxwellEquations.lean#L65-L84) are proved for the smooth potentials and currents satisfying the action hypotheses there. They do not specify an electron response. The [uniform-field helix](../../PhyslibExt/Electromagnetism/HelicalMotion.lean) is a stated, wanted theorem, not a completed proof. The crossed-field drift, species moments, first-order sources, free-electron dispersion and packet articles used here are planned Blueprint articles; the capstone is a worked model calculation, not a new Lean theorem or a measurement.
