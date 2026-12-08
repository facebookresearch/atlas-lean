# Physical cosmology: from a spectral line to a distance

Two observers can agree on a galaxy's redshift and still quote different distances to it. What did they measure, which distance did they mean, and what expansion history did they assume? This upper-division course follows one light ray from emitter to observer to answer those questions.

**Prerequisites.** Use derivatives, definite integrals, separable differential equations, and the distinction between timelike and null intervals in special relativity. The [general relativity foundations route](../../blueprint/roadmap/Physics/physical-cosmology/general-relativity-foundations/README.md) supplies the geometric background; no variation of the gravitational action is required. [MIT 8.286, Lecture 5](https://ocw.mit.edu/courses/8-286-the-early-universe-fall-2013/resources/lecture-5-cosmological-redshift-and-the-dynamics-of-homogeneous-expansion/) sets the undergraduate starting point. [Tong, *Cosmology*, Chapter 1](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html) sets the progression from geometry to fluids to observations. The section links below support the individual steps.

## 1. From symmetry to a spectral shift

Homogeneity means no preferred point on a spatial slice; isotropy means no preferred direction about each point. The cosmological principle applies these symmetries to a *large-scale background*, not to the neighborhood of a star. In Friedmann–Lemaître–Robertson–Walker (FLRW) geometry the constant-curvature spatial metric is multiplied by a common scale factor:

$$
ds^2=-c^2dt^2+a(t)^2[d\chi^2+S_K(\chi)^2 d\Omega^2].
$$

Here $t$ is proper time for comoving clocks, $\chi$ is a comoving radial coordinate with units of length, and the dimensionless $a$ is normalized to one today. $S_K$ encodes the curvature of the spatial slices; $S_0(\chi)=\chi$. Symmetry gives the *form* of the metric, not flatness and not the function $a(t)$.

For successive wave crests on the same radial null path, the integral of $c\,dt/a(t)$ between the fixed comoving endpoints is unchanged. Varying the endpoints gives $\delta t_0/a(t_0)=\delta t_e/a(t_e)$. Since wavelength is proportional to the locally measured period, the observed ratio of a line's wavelength to its laboratory rest wavelength obeys

$$
1+z=\frac{\lambda_{\rm obs}}{\lambda_{\rm rest}}=\frac{a(t_0)}{a(t_e)}.
$$

The first equality defines a spectroscopic observable. The second interprets it for a comoving emitter and observer in the unperturbed model: peculiar velocities and local gravitational shifts are not background expansion. Read [Tong §§1.1.2–1.1.3](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS1.SSS2). **Check:** a line received at twice its rest wavelength fixes $a(t_e)=1/2$, not an emission time in years.

## 2. From a matter model to an expansion history

To turn that scale factor into a time, choose the sources of gravity. Let $\rho$ be mass-equivalent density, $p=w\rho c^2$ the pressure, and $H=\dot a/a$. Suppose the universe is flat, $\Lambda=0$, and a *single* separately conserved fluid has $\rho>0$ and constant $w$. The Friedmann and fluid equations are then

$$
H^2=\frac{8\pi G}{3}\rho,\qquad \dot\rho+3H(\rho+p/c^2)=0.
$$

Integrating $d\ln\rho=-3(1+w)d\ln a$ gives $\rho=\rho_0 a^{-3(1+w)}$. With $H_0>0$, the expanding root is $H=H_0a^{-3(1+w)/2}$. For dust ($w=0$) and radiation ($w=1/3$), integrate $\dot a=aH$ from a common choice of time origin at the Big Bang. In each model separately,

$$
\begin{array}{c|c|c|c}
 & \rho/\rho_0 & a(t) & H(z)/H_0 \\ \hline
\text{dust} & a^{-3} & (t/t_0)^{2/3} & (1+z)^{3/2} \\
\text{radiation} & a^{-4} & (t/t_0)^{1/2} & (1+z)^2
\end{array}
$$

Pressure matters even in a homogeneous universe. Doubling the scale factor dilutes dust by eight; radiation loses a further factor of two as each photon's energy redshifts. Read [Tong §§1.2.2–1.2.3](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS2.SSS2) and [§1.3.1](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS3.SSS1). The Atlas [Newtonian dust calculation](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/newtonian-derivation-of-the-friedmann-equation.md) recovers the dust evolution but does not supply the spacetime metric or a law of light propagation.

## 3. Three questions about one photon

- **When was it emitted?** Lookback time integrates $1/[(1+z)H(z)]$ over redshift. It is elapsed cosmic time, not a length.
- **How far apart are the comoving worldlines today?** Radial comoving distance integrates $c/H(z)$. Read the [two integrals side by side](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/lookback-time-and-radial-comoving-distance.md); their different weights explain why $c$ times the lookback time is smaller at positive redshift.
- **How faint does the source appear?** An isotropic source of calibrated bolometric luminosity $L$ and measured bolometric flux $F$ has $d_L=\sqrt{L/(4\pi F)}$. To *predict* this distance from redshift, multiply the transverse comoving distance by $1+z$. It equals $(1+z)D_C$ only for flat spatial slices. Contrast the [stellar distance modulus](../../blueprint/roadmap/Physics/astrophysics/stellar-observables/distance-modulus.md), which assumes transparent Euclidean propagation in a common passband. For the cosmological convention, see Hogg [§5](https://ned.ipac.caltech.edu/level5/Hogg/Hogg5.html) and [§7](https://ned.ipac.caltech.edu/level5/Hogg/Hogg7.html).

## 4. Worked capstone: test the tangent against the curve

Take the flat dust model from step 2, with $a(t_0)=1$, and follow the [worked luminosity-distance integral](../../blueprint/roadmap/Physics/physical-cosmology/expanding-universe/luminosity-distance-in-a-flat-dust-universe.md). It gives $H_0d_L/c=2[(1+z)-\sqrt{1+z}]$. Its slope at zero is one in these units, or $c/H_0$ in distance units. The [local astrophysics expansion](../../blueprint/roadmap/Physics/astrophysics/radiation-and-observation/luminosity-distance-to-second-order-in-redshift.md) gives the same tangent without assuming dust. Agreement at the origin does not identify the matter content.

![The dust luminosity distance above its small-redshift tangent: at redshift 3 the curves reach 4 and 3 respectively, in units of c/H₀.](examples/cosmology-distance-redshift.svg)

**Read the plot.** Both curves are calculations, not observations. At $z=3$, the scale factor at emission was $1/4$. In the dust model $H_0t_{\rm L}=\tfrac23[1-(1+z)^{-3/2}]=7/12$, while $H_0D_C/c=1$ and $H_0d_L/c=4$. The tangent gives 3, underestimating the luminosity distance by one quarter of its exact value. As a contrast, the radiation-only model with the *same* $H_0$ predicts $D_C=(c/H_0)z/(1+z)$, hence $d_L=(c/H_0)z$ at every redshift. The dashed line is a tangent for dust but an exact luminosity-distance law for that other idealized background.

**What would put an observed point on this plot?** Measure a line redshift and a flux; calibrate or standardize the source luminosity independently, correct for attenuation and passband effects, and convert to bolometric distance. Specifying $H_0$ sets the displayed distance unit. Merely converting a catalog redshift to distance with the dust formula and plotting it back cannot test the formula. [Tong §1.1.5](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS1.SSS5) explains the distance measurement; [§1.4.1, Figure 17](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS4.SSS1) compares predictions with supernova observations. Neither single-fluid curve is asserted to describe the real universe.

## What has a Lean proof?

Pinned Physlib defines [redshift and radial comoving distance](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/Distances.lean#L73-L109) and [proves the differential change of variables](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/Distances.lean#L125-L138). It also proves that the [dust](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/SpecificCases/EinsteinDeSitter.lean#L52-L67) and [radiation](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Cosmology/FLRW/SpecificCases/RadiationDominated.lean#L52-L67) models solve the Friedmann equations. These are conditional mathematical results. The two-integral comparison, the exact luminosity-distance capstone and the local distance series linked above are planned Atlas articles, not additional Lean proofs. A fit to observations would be a separate empirical exercise.
