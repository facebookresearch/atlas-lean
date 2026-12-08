# Electronic models in solids

Mott's three-dimensional variable-range hopping estimate, stated as the exact optimization
of its idealized model.

The model takes a localization length `ξ > 0`, a constant density of states `N > 0` near the
Fermi energy (no Coulomb gap), and a Boltzmann constant `k > 0`. The available energy spacing
within a sphere of radius `R > 0` is `W R = 3 / (4 * π * R ^ 3 * N)` (lecture Eq. (6)), and at
temperature `T > 0` the dimensionless hop factor is
`hop R T = exp (-2 * R / ξ) * exp (-W R / (k * T))` (lecture Eq. (5)).

There exist positive numerical constants `cR` and `cT`, independent of the material parameters
and of temperature, such that a positive characteristic temperature `T₀` satisfies
`k * T₀ = cT / (N * ξ ^ 3)` (lecture Eq. (9), up to the model-dependent numerical factor `cT`).
At every positive temperature the hop factor attains its maximum over `R > 0` at a radius
`Rbar = cR * (ξ / (N * k * T)) ^ (1 / 4)` (lecture Eq. (7)), and scaling that optimal factor by
a conductance scale `Gstar` gives `Gstar * exp (-(T₀ / T) ^ (1 / 4))` (lecture Eq. (8) for the
idealized estimate). Real powers are used. `Gstar` and the modeled conductance are numerical
values in the same fixed conductance unit; the optimization concerns the dimensionless hop
factor, independently of the choice of that unit.

Scope. This declaration asserts only exact consequences of the displayed idealized estimate.
The page's approximate law for a measured conductance in strongly disordered systems at low
temperature is not asserted here: no measured conductance, empirical error tolerance, or
low-temperature cutoff appears, and the statement does not require any measurement to obey the
formula. Approximate constancy of the density of states near the Fermi energy is represented by
the constant parameter `N`. The exact values of the numerical constants are not specified; they
are specific to the estimate rather than universal experimental prefactors.

Sources. P. A. Lee, *8.512 Theory of Solids II*, MIT OpenCourseWare (Spring 2009), Lecture 8,
"Mott's Variable Range Hopping", pp. 1–2, Eqs. (5)–(9),
https://ocw.mit.edu/courses/8-512-theory-of-solids-ii-spring-2009/9466f80d96d2a7c69af5e72b69d78539_MIT8_512s09_lec08.pdf.
Remarks (experimental context, not asserted): G. Skorupskii et al., *Annals of the New York
Academy of Sciences* 1518, 226–230 (2022), https://doi.org/10.1111/nyas.14906, the 3D Mott fit
of pellet conductivity; L. S. Xie, G. Skorupskii and M. Dincă, *Chemical Reviews* 120,
8536–8580 (2020), §3.2.1.1, https://doi.org/10.1021/acs.chemrev.9b00766, thin-film transport
with Mott variable-range hopping behaviour below 200 K.
