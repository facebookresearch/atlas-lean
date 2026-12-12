# Stillinger-Lovett Screening Sum Rules

In a conducting ionic fluid every ion is exactly screened: the charge of its surrounding cloud cancels its own charge, and the second moment of the charge correlations is fixed universally by the temperature and the solvent dielectric constant alone.

Consider an infinite-volume equilibrium state of the primitive model of an electrolyte with species $i=1,\dots,s$, charges $q_i\neq 0$, number densities $\rho_i>0$, temperature $T>0$, Boltzmann constant $k$, and pair potentials $u_{ij}(r)=q_iq_j/(\varepsilon r)$ for $r$ beyond a hard core (Gaussian units, solvent dielectric constant $\varepsilon\geq 1$). Assume bulk electroneutrality $\sum_i q_i\rho_i=0$, translation and rotation invariance, and let $h_{ij}(r)=g_{ij}(r)-1$ be the total pair correlation functions. Assume the state is conducting and clustering: $\int_{\mathbb{R}^3}(1+r^4)\lvert h_{ij}(r)\rvert\,d\mathbf{r}<\infty$ for all $i,j$, and the truncated three-body correlations are integrable with the weights needed to integrate the first Born-Green-Yvon equation by parts.

Then for every species $i$ the zeroth-moment (local electroneutrality) condition holds,

$$
q_i+\sum_{j=1}^{s}q_j\rho_j\int_{\mathbb{R}^3}h_{ij}(r)\,d\mathbf{r}=0,
$$

and the second-moment (Stillinger-Lovett) condition holds,

$$
\sum_{i,j=1}^{s}q_iq_j\rho_i\rho_j\int_{\mathbb{R}^3}r^2h_{ij}(r)\,d\mathbf{r}=-\frac{6\varepsilon kT}{4\pi}.
$$

Equivalently, with $\kappa_D^2=4\pi\sum_i\rho_iq_i^2/(\varepsilon kT)$ and the charge structure factor $S_{ZZ}(k)=\sum_i\rho_iq_i^2+\sum_{i,j}q_iq_j\rho_i\rho_j\hat h_{ij}(k)$, one has $S_{ZZ}(k)/\sum_i\rho_iq_i^2=k^2/\kappa_D^2+o(k^2)$ as $k\to 0$.

## Context

These sum rules express that an ionic conductor screens any internal or external charge perfectly, and they constrain every approximate liquid-state theory of electrolytes. The second-moment rule fixes the long-wavelength charge fluctuations and is used to test integral equations and simulations of ionic fluids and molten salts.

## Depends on

None.

## Proof depends on

None.

## Expansion

The zeroth-moment rule follows by integrating the first Born-Green-Yvon equation against the electrostatic force and using that a non-screened net charge would produce a field growing with distance, contradicting clustering. The second-moment rule follows from macroscopic electrostatics of the linear response: the charge density induced by a weak external potential $\phi^{\mathrm{ext}}$ is $-\beta S_{ZZ}(k)\hat\phi(k)$ with $\hat\phi$ the total potential, and perfect screening $1/\varepsilon(k)\to 0$ forces $S_{ZZ}(k)=\varepsilon kTk^2/(4\pi)+o(k^2)$. Expanding $\hat h_{ij}(k)=\int h_{ij}-\tfrac{k^2}{6}\int r^2h_{ij}+o(k^2)$, which uses the fourth-moment integrability, yields both moments. Needed prerequisites are the BGY hierarchy for the primitive model, existence of the infinite-volume state, Fourier expansion of radial integrable functions with finite moments, and the linear-response characterization of a conducting phase.

## Sources

- F. H. Stillinger and R. Lovett, General restriction on the distribution of ions in electrolytes, J. Chem. Phys. 49 (1968) 1991-1994. [doi:10.1063/1.1670358](https://doi.org/10.1063/1.1670358)
