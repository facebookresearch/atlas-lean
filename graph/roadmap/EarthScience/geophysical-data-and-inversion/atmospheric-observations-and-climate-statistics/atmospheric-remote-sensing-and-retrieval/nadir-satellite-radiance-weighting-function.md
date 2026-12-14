# Nadir satellite thermal radiance weighting function and convex normalization

Over a black surface, the nadir thermal radiance leaving a plane-parallel, nonscattering atmosphere with continuous absorption is a convex combination of surface and atmospheric Planck radiances, weighted by the transmittance derivative $W_\nu(z) = d\mathcal{T}_\nu/dz \ge 0$, and $\mathcal{T}_\nu(0) + \int_0^\infty W_\nu\,dz = 1$.

**Setting.** Fix a wavenumber $\nu > 0$ and measure altitude $z \in [0, \infty)$ upward from the surface $z = 0$. Assume:

- the atmosphere is plane-parallel, horizontally homogeneous, in local thermodynamic equilibrium, and does not scatter at $\nu$;
- the volume absorption coefficient $k_\nu \colon [0, \infty) \to [0, \infty)$ (units of inverse length) is continuous with finite column integral $\tau_\nu(0) = \int_0^\infty k_\nu(z)\,dz < \infty$;
- the temperature profile $T \colon [0, \infty) \to (0, \infty)$ is continuous and bounded, and the surface is a blackbody (emissivity $1$) at temperature $T_s > 0$;
- the sensor looks straight down from above the atmosphere (zenith cosine $\mu = 1$); a black surface reflects nothing, so the upward beam starts as surface emission.

Let $B_\nu(T)$ be the Planck function. For $0 \le z \le L$ let $\tau_\nu(z, L) = \int_z^L k_\nu(x)\,dx$ be the [optical depth](../../../atmosphere-and-climate/optical-depth-and-transmission/optical-depth.md) of the layer from $z$ to $L$, let $\tau_\nu(z) = \lim_{L \to \infty} \tau_\nu(z, L)$, and let $\mathcal{T}_\nu(z) = e^{-\tau_\nu(z)}$ be the transmittance from level $z$ to space.

**Theorem.** The weighting function

$$
W_\nu(z) = \frac{d\mathcal{T}_\nu}{dz}(z) = k_\nu(z)\,\mathcal{T}_\nu(z) \ge 0
$$

is continuous and integrable on $[0, \infty)$, and the upwelling radiance $I_\nu(L)$ at height $L$ has a limit at the top of the atmosphere,

$$
I_\nu(\infty) = \lim_{L \to \infty} I_\nu(L) = B_\nu(T_s)\,\mathcal{T}_\nu(0) + \int_0^\infty B_\nu\bigl(T(z)\bigr)\,W_\nu(z)\,dz .
$$

The weights obey the exact normalization

$$
\mathcal{T}_\nu(0) + \int_0^\infty W_\nu(z)\,dz = 1 ,
$$

so $I_\nu(\infty)$ is a convex combination of Planck radiances. In particular $\min\{B_\nu(T_s), \inf_z B_\nu(T(z))\} \le I_\nu(\infty) \le \max\{B_\nu(T_s), \sup_z B_\nu(T(z))\}$ and $I_\nu(\infty) > 0$; because $B_\nu$ is strictly increasing in temperature, the brightness temperature $B_\nu^{-1}(I_\nu(\infty))$ lies between the infimum and supremum of the temperatures involved.

**Proof.** On each finite height interval the upward radiance obeys the Schwarzschild equation $dI_\nu/dz = -k_\nu(z) I_\nu + k_\nu(z) B_\nu(T(z))$ with $I_\nu(0) = B_\nu(T_s)$; absorption and source $k_\nu B_\nu(T)$ are continuous (extend $k_\nu$ and $T$ to negative heights by their values at $z = 0$), so the [explicit solution](../../../atmosphere-and-climate/radiative-transfer-without-scattering/explicit-form.md) gives, for every $L \ge 0$,

$$
I_\nu(L) = B_\nu(T_s)\,e^{-\tau_\nu(0, L)} + \int_0^L B_\nu\bigl(T(z)\bigr)\,k_\nu(z)\,e^{-\tau_\nu(z, L)}\,dz .
$$

As $L \to \infty$, $\tau_\nu(z, L) \to \tau_\nu(z)$ for every $z$; the integrand is dominated by $\sup_z B_\nu(T(z))\,k_\nu(z)$, which is integrable because $T$ is bounded and $\int_0^\infty k_\nu < \infty$, so dominated convergence gives the displayed limit. Since $\tau_\nu(z) = \tau_\nu(0) - \int_0^z k_\nu$ with $k_\nu$ continuous, $\mathcal{T}_\nu$ is continuously differentiable with derivative $k_\nu \mathcal{T}_\nu \ge 0$, is nondecreasing, and tends to $1$ as $z \to \infty$; the fundamental theorem of calculus then gives $\int_0^\infty W_\nu\,dz = 1 - \mathcal{T}_\nu(0)$.

**Boundary cases.** If $\tau_\nu(0) = 0$, continuity and nonnegativity force $k_\nu \equiv 0$, so $W_\nu \equiv 0$ and $I_\nu(\infty) = B_\nu(T_s)$ (a transparent window). As $\tau_\nu(0) \to \infty$ the surface term $\mathcal{T}_\nu(0) \to 0$ and all weight moves into the atmosphere. At an off-nadir zenith cosine $\mu \in (0, 1)$ the same statement holds with every optical depth divided by $\mu$.

## Depends on

- [Explicit solution of the nonscattering transfer equation](../../../atmosphere-and-climate/radiative-transfer-without-scattering/explicit-form.md)
- [Optical depth of an absorbing layer](../../../atmosphere-and-climate/optical-depth-and-transmission/optical-depth.md)

## Proof depends on

- [Explicit solution of the nonscattering transfer equation](../../../atmosphere-and-climate/radiative-transfer-without-scattering/explicit-form.md)
- [Optical depth of an absorbing layer](../../../atmosphere-and-climate/optical-depth-and-transmission/optical-depth.md)

## Sources

- C. D. Rodgers, Inverse Methods for Atmospheric Sounding: Theory and Practice, World Scientific (2000), Chapter 1, [DOI:10.1142/3171](https://doi.org/10.1142/3171)
- G. W. Petty, A First Course in Atmospheric Radiation, 2nd ed., Sundog Publishing (2006), Sections 8.1–8.2 (Schwarzschild transfer) and Section 8.3.2 (satellite retrieval of temperature profiles)
