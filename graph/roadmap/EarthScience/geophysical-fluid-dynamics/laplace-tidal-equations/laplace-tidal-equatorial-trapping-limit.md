# Equatorial-trapping limit of Laplace's tidal equations

Longuet-Higgins (1968) states that in the fixed-wavenumber, large-Lamb-parameter limit of Laplace's tidal equation, the inverted Hough eigenvalue branches and rescaled equatorial modes match the long-wave inertia–gravity, mixed Rossby–gravity, Rossby, and Kelvin limits of Matsuno's equatorial $\beta$-plane spectrum.

Fix an integer zonal wavenumber $s \ge 1$ and let the Lamb parameter $\varepsilon \to +\infty$, introducing the stretched equatorial coordinate $\xi = \varepsilon^{1/4}\mu$. For each $\varepsilon > 0$, let $(\nu(\varepsilon), \Theta_\varepsilon)$ denote real-valued eigenpairs of [Laplace's tidal equation and Hough eigenvalue problem](laplace-tidal-equation-separation.md), where $\nu(\varepsilon)$ solves the inverted eigenvalue relation $\varepsilon_j(s, \nu(\varepsilon)) = \varepsilon$ with $\Theta_\varepsilon$ regular at $\mu = \pm 1$ and across $\mu = \pm\nu(\varepsilon)$. Define the associated dimensionless horizontal velocity amplitudes $(\hat{u}_\varepsilon, V_\varepsilon := i\hat{v}_\varepsilon)$ (velocity scaled by $g / (2\Omega a)$) from the horizontal momentum equations by

$$
\hat{u}_\varepsilon(\mu) = \frac{1}{\nu^2 - \mu^2}\left(\frac{s\nu}{\sqrt{1 - \mu^2}}\,\Theta_\varepsilon(\mu) + \mu\sqrt{1 - \mu^2}\,\Theta_\varepsilon'(\mu)\right), \qquad V_\varepsilon(\mu) = \frac{1}{\nu^2 - \mu^2}\left(\frac{s\mu}{\sqrt{1 - \mu^2}}\,\Theta_\varepsilon(\mu) + \nu\sqrt{1 - \mu^2}\,\Theta_\varepsilon'(\mu)\right),
$$

extended continuously across $\mu = \pm\nu$. Longuet-Higgins (1968, Section 8, pp. 547–556), with the comparison to Matsuno (1966, Section 3, eqs. (8)–(12)) and Gill (1982, Sections 11.5–11.6, pp. 435–447), states the following limits as $\varepsilon \to +\infty$ at fixed $s$:

1. **Inertia–gravity and mixed Rossby–gravity branches.** Longuet-Higgins (1968, Section 8) states that for each integer $n \ge 0$, there exist eigenvalue branches $\nu_\pm(\varepsilon)$ at fixed $s$ satisfying

    $$
    \nu_\pm(\varepsilon)\,\varepsilon^{1/4} \to \pm\sqrt{2n + 1} \qquad (\varepsilon \to \infty),
    $$

    where for $n = 0$ the positive branch is the eastward inertia–gravity mode ($\nu_+\varepsilon^{1/4} \to +1$) and the negative branch is the westward mixed Rossby–gravity (Yanai) mode ($\nu_-\varepsilon^{1/4} \to -1$).

2. **Planetary Rossby branches.** Longuet-Higgins (1968, Section 8) states that for each integer $n \ge 1$, there exists a westward planetary eigenvalue branch $\nu(\varepsilon)$ at fixed $s$ satisfying

    $$
    \nu(\varepsilon)\,\varepsilon^{1/2} \to -\frac{s}{2n + 1} \qquad (\varepsilon \to \infty).
    $$

3. **Equatorial Kelvin branch.** Longuet-Higgins (1968, Section 8) states that there exists an eastward eigenvalue branch $\nu(\varepsilon)$ at fixed $s$ satisfying

    $$
    \nu(\varepsilon)\,\varepsilon^{1/2} \to s \qquad (\varepsilon \to \infty).
    $$

    It further states that, normalized so that $\sup_{\mu \in (-1, 1)} |\Theta_\varepsilon(\mu)| = 1$ with $\Theta_\varepsilon(0) > 0$, to leading order in Longuet-Higgins's large-$\varepsilon$ asymptotics the rescaled height amplitude satisfies $\Theta_\varepsilon(\varepsilon^{-1/4}\xi) \to e^{-\xi^2/2}$ uniformly on compact subsets of $\mathbb{R}$ (the equatorial Kelvin Gaussian of [Matsuno equatorial wave spectrum and the equatorial Kelvin wave](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md)), while the dimensionless velocity ratio obeys $\sup_{\mu \in (-1, 1)} |V_\varepsilon(\mu)| / \sup_{\mu \in (-1, 1)} |\hat{u}_\varepsilon(\mu)| \to 0$.

4. **Hermite–Gaussian meridional structure.** Longuet-Higgins (1968, Section 8) states the following. For each meridional mode in items 1–2 of index $n \ge 0$, write $\psi_m(\xi) = H_m(\xi)\,e^{-\xi^2/2}$ ($m \ge 0$) for the Hermite–Gaussian eigenfunctions of [Matsuno equatorial wave spectrum and the equatorial Kelvin wave](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md) and set $\psi_{-1} := 0$. Normalized so that $\sup_{\mu \in (-1, 1)} |V_\varepsilon(\mu)| = 1$, and with the sign fixed for large $\varepsilon$ by $V_\varepsilon(0) > 0$ for even $n$ and $V_\varepsilon'(0) > 0$ for odd $n$, to leading order in Longuet-Higgins's large-$\varepsilon$ asymptotics the rescaled meridional velocity amplitude satisfies $V_\varepsilon(\varepsilon^{-1/4}\xi) \to c_n\,\psi_n(\xi)$ uniformly on compact subsets of $\mathbb{R}$ for a constant $c_n \neq 0$, and the corresponding leading-order rescaled height amplitude $\Theta_\varepsilon(\varepsilon^{-1/4}\xi)$ is a linear combination of $\psi_{n+1}(\xi)$ and $\psi_{n-1}(\xi)$ (so for $n = 0$ the height is a multiple of $\psi_1(\xi)$), matching the $\hat{k} = s\varepsilon^{-1/4} \to 0$ limits of Matsuno's equatorial $\beta$-plane dispersion relation $\hat{\omega}^2 - \hat{k}^2 - \hat{k}/\hat{\omega} = 2n + 1$.

## Depends on

- [Laplace's tidal equation and Hough eigenvalue problem](laplace-tidal-equation-separation.md)
- [Matsuno equatorial wave spectrum and the equatorial Kelvin wave](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md)

## Proof depends on

None.

## Sources

- M. S. Longuet-Higgins, *The eigenfunctions of Laplace's tidal equations over a sphere*, Philos. Trans. R. Soc. Lond. A 262(1132) (1968), 511–607, [DOI:10.1098/rsta.1968.0003](https://doi.org/10.1098/rsta.1968.0003), Section 8, pp. 547–556 (not read; unverified).
- T. Matsuno, *Quasi-geostrophic motions in the equatorial area*, J. Meteorol. Soc. Jpn. 44(1) (1966), 25–43, [DOI:10.2151/jmsj1965.44.1_25](https://doi.org/10.2151/jmsj1965.44.1_25), Section 3, eqs. (8)–(12) (not read; unverified).
- A. E. Gill, *Atmosphere–Ocean Dynamics*, Academic Press (1982), Sections 11.5–11.6, pp. 435–447 (not read; unverified).
