# Equatorial-trapping limit of Laplace's tidal equations

In the large-Lamb-parameter equatorial limit of Laplace's tidal equation, the inverted Hough eigenfrequencies and rescaled meridional height profiles converge to Matsuno's equatorial $\beta$-plane dispersion relation and Hermite–Gaussian waveguide modes.

Fix a scaled zonal wavenumber $\hat{k} > 0$, let integer zonal wavenumbers $s \to \infty$ with Lamb parameter $\varepsilon_s = (s / \hat{k})^4 \to \infty$, and introduce the stretched equatorial coordinate $\xi = \varepsilon_s^{1/4}\mu$. For each $s$, let the eigenpairs $(\nu_s, \Theta_s)$ of [Laplace's tidal equation and Hough eigenvalue problem](laplace-tidal-equation-separation.md) at parameter $\varepsilon_s$ be given by inverting the eigenvalue branches $\varepsilon_j(s, \nu_s) = \varepsilon_s$ (with $\Theta_s$ regular at $\mu = \pm 1$). Then:

1. For every integer $n \ge 0$ and every real root $\hat{\omega} \neq 0$ of Matsuno's equatorial $\beta$-plane dispersion relation

    $$
    \hat{\omega}^2 - \hat{k}^2 - \frac{\hat{k}}{\hat{\omega}} = 2n + 1
    $$

    (excluding the spurious $n = 0$ root $\hat{\omega} = -\hat{k}$), as well as for the equatorial Kelvin root $\hat{\omega} = \hat{k}$, there exists a sequence of Hough eigenpairs $(\nu_s, \Theta_s)$ at $\varepsilon_s = (s/\hat{k})^4$ such that $\nu_s\,\varepsilon_s^{1/4} \to \hat{\omega}$ as $s \to \infty$ and, under suitable normalization, the rescaled height eigenfunctions $\Theta_s(\varepsilon_s^{-1/4}\xi)$ converge locally uniformly in $\xi \in \mathbb{R}$ to the corresponding Matsuno equatorial height eigenfunction (a Hermite–Gaussian combination in $\xi$ decaying like $e^{-\xi^2/2}$).

2. Conversely, if a sequence of Hough eigenpairs $(\nu_s, \Theta_s)$ at $\varepsilon_s = (s/\hat{k})^4$ has $\nu_s\,\varepsilon_s^{1/4} \to \hat{\omega} \in \mathbb{R} \setminus \{0\}$, then $\hat{\omega}$ is either the Kelvin root $\hat{k}$ or an admissible root of $\hat{\omega}^2 - \hat{k}^2 - \hat{k}/\hat{\omega} = 2n + 1$ for some $n \ge 0$.

3. In the fixed-$s$, large-$\varepsilon$ regime ($\varepsilon \to \infty$ at fixed integer $s \ge 1$, corresponding to $\hat{k} = s\varepsilon^{-1/4} \to 0$), the equatorially trapped branches obey the Longuet-Higgins asymptotics $\nu\,\varepsilon^{1/4} \to \pm\sqrt{2n+1}$ (inertia–gravity and mixed Rossby–gravity modes), $\nu\,\varepsilon^{1/2} \to -s/(2n+1)$ (planetary Rossby modes, $n \ge 1$), and $\nu\,\varepsilon^{1/2} \to s$ (Kelvin mode).

## Depends on

- [Laplace's tidal equation and Hough eigenvalue problem](laplace-tidal-equation-separation.md)

## Proof depends on

None.

## Sources

- T. Matsuno, *Quasi-geostrophic motions in the equatorial area*, J. Meteorol. Soc. Jpn. 44(1) (1966), 25–43, Section 3, eqs. (8)–(12), [DOI:10.2151/jmsj1965.44.1_25](https://doi.org/10.2151/jmsj1965.44.1_25).
- M. S. Longuet-Higgins, *The eigenfunctions of Laplace's tidal equations over a sphere*, Philos. Trans. R. Soc. Lond. A 262(1132) (1968), 511–607, Section 8 (fixed-$s$, large-$\varepsilon$ asymptotics), pp. 547–556, [DOI:10.1098/rsta.1968.0003](https://doi.org/10.1098/rsta.1968.0003).
- A. E. Gill, *Atmosphere–Ocean Dynamics*, Academic Press (1982), Sections 11.5–11.6, pp. 435–447.
