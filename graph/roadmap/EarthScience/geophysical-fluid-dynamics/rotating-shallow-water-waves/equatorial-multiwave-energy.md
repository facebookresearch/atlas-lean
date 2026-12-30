# Energy of an equatorial Kelvin wave coupled to dispersive modes

In the reduced model for topographic resonance, let $K(\theta,\tau)$ be the real [equatorial Kelvin wave](equatorial-beta-plane-kelvin-and-matsuno-waves.md) amplitude, $2\pi$-periodic in phase $\theta$, and let $R_j(\tau)\in\mathbb C$ be the amplitudes of $m\ge 1$ dispersive modes, indexed by integers $1\le j\le m$. Here $m$ is an integer and $\tau$ is slow time. Write

$$
\widehat K(j,\tau)=\frac{1}{2\pi}\int_0^{2\pi}K(\theta,\tau)e^{-ij\theta}\,d\theta,
$$

with $i^2=-1$. For real coupling constants $\gamma_j$, suppose the amplitudes solve

$$
\begin{aligned}
\partial_\tau K+\partial_\theta(K^2/2)
 &=\sum_{j=1}^m\gamma_j\big(R_j e^{ij\theta}+\overline{R_j}e^{-ij\theta}\big),\\
\frac{dR_j}{d\tau}&=-\gamma_j\widehat K(j,\tau)\quad(1\le j\le m),
\end{aligned}
$$

where the bar denotes complex conjugation. On every interval on which the solution is smooth, the total energy

$$
E(\tau)=\int_0^{2\pi}\frac{K(\theta,\tau)^2}{2}\,d\theta
 +2\pi\sum_{j=1}^m |R_j(\tau)|^2
$$

is constant.

## Depends on

None.

## Proof depends on

- [Oriented integral balance law](../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/continuum-balances/has-deriv-at-integral-of-local-conservat.md) on one period, with density $K^2/2$ and flux $K^3/3$.
- [Derivative of the squared norm](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md) on $\mathbb C$ viewed as a real inner product space.
- [Fréchet derivative of a composition](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md) for the dependence of $|R_j|^2$ on slow time.

## Remarks

The source's claims beyond the statement above. In the first baroclinic example, the Kelvin wave couples through topography to a Rossby mode at its first harmonic and to Yanai modes at its second and fourth harmonics (§2d, p. 4122, (2.15)).

## Sources

- A. J. Majda, R. R. Rosales, E. G. Tabak and C. V. Turner, [*Interaction of Large-Scale Equatorial Waves and Dispersion of Kelvin Waves through Topographic Resonances*](https://math.nyu.edu/inmemoriam/majda/pdfFiles/JAS%201999%20Majda%20Tabak%20Rosales%20Turner.pdf), Journal of the Atmospheric Sciences 56 (1999), pp. 4120–4123. Sections 2b–2c give the Kelvin harmonics and the $2\pi$ phase convention, especially the paragraph after (2.14). Section 2d, (2.15), gives the Rossby and Yanai example. The amplitudes $K,R_j$, slow time $\tau$ and real couplings $\gamma_j$ here are those of §3, (3.1)–(3.2), p. 4122, without further rescaling. The integral defining $\widehat K$ makes explicit the coefficient convention in the calculation before (3.4), p. 4123. Section 3a, (3.4)–(3.5), gives the smoothness qualification and the multiwave energy, including the factor $2\pi$ on the modal sum.
