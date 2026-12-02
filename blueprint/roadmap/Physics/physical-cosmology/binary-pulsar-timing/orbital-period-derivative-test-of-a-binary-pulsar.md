# Orbital-period-derivative test of a binary pulsar

The orbital-period-derivative test compares a binary pulsar's measured orbital decay, corrected for the relative acceleration of the pulsar and the Sun, with the decay that quadrupole radiation predicts from the timing parameters. For PSR B1913+16 the published ratio is $0.9983 \pm 0.0016$. This is an observational comparison, not a theorem.

Let $G, c > 0$ and $T_\odot = G M_\odot / c^3$. For a binary with pulsar mass $m_1 > 0$ and companion mass $m_2 > 0$ (in solar masses), orbital period $P_b > 0$ and eccentricity $e \in [0, 1)$, define the *radiative prediction*

$$
\dot P_b^{\mathrm{GR}}(m_1, m_2, P_b, e) = -\frac{192\pi}{5}\, T_\odot^{5/3} \Big(\frac{P_b}{2\pi}\Big)^{-5/3} f(e)\, \frac{m_1 m_2}{(m_1 + m_2)^{1/3}} ,
$$

the period derivative of the [orbital decay of an eccentric binary](orbital-decay-of-an-eccentric-binary.md). For a measured derivative $\dot P_b^{\mathrm{obs}}$ and a kinematic correction $\dot P_b^{\mathrm{gal}}$, define the *intrinsic derivative* and the *test ratio*

$$
\dot P_b^{\mathrm{intr}} = \dot P_b^{\mathrm{obs}} - \dot P_b^{\mathrm{gal}}, \qquad R = \frac{\dot P_b^{\mathrm{intr}}}{\dot P_b^{\mathrm{GR}}} .
$$

The kinematic correction is $\dot P_b^{\mathrm{gal}} = P_b \big( \hat n \cdot (\vec a_{\mathrm{psr}} - \vec a_\odot)/c + \mu^2 d / c \big)$, where $\hat n$ is the unit vector from the Sun to the pulsar, $\vec a_{\mathrm{psr}} - \vec a_\odot$ the difference of their accelerations in the Galactic potential, $\mu$ the proper motion and $d$ the distance. The second term is the Shklovskii effect of transverse motion. All of $\dot P_b$ are dimensionless (seconds per second).

1. $\dot P_b^{\mathrm{GR}} < 0$ on its domain, and it is homogeneous of degree $5/3$ in $(m_1, m_2)$ at fixed $(P_b, e)$.
2. $R$ depends on the masses only through $\dot P_b^{\mathrm{GR}}$. In the timing model the masses are derived from the periastron advance $\langle\dot\omega\rangle$ and the Einstein delay $\gamma$, whose general-relativistic values are

    $$
    \langle\dot\omega\rangle = 3\, T_\odot^{2/3} \Big(\frac{P_b}{2\pi}\Big)^{-5/3} \frac{(m_1 + m_2)^{2/3}}{1 - e^2}, \qquad \gamma = T_\odot^{2/3} \Big(\frac{P_b}{2\pi}\Big)^{1/3} e\, \frac{m_2 (m_1 + 2 m_2)}{(m_1 + m_2)^{4/3}} .
    $$

    For $0 < e < 1$ these determine $(m_1, m_2)$: $\langle\dot\omega\rangle$ fixes $m_1 + m_2$, and at fixed $m_1 + m_2$, $\gamma$ is strictly increasing in $m_2$. So for $0 < e < 1$, $\dot P_b^{\mathrm{GR}}$ is a function of $(P_b, e, \langle\dot\omega\rangle, \gamma)$. At $e = 0$, $\gamma$ vanishes identically and $\langle\dot\omega\rangle$ fixes only $m_1 + m_2$, so the masses and $\dot P_b^{\mathrm{GR}}$ are not determined by these inputs: at the same $P_b$, $(m_1, m_2) = (2, 2)$ and $(3, 1)$ give the same four inputs and values of $\dot P_b^{\mathrm{GR}}$ in the ratio $4 : 3$. $R = 1$ is the radiative prediction of general relativity at this order.

**Example (PSR B1913+16).** Weisberg and Huang report, from 9257 times of arrival over thirty-five years, $P_b = 0.322997448918(3)$ d, $e = 0.6171340(4)$, $\langle\dot\omega\rangle = 4.226585(4)$ deg/yr, $\gamma = 0.004307(4)$ s and $\dot P_b^{\mathrm{obs}} = -2.423(1) \times 10^{-12}$, with $T_\odot = 4.925490947\ \mu$s. Their kinematic correction, from the Galactic parameters $R_0 = 8.34 \pm 0.16$ kpc and $\Theta_0 = 240 \pm 8$ km/s, a published distance estimate and the measured proper motion ($\mu_\alpha = -1.23(4)$, $\mu_\delta = -0.83(4)$ mas/yr), is $\dot P_b^{\mathrm{gal}} = -(0.025 \pm 0.004) \times 10^{-12}$; it is dominated by the Galactic-acceleration term, the Shklovskii term being only $1.5 \times 10^{-16}\,(d/\mathrm{kpc})$ for this proper motion. Hence $\dot P_b^{\mathrm{intr}} = -(2.398 \pm 0.004) \times 10^{-12}$, with the uncertainty set mainly by the distance.

- Solving the post-Keplerian relations for $\langle\dot\omega\rangle$ and $\gamma$ gives $M = 2.82836\, M_\odot$, $m_1 = 1.43786\, M_\odot$ and $m_2 = 1.39050\, M_\odot$ (published: $1.438 \pm 0.001$ and $1.390 \pm 0.001$). With $f(e) = 11.857$ this reproduces the published prediction $\dot P_b^{\mathrm{GR}} = -2.40263 \times 10^{-12}$. Varying $\gamma$ by its standard error moves it by about $5.5 \times 10^{-17}$ ($5.4 \times 10^{-17}$ upward and $5.6 \times 10^{-17}$ downward), matching the published $\pm 0.00005 \times 10^{-12}$; the masses' errors are almost perfectly anticorrelated, which is why the prediction is far more precise than the masses.
- With the tabulated, rounded values, $R = 2.398/2.40263 = 0.9981 \pm 0.0017$. The published $0.9983 \pm 0.0016$ uses unrounded inputs; the difference is within the rounding of the last quoted digits of $\dot P_b^{\mathrm{obs}}$ and $\dot P_b^{\mathrm{gal}}$.
- *Circular limit*: the same masses and $P_b$ with $e = 0$ give $-2.03 \times 10^{-13}$, so the eccentricity accounts for a factor $f(e) \approx 11.9$ in the observed decay.

This is evidence for gravitational radiation reaction, inferred from the orbit, not a detection of gravitational waves: no wave is observed at the Earth, the second orbital harmonic, $2/P_b\simeq 7\times10^{-5}$ Hz, lies far below ground-based detector bands, and the test checks the energy loss at quadrupole order. The ratio depends on the Galactic model and distance through $\dot P_b^{\mathrm{gal}}$, and on the assumption that no other effect (mass loss, tidal dissipation, a third body) changes $P_b$ at this level.

## Depends on

- [Orbital decay of an eccentric binary by gravitational radiation](orbital-decay-of-an-eccentric-binary.md): the period-derivative formula that defines the radiative prediction

## Proof depends on

- [Orbital decay of an eccentric binary by gravitational radiation](orbital-decay-of-an-eccentric-binary.md): the sign and homogeneity of the period derivative in part 1

## Expansion

Parts 1 and 2 are read off the formula and the cited timing relations. The example is a numerical evaluation, not a proof, and the node is to be refined before it is a task. A good expansion adds: the post-Keplerian relations of part 2 as their own pages, with the mass solution for $0 < e < 1$ as a lemma; the Damour–Taylor kinematic correction as a definition with its Galactic-model inputs; typed units; and interval enclosures of $R$ from the published uncertainties, with a statement that joint uncertainties need the published covariance.

## Sources

- R. A. Hulse and J. H. Taylor, "Discovery of a pulsar in a binary system", *The Astrophysical Journal* 195 (1975), L51. [doi:10.1086/181708](https://doi.org/10.1086/181708)
- J. H. Taylor and J. M. Weisberg, "A new test of general relativity: Gravitational radiation and the binary pulsar PSR 1913+16", *The Astrophysical Journal* 253 (1982), 908. [doi:10.1086/159690](https://doi.org/10.1086/159690)
- T. Damour and J. H. Taylor, "On the orbital period change of the binary pulsar PSR 1913+16", *The Astrophysical Journal* 366 (1991), 501 (the kinematic correction). [doi:10.1086/169585](https://doi.org/10.1086/169585)
- J. M. Weisberg and Y. Huang, "Relativistic Measurements from Timing the Binary Pulsar PSR B1913+16", *The Astrophysical Journal* 829 (2016), 55, Tables 1 and 2, §§4.1, 4.3 and 5.1, eqs. (15), (16), (17), (22), (23) (pp. 5–8 of [arXiv:1606.02744v1](https://arxiv.org/abs/1606.02744v1)); eq. (17) carries the factor $e$ and eq. (16) depends on the masses only through $m_1 + m_2$. [doi:10.3847/0004-637X/829/1/55](https://doi.org/10.3847/0004-637X/829/1/55)
- M. J. Reid et al., "Trigonometric Parallaxes of High Mass Star Forming Regions: The Structure and Kinematics of the Milky Way", *The Astrophysical Journal* 783 (2014), 130 (the Galactic parameters used in the correction). [doi:10.1088/0004-637X/783/2/130](https://doi.org/10.1088/0004-637X/783/2/130)
