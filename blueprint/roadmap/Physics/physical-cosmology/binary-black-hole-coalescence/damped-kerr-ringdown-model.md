# Damped Kerr ringdown model

After merger the signal is modelled as a sum of exponentially damped sinusoids whose frequencies and damping times are the quasi-normal-mode frequencies of the remnant Kerr black hole. Those scale inversely with the remnant mass at fixed spin, so the least-damped mode's frequency and quality factor determine mass and spin.

Let $G, c > 0$. A *ringdown model* with start time $t_0$ is a finite sum, for $t \ge t_0$,

$$
h(t) = \sum_{k} A_k\, e^{-(t - t_0)/\tau_k} \cos\big(2\pi f_k (t - t_0) + \varphi_k\big), \qquad h(t) = 0 \text{ for } t < t_0 ,
$$

with amplitudes $A_k \ge 0$, phases $\varphi_k$, frequencies $f_k > 0$ and damping times $\tau_k > 0$, the index $k$ running over mode labels $(\ell, m, n)$. It is a *Kerr ringdown* for a remnant of mass $M_f > 0$ and dimensionless spin $\chi_f \in [0, 1)$ when $2\pi f_k - i/\tau_k = \omega_{\ell m n}(M_f, \chi_f)$, the Kerr quasi-normal-mode frequencies, taken here as given functions satisfying the scaling law

$$
\frac{G M}{c^3}\, \omega_{\ell m n}(M, \chi) = \hat\omega_{\ell m n}(\chi) \quad \text{for all } M > 0 ,
$$

which reflects that Kerr metrics of equal spin parameter $\chi$ differ only by a constant rescaling. Write $Q_{\ell m n} = \pi f_{\ell m n} \tau_{\ell m n}$ for the quality factor.

1. At fixed $\chi$, $f_{\ell m n} \propto 1/M_f$ and $\tau_{\ell m n} \propto M_f$, and $Q_{\ell m n}$ depends on $\chi$ only.
2. For the least-damped mode $(2, 2, 0)$ the fits of Berti, Cardoso and Will,

    $$
    \frac{2\pi G M_f f_{220}}{c^3} \approx 1.5251 - 1.1568\,(1 - \chi_f)^{0.1292}, \qquad Q_{220} \approx 0.7000 + 1.4187\,(1 - \chi_f)^{-0.4990} ,
    $$

    reproduce the computed spectrum with maximum errors of $1.85\%$ and $0.88\%$ for $\chi_f \in [0, 0.99]$.

3. Within the fits, $Q_{220}$ is strictly increasing in $\chi_f$, so a measured pair $(f_{220}, \tau_{220})$ with $Q_{220} > 2.1187$ determines $\chi_f = 1 - \big((Q_{220} - 0.7000)/1.4187\big)^{-1/0.4990}$ and then $M_f$ from the frequency fit. Checking that a second mode agrees with the same $(M_f, \chi_f)$ is a consistency test of the Kerr hypothesis.
4. At $\chi_f = 0$ the fitted values $0.3683$ and $2.1187$ are within the stated errors of the computed Schwarzschild value $G M \omega_{220}/c^3 \approx 0.3737 - 0.0890\, i$, for which $Q = 0.3737/(2 \times 0.0890) \approx 2.10$.

The model describes linear perturbations of the remnant. Its start time, the number of modes and overtones kept, and the onset of validity after merger are modelling choices, not consequences of the definition.

## Depends on

None.

## Proof depends on

None.

## Expansion

This node is to be broken down. Part 1 follows from the scaling law. Part 3: $q_2 = 1.4187 > 0$ and $(1 - \chi)^{-0.4990}$ is increasing on $[0, 1)$, so the fit is invertible, with $Q(0) = 2.1187$. Part 4 compares numbers from the cited tables. The pages a good expansion adds, all belonging with the Kerr geometry and deferred to it: the Kerr metric and its homothety in $(M, a)$; the Teukolsky equation for spin-weight $-2$ perturbations and its separation into spheroidal angular and radial equations; the definition of quasi-normal modes by ingoing behaviour at the horizon and outgoing behaviour at infinity; and Leaver's continued-fraction characterization of the frequencies. The remnant mass and spin of a merger come from the [numerical-relativity coalescence problem](numerical-relativity-coalescence-problem.md) or from the [radiated energy balance](radiated-energy-and-remnant-mass-bound.md) together with spin estimates.

## Sources

- E. W. Leaver, "An analytic representation for the quasi-normal modes of Kerr black holes", *Proceedings of the Royal Society of London A* 402 (1985), 285–298. [doi:10.1098/rspa.1985.0119](https://doi.org/10.1098/rspa.1985.0119)
- F. Echeverria, "Gravitational-wave measurements of the mass and angular momentum of a black hole", *Physical Review D* 40 (1989), 3194–3203. [doi:10.1103/PhysRevD.40.3194](https://doi.org/10.1103/PhysRevD.40.3194)
- E. Berti, V. Cardoso and C. M. Will, "Gravitational-wave spectroscopy of massive black holes with the space interferometer LISA", *Physical Review D* 73 (2006), 064030, eq. (2.1), Appendix E (eqs. (E1), (E2), Table VIII). [doi:10.1103/PhysRevD.73.064030](https://doi.org/10.1103/PhysRevD.73.064030)
- E. Berti, V. Cardoso and A. O. Starinets, "Quasinormal modes of black holes and black branes", *Classical and Quantum Gravity* 26 (2009), 163001. [doi:10.1088/0264-9381/26/16/163001](https://doi.org/10.1088/0264-9381/26/16/163001)
