# Feynman–Kac formula for the generating function of chord currents

In the setting of the [fluctuation theorem for currents via Schnakenberg cycles](fluctuation-theorem-for-currents-via-schnakenberg-cycles-andrieux-gasp.md) (a finite nonempty state space $\Omega$, transition rates $W(\omega \to \omega')$, a spanning tree with chords $l$, the orientation numbers $s_l(\omega, \omega')$ and the tilted generator $L_\lambda$), let $(X_t)_{t \ge 0}$ be the continuous-time Markov chain with jump rates $W(\omega \to \omega')$, that is, the [rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) with these off-diagonal entries, started from a probability law $\nu$ on $\Omega$ (its [path law with a random start](../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/ctmc-path-measure.md)), and let $G_l(t)$ be the number of its jumps $a_l \to b_l$ minus the number of its jumps $b_l \to a_l$ in $[0, t]$. Then for every real $\lambda = (\lambda_l)_l$ and every $t \ge 0$

$$E_\nu\bigl[e^{-\lambda \cdot G(t)}\bigr] = \sum_{\omega_0, \omega'} \nu(\omega_0)\,\bigl(e^{t L_\lambda}\bigr)(\omega', \omega_0).$$

## Remarks

Andrieux and Gaspard (Section III, Eqs. (40)–(46)) derive it for the chord currents in the stationary state: the function $F_t(\omega) = E_\omega[e^{-\lambda \cdot G(t)}]$ satisfies $\frac{d}{dt} F_t = \hat L_\lambda F_t$ with $F_0 = 1$ (their Eq. (45)), where $\hat L_\lambda$ is the transpose of $L_\lambda$, and averaging over the stationary law gives their Eq. (46). Faggionato and Di Pietro (Section 5.1, Eqs. (5.1)–(5.2)) prove the analogous identity, $E_\nu[e^{-\sum_i \lambda_i W^{(i)}(t)}] = (\nu, e^{t\mathcal L_\lambda} \mathbf 1)$, for every initial distribution $\nu$ and the functionals $W^{(i)}$ of their Section 2, which add the weight $\ln\frac{k^{(i)}(\sigma,\sigma')}{k^{(i)}(\sigma',\sigma)}$ (their (2.3)) at each jump along an $i$-labelled edge, by expanding $E_\sigma[\,\cdot\,]$ over the first time interval $[0, \varepsilon]$ with the Markov property.

## Expansion

Statement prerequisites:

- [Schnakenberg Network](current-fluctuation-theorem/schnakenberg-network.md)
- [Increment](current-fluctuation-theorem/increment.md)
- [Tilted](current-fluctuation-theorem/tilted.md)
- [Rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path law of a finite continuous-time Markov chain with a random start](../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/ctmc-path-measure.md)

Proof prerequisites:

- [First step and remaining steps of the continuous-time chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-map-first.md)
- [First-jump decomposition](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path-eq-ite.md)
- [The clock of the continuous-time chain's step law is standard exponential](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-step-measure-map-snd.md)
- [Renewal integral against the standard exponential law](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/integral-exp-measure-renewal.md)

## Sources

- D. Andrieux and P. Gaspard, Fluctuation theorem for currents and Schnakenberg network theory, J. Stat. Phys. 127 (2007), 107–131, Section III, Eqs. (40)–(46). <https://arxiv.org/abs/cond-mat/0512254>
- A. Faggionato and D. Di Pietro, Gallavotti–Cohen-type symmetry related to cycle decompositions for Markov chains and biochemical applications, J. Stat. Phys. 143 (2011), 11–32, <https://doi.org/10.1007/s10955-011-0161-7>, Section 5.1, Eqs. (5.1)–(5.2), pp. 17–18 of arXiv:1009.4550v2.
