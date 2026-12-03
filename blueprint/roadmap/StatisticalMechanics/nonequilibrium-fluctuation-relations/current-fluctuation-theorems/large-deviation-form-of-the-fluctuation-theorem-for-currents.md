# Large-deviation form of the fluctuation theorem for currents

In the setting of the [fluctuation theorem for currents via Schnakenberg cycles](fluctuation-theorem-for-currents-via-schnakenberg-cycles-andrieux-gasp.md) (a finite nonempty state space, transition rates $W$, a spanning tree with chords $l$, the affinities $\mathcal A_l$ and the generating function $Q$), let $(X_t)_{t \ge 0}$ be the continuous-time Markov chain with the [rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) $W$, started from any probability law $\nu$ on the state space (its [path law with a random start](../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/ctmc-path-measure.md)), and let $G_l(t)$ be the number of its jumps $a_l \to b_l$ minus the number of its jumps $b_l \to a_l$ in $[0, t]$. Then the laws of the time-averaged chord currents $G(n)/n$, $n \ge 1$, satisfy the [large deviation principle](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldp.md) on $\mathbb R^{\text{chords}}$ at speed $n$ with the rate function $H$, the [Legendre transform of $Q$](current-fluctuation-theorem/h.md), $H(\alpha) = \sup_\lambda\,[Q(\lambda) - \lambda \cdot \alpha]$.

## Remarks

Andrieux and Gaspard (Section III, Eqs. (68)–(74)) state it in the stationary state, for the macroscopic currents of their Eq. (68), chord currents grouped by mechanism, of which single chords are the case of one chord per group: the decay rate of the probability that the time-averaged currents take given values is $H$ (Eq. (71)), the maximum of $Q(\lambda) - \lambda \cdot \alpha$ over $\lambda$ (Eq. (72)); the symmetry $Q(\lambda) = Q(\mathcal A - \lambda)$ then gives $H(-\alpha) - H(\alpha) = \mathcal A \cdot \alpha$ (Eq. (73)), the [Legendre-transform symmetry](current-fluctuation-theorem/h-neg.md), and equivalently, in their words, the probabilities that the currents lie near $\alpha$ and near $-\alpha$ have ratio $e^{\mathcal A \cdot \alpha\, t}$ as $t \to \infty$ (Eq. (74)). They give no proof of Eqs. (71)–(72), and they state Eq. (74) without the conditions on where $H$ is finite that a limit statement needs. Faggionato and Di Pietro (Section 2, Theorem 2.1 and the paragraph after it; Section 3.1, Fact 3.3) prove, for every initial distribution, that the limit defining $Q$ exists and does not depend on it, and state the large deviation principle with the Legendre transform as rate function, independent of the initial distribution, for the functionals of their Section 2. Bertini, Faggionato and Gabrielli (Theorem 9.4) prove a large deviation principle for the currents along the chords of a fundamental basis, with the symmetry $I_c(a) = I_c(-a) - \sum_k a_k \mathcal A(C_k)$ (their Eq. (9.17)). The sources take real times $t \to \infty$; the statement takes integer times $n$, which the principle at real times implies.

## Depends on

- [Fluctuation theorem for currents via Schnakenberg cycles](fluctuation-theorem-for-currents-via-schnakenberg-cycles-andrieux-gasp.md)
- [Rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path law of a finite continuous-time Markov chain with a random start](../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/ctmc-path-measure.md)
- [Large deviation principle](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldp.md)
- [Legendre transform of Q](current-fluctuation-theorem/h.md)

## Proof depends on

- [Feynman–Kac formula for the generating function of chord currents](feynman-kac-formula-for-the-generating-function-of-chord-currents.md)
- [Perron–Frobenius theorem](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)
- [Gärtner–Ellis theorem](../../../Probability/large-deviations/satisfies-ldp-of-tendsto-scaled-cgf.md)

## Expansion

By the [Feynman–Kac formula](feynman-kac-formula-for-the-generating-function-of-chord-currents.md), $\frac1n \log E_\nu[e^{\theta \cdot G(n)}] = \frac1n \log \sum \nu(\omega_0)(e^{n L_{-\theta}})(\omega', \omega_0) \to -Q(-\theta)$ for every $\theta$. The tilted generator $L_{-\theta}$ has nonnegative off-diagonal entries and is irreducible, as the chain is, so by Perron–Frobenius, applied to $L_{-\theta} + cI$ for large $c$, $-Q(-\theta)$ is a simple eigenvalue; by the implicit function theorem it depends analytically on $\theta$, so the limit is finite and differentiable, and the Gärtner–Ellis theorem gives the principle with rate function $\sup_\theta[\theta \cdot \alpha + Q(-\theta)] = H(\alpha)$.

## Sources

- D. Andrieux and P. Gaspard, Fluctuation theorem for currents and Schnakenberg network theory, J. Stat. Phys. 127 (2007), 107–131, Section III, Eqs. (68)–(74). <https://arxiv.org/abs/cond-mat/0512254>
- A. Faggionato and D. Di Pietro, Gallavotti–Cohen-type symmetry related to cycle decompositions for Markov chains and biochemical applications, J. Stat. Phys. 143 (2011), 11–32, <https://doi.org/10.1007/s10955-011-0161-7>, Section 2 (Theorem 2.1 and the paragraph after it) and Section 3.1 (Fact 3.3).
- L. Bertini, A. Faggionato and D. Gabrielli, Flows, currents, and cycles for Markov chains: large deviation asymptotics, Stochastic Process. Appl. 125 (2015), 2786–2819, Theorem 9.4, <https://doi.org/10.1016/j.spa.2015.02.001>.
