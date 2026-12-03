# Large-deviation form of the fluctuation theorem for currents

In the setting of the [fluctuation theorem for currents via Schnakenberg cycles](fluctuation-theorem-for-currents-via-schnakenberg-cycles-andrieux-gasp.md) (a finite nonempty state space, transition rates $W$ in which a jump is allowed exactly when its reverse is, a spanning tree of allowed jumps with chords $l$, and the affinities $\mathcal A_l$), let $(X_t)_{t \ge 0}$ be the continuous-time Markov chain with the [rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) $W$ started from a state $x$ (its [path law](../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/ctmc-path-measure.md) $\mathbb P_x$), and let $G_l(t)$ be the number of its jumps $a_l \to b_l$ minus the number of its jumps $b_l \to a_l$ in $[0, t]$. Then there is a [good](../../../Probability/large-deviations/large-deviation-principle/is-good-rate-function.md) [convex rate function](../../../Probability/large-deviations/large-deviation-principle/is-convex-rate-function.md) $I : \mathbb R^{\text{chords}} \to [0, \infty]$ such that, for every state $x$, the laws under $\mathbb P_x$ of the time-averaged chord currents $G(n)/n$, $n \ge 1$, satisfy the [large deviation principle](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldp.md) at speed $n$ with rate function $I$, and

$$I(\alpha) = I(-\alpha) - \mathcal A \cdot \alpha \qquad \text{for every } \alpha \in \mathbb R^{\text{chords}},$$

both sides possibly infinite.

## Remarks

Bertini, Faggionato and Gabrielli (Section 9.3, Theorem 9.4 (i)–(ii), with (9.14) and (9.17)) state it for a continuous-time Markov chain on a countable state space under their assumptions (A1)–(A3) and Condition $C(\sigma)$, as $T \to \infty$ over real times, for the empirical homological coefficients $a_T(k)$ of the fundamental basis of a spanning tree, which equal the time-averaged currents $J_T(\mathfrak c_k)$ along the chords by their (9.14); the rate function $I_c$ is given by their (9.15), by contraction from their Theorem 6.1, and does not depend on the initial state, and for finitely many chords their topology on $L^1(K)$ is the standard one. On a finite state space (A1) and (A2) hold automatically (their Section 4) and (A3) is the irreducibility of the chain (Condition $C(\sigma)$ holds with $u_n \equiv 1$: then $v = 0$, whose level sets are finite as the state space is, and $v \ge \sigma r - C$ with $C = \sigma \max_x r(x)$; derived here, not stated in the source). The statement takes integer times $n$, which the principle at real times implies.

Andrieux and Gaspard (Section III, Eqs. (68)–(74)) state, in the stationary state and without proof, that the decay rate of the probability that the time-averaged currents take given values is the Legendre transform $H$ of $Q$ ([Legendre transform of $Q$](current-fluctuation-theorem/h.md); their Eqs. (71)–(72)), for the macroscopic currents of their Eq. (68), chord currents grouped by mechanism, of which single chords are the case of one chord per group; the symmetry $Q(\lambda) = Q(\mathcal A - \lambda)$ then gives $H(-\alpha) - H(\alpha) = \mathcal A \cdot \alpha$ (their Eq. (73); the [Legendre-transform symmetry](current-fluctuation-theorem/h-neg.md)), and, in their words, the probabilities that the currents lie near $\alpha$ and near $-\alpha$ have ratio $e^{\mathcal A \cdot \alpha\, t}$ as $t \to \infty$ (Eq. (74)). Faggionato and Di Pietro prove, for every initial distribution, that the limit defining $Q$ exists, is finite and does not depend on it (Section 3.1, Fact 3.3).

## Depends on

- [Fluctuation theorem for currents via Schnakenberg cycles](fluctuation-theorem-for-currents-via-schnakenberg-cycles-andrieux-gasp.md)
- [Rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path law of a finite continuous-time Markov chain with a random start](../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/ctmc-path-measure.md)
- [Large deviation principle](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldp.md)
- [Good rate function](../../../Probability/large-deviations/large-deviation-principle/is-good-rate-function.md)
- [Convex rate function](../../../Probability/large-deviations/large-deviation-principle/is-convex-rate-function.md)

## Proof depends on

- [Feynman–Kac formula for the generating function of chord currents](feynman-kac-formula-for-the-generating-function-of-chord-currents.md)
- [Perron–Frobenius theorem](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)
- [Gärtner–Ellis theorem](../../../Probability/large-deviations/satisfies-ldp-of-tendsto-scaled-cgf.md)

## Expansion

This sketch is ours, not the source's proof; Bertini, Faggionato and Gabrielli obtain the principle by contraction from their Theorem 6.1. Fix a state $x$. By the [Feynman–Kac formula](feynman-kac-formula-for-the-generating-function-of-chord-currents.md), $\frac1n \log \mathbb E_x[e^{\theta \cdot G(n)}] = \frac1n \log \sum_{\omega'} (e^{n L_{-\theta}})(\omega', x)$. The tilted generator $L_{-\theta}$ has nonnegative off-diagonal entries and is irreducible, as the chain is, so by Perron–Frobenius, applied to $L_{-\theta} + cI$ for large $c$, its largest real eigenvalue $\Lambda(\theta)$ is simple and the limit of these numbers is $\Lambda(\theta)$; by the implicit function theorem $\Lambda$ is differentiable. The Gärtner–Ellis theorem gives the principle with the good convex rate function $\Lambda^*(\alpha) = \sup_\theta[\theta \cdot \alpha - \Lambda(\theta)]$, which does not depend on $x$. By definition of $Q$ on the [symmetry's page](fluctuation-theorem-for-currents-via-schnakenberg-cycles-andrieux-gasp.md), $\Lambda(\theta) = -Q(-\theta)$, so its symmetry $Q(\lambda) = Q(\mathcal A - \lambda)$ gives $\Lambda(\theta) = \Lambda(-\mathcal A - \theta)$, and substituting $\theta \mapsto -\mathcal A - \theta$ in the supremum gives $\Lambda^*(-\alpha) = \Lambda^*(\alpha) + \mathcal A \cdot \alpha$.

## Sources

- L. Bertini, A. Faggionato and D. Gabrielli, Flows, currents, and cycles for Markov chains: large deviation asymptotics, Stochastic Process. Appl. 125 (2015), 2786–2819, Section 4, Section 9.3 and Theorem 9.4, with (9.14), (9.15) and (9.17), <https://doi.org/10.1016/j.spa.2015.02.001>; numbering of arXiv:1408.5477.
- D. Andrieux and P. Gaspard, Fluctuation theorem for currents and Schnakenberg network theory, J. Stat. Phys. 127 (2007), 107–131, Section III, Eqs. (68)–(74). <https://arxiv.org/abs/cond-mat/0512254>
- A. Faggionato and D. Di Pietro, Gallavotti–Cohen-type symmetry related to cycle decompositions for Markov chains and biochemical applications, J. Stat. Phys. 143 (2011), 11–32, <https://doi.org/10.1007/s10955-011-0161-7>, Section 3.1 (Fact 3.3).
