# Chevallier-Caceres-Doumic-Reynaud-Bouret Hawkes derivation of the time-elapsed neuron model

For neurons whose spike trains are age-dependent Hawkes processes, the empirical distribution of times since the last spike converges in the mean-field limit to the solution of the time-elapsed neuron equation with renewal boundary condition.

Let $N$ neurons have spike trains $Z_i(dt) = \int_0^\infty \mathbf 1\{u \le \lambda_i(t)\}\, \Pi_i(dt, du)$ driven by independent Poisson random measures $\Pi_i$ of unit intensity on $[0,\infty)^2$, with intensity $\lambda_i(t) = \Psi\big(S_i(t-), \frac{1}{N} \sum_{j} \int_0^{t-} h(t - z)\, Z_j(dz)\big)$, where $S_i(t)$ is the age (time since the last spike of neuron $i$, with i.i.d. initial ages of density $n^{\mathrm{in}}$ and no spikes before time $0$ entering the interaction), $\Psi$ is nonnegative, bounded and Lipschitz, and $h$ is locally integrable.

**Theorem (Chevallier, Caceres, Doumic and Reynaud-Bouret, 2015).** Under the hypotheses above, as $N \to \infty$ the empirical age distribution converges to the density $n(t,s)$ solving

$$
\partial_t n + \partial_s n + \Psi\big(s, X(t)\big) n = 0, \qquad n(t, 0) = \int_0^\infty \Psi\big(s, X(t)\big) n(t, s)\, ds, \qquad X(t) = \int_0^t h(t - z)\, n(z, 0)\, dz ,
$$

with $n(0, s) = n^{\mathrm{in}}(s)$: for every $t$ the empirical age measure converges weakly in probability to $n(t, s)\, ds$. The limit is obtained by coupling with i.i.d. age processes driven by the same Poisson measures and the mean intensity (propagation of chaos), and the same density describes the expected age distribution of a single neuron. Independence of the driving measures is essential: with constant $\Psi$, letting all $Z_i$ equal one Poisson process gives the same individual intensities but no independent limit.

## Depends on

None.

## Proof depends on

- [Relaxation and periodic solutions of the time-elapsed neuron model](../../neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/time-elapsed-neuron-network-model/relaxation-and-periodic-solutions-of-the-time-elapsed-neuron-model.md)
- [Propagation of chaos in Hodgkin–Huxley and FitzHugh–Nagumo networks](../../neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/mean-field-limits-of-multipopulation-neural-networks/propagation-of-chaos-in-hodgkin-huxley-and-fitzhugh-nagumo-networks.md)
- [Brémaud–Massoulié stability of nonlinear and inhibitory Hawkes networks](../../neural-coding/spike-train-point-processes/nonlinear-hawkes-inhibitory-stability.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Age-dependent Hawkes processes and their microscopic age processes.
2. Propagation of chaos toward i.i.d. limit processes driven by the mean intensity.
3. Identification of the limit density with the time-elapsed partial differential equation.

## Sources

- [J. Chevallier, M. J. Caceres, M. Doumic and P. Reynaud-Bouret, *Microscopic approach of a time elapsed neural model*, Math. Models Methods Appl. Sci. 25 (2015), 2669-2719](https://doi.org/10.1142/s021820251550058x)
