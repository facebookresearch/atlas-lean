# Large-deviation form of the fluctuation theorem for currents

In the setting of the [fluctuation theorem for currents via Schnakenberg cycles](fluctuation-theorem-for-currents-via-schnakenberg-cycles-andrieux-gasp.md) (a Markov jump process on a finite state space, a spanning tree with chords $l$, the chord currents $G_l(t)$, the affinities $\mathcal A_l$ and the generating function $Q$), the time-averaged chord currents $G(t)/t$ satisfy a [large deviation principle](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldp.md) as $t \to \infty$, at speed $t$, with the rate function

$$H(\alpha) = \sup_{\lambda}\,\bigl[Q(\lambda) - \lambda \cdot \alpha\bigr],$$

a [Legendre transform](../../../Probability/large-deviations/legendre-transform/legendre-transform.md) of $Q$, and

$$H(-\alpha) - H(\alpha) = \mathcal A \cdot \alpha$$

for every $\alpha$: the probabilities that $G(t)/t$ lies near $\alpha$ and near $-\alpha$ have ratio $e^{t\, \mathcal A \cdot \alpha}$ to leading exponential order.

## Remarks

Andrieux and Gaspard (Section III, Eqs. (71)–(74)) state it for the macroscopic currents of their Eq. (69), chord currents grouped by mechanism, of which single chords are the case of one chord per group, as on the page of the symmetry: the decay rate of the probability that the time-averaged currents take given values is $H$ (Eq. (71)), $H$ is the maximum of $Q(\lambda) - \lambda \cdot \alpha$ over $\lambda$ (Eq. (72)), the symmetry of $Q$ yields $H(-\alpha) - H(\alpha) = \mathcal A \cdot \alpha$ (Eq. (73)), and equivalently the ratio of the two probabilities is asymptotically $e^{\mathcal A \cdot \alpha\, t}$ (Eq. (74)). The identity for $H$ follows from the symmetry $Q(\lambda) = Q(\mathcal A - \lambda)$ by substituting $\lambda \mapsto \mathcal A - \lambda$ in the supremum.

## Depends on

- [Fluctuation theorem for currents via Schnakenberg cycles](fluctuation-theorem-for-currents-via-schnakenberg-cycles-andrieux-gasp.md)
- [Large deviation principle](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldp.md)
- [Legendre transform](../../../Probability/large-deviations/legendre-transform/legendre-transform.md)

## Proof depends on

- [Gärtner–Ellis theorem](../../../Probability/large-deviations/satisfies-ldp-of-tendsto-scaled-cgf.md)

## Sources

- D. Andrieux and P. Gaspard, Fluctuation theorem for currents and Schnakenberg network theory, J. Stat. Phys. 127 (2007), 107–131, Section III, Eqs. (69)–(74). <https://arxiv.org/abs/cond-mat/0512254>
