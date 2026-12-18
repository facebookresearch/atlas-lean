# Ashwin-Burylko-Maistrenko bifurcation to heteroclinic cycles in three and four coupled oscillators

For three and four identical phase oscillators with a two-harmonic coupling function, the full bifurcation diagram is computed, and for four oscillators robust heteroclinic cycles between cluster states exist on open parameter regions and break into long transients under detuning.

Let $\dot\theta_i = \omega_i + \frac{1}{N} \sum_{j=1}^{N} g(\theta_i - \theta_j)$ for $N = 3, 4$ with $g(\phi) = -\sin(\phi + \alpha) + r \sin(2\phi)$, $(\alpha, r) \in \mathbb{R}^2$, and first identical frequencies $\omega_i = \omega$; reduce to phase differences on $\mathbb{T}^{N-1}$.

**Theorem (Ashwin, Burylko and Maistrenko, 2008).** Under the hypotheses above, for $N = 4$ there is an open region of $(\alpha, r)$ in which the system has a robust heteroclinic cycle connecting saddle equilibria with two-cluster isotropy, lying in invariant subspaces of the $S_4$ action, and this cycle is asymptotically stable when

$$
\prod_{k} \frac{\lambda^{s}_{k}}{\lambda^{u}_{k}} > 1 ,
$$

the product running over the saddles of the cycle with contracting and expanding eigenvalues $\lambda^s_k, \lambda^u_k > 0$; for $N = 3$ no robust heteroclinic cycle exists, and small frequency detuning destroys the cycle, replacing it by long transients and slow switching.

## Depends on

- [Hansel-Mato-Meunier heteroclinic slow switching between cluster states](hansel-mato-meunier-slow-switching-heteroclinic.md)

## Proof depends on

- [Sink condition for robust regular heteroclinic cycles](../../neural-fields-rate-networks-and-oscillators/neural-networks-fields-and-perception/robust-heteroclinic-cycles-in-neural-networks/sink-condition-for-robust-regular-heteroclinic-cycles.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reduced phase-difference dynamics on the torus for N = 3, 4.
2. Equilibria, symmetries and bifurcations in the (alpha, r) plane.
3. Existence, stability and detuning sensitivity of heteroclinic cycles for N = 4.

## Sources

- [P. Ashwin, O. Burylko and Y. Maistrenko, *Bifurcation to heteroclinic cycles and sensitivity in three and four coupled phase oscillators*, Physica D 237 (2008), 454-466](https://doi.org/10.1016/j.physd.2007.09.015)
