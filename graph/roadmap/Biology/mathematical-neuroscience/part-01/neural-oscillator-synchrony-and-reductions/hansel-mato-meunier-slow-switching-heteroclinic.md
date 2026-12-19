# Hansel-Mato-Meunier heteroclinic slow switching between cluster states

For globally coupled phase oscillators with a specific two-harmonic coupling function, symmetric two-cluster states are saddles joined by heteroclinic orbits into an attracting cycle, so the system switches between cluster configurations with ever longer residence times.

Let $\dot\theta_j = \omega + \frac{1}{N} \sum_{k=1}^{N} \Gamma(\theta_j - \theta_k)$ with $\Gamma(\phi) = -\sin(\phi + \alpha) + r \sin(2\phi)$, $N$ even, and parameters $(\alpha, r)$ in the open region identified by the source, in which the symmetric two-cluster states are saddles whose unstable manifolds lie in invariant subspaces of unequal two-cluster states.

**Theorem (Hansel, Mato and Meunier, 1993).** Under the hypotheses above, the two symmetric two-cluster states $Q_1, Q_2$ (related by exchange of the clusters' phase order) are connected by heteroclinic orbits $Q_1 \to Q_2 \to Q_1$ forming an attracting heteroclinic cycle, and solutions near it spend successive times $T_k$ near the saddles with

$$
T_{k+1} \approx \frac{\lambda_s}{\lambda_u} T_k , \qquad \frac{\lambda_s}{\lambda_u} > 1 ,
$$

where $\lambda_u > 0$ and $-\lambda_s < 0$ are the leading unstable and stable eigenvalues of the saddles, so residence times grow geometrically (slow switching); additive noise makes the switching recurrent with a finite mean residence time.

## Depends on

None.

## Proof depends on

- [Sink condition for robust regular heteroclinic cycles](../../neural-fields-rate-networks-and-oscillators/neural-networks-fields-and-perception/robust-heteroclinic-cycles-in-neural-networks/sink-condition-for-robust-regular-heteroclinic-cycles.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-cluster states and their saddle structure for the two-harmonic coupling.
2. Heteroclinic connections between symmetric cluster configurations within invariant subspaces.
3. Attraction of the heteroclinic cycle and geometric growth of residence times; effect of noise.

## Sources

- [D. Hansel, G. Mato and C. Meunier, *Clustering and slow switching in globally coupled phase oscillators*, Phys. Rev. E 48 (1993), 3470-3477](https://doi.org/10.1103/PhysRevE.48.3470)
