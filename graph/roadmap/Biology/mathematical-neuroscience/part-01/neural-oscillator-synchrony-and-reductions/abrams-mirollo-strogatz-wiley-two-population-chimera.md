# Abrams-Mirollo-Strogatz-Wiley solvable two-population chimera

Two populations of identical phase oscillators, with stronger coupling inside populations than between them and a phase lag, support chimera states in which one population synchronizes and the other stays partially incoherent; the Ott-Antonsen reduction makes their bifurcations explicit.

Let $\dot\theta^\sigma_i = \omega + \sum_{\sigma' = 1}^{2} \frac{K_{\sigma\sigma'}}{N} \sum_{j=1}^{N} \sin(\theta^{\sigma'}_j - \theta^\sigma_i - \alpha)$ for populations $\sigma = 1,2$, with $K_{11} = K_{22} = \mu$, $K_{12} = K_{21} = \nu$, $\mu + \nu = 1$, $A = \mu - \nu > 0$, phase lag $\alpha$ with $\beta = \pi/2 - \alpha > 0$ small, in the continuum limit $N \to \infty$ restricted to the Ott-Antonsen manifold.

**Theorem (Abrams, Mirollo, Strogatz and Wiley, 2008).** Under the hypotheses above, setting the first population fully synchronized ($r_1 = 1$), the order parameter $r_2$ of the second population and the phase difference $\psi$ obey the planar system

$$
\dot r_2 = \frac{1 - r_2^2}{2} \big(\mu r_2 \cos\alpha + \nu \cos(\psi - \alpha)\big), \qquad \dot\psi = \frac{1 + r_2^2}{2 r_2} \big(\mu r_2 \sin\alpha - \nu \sin(\psi - \alpha)\big) - \mu \sin\alpha - \nu r_2 \sin(\psi + \alpha) ,
$$

whose equilibria with $0 < r_2 < 1$ are chimera states; in the $(\beta, A)$-plane stable chimeras are born in a saddle-node bifurcation, become breathing chimeras through a supercritical Hopf bifurcation, and the breathing chimeras are destroyed in a homoclinic bifurcation.

## Depends on

None.

## Proof depends on

- [Ott–Antonsen invariant manifold for globally coupled phase oscillators](../../coupled-oscillators/ott-antonsen-invariant-manifold-for-globally-coupled-phase-oscillators.md)
- [Statement of the local Hopf bifurcation theorem on ℝᴺ](../../../systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-population model and its Ott-Antonsen reduction to a planar system.
2. Stationary chimeras and the saddle-node curve.
3. Hopf and homoclinic bifurcations of breathing chimeras.

## Sources

- [D. M. Abrams, R. Mirollo, S. H. Strogatz and D. A. Wiley, *Solvable model for chimera states of coupled oscillators*, Phys. Rev. Lett. 101 (2008), 084103](https://doi.org/10.1103/PhysRevLett.101.084103)
