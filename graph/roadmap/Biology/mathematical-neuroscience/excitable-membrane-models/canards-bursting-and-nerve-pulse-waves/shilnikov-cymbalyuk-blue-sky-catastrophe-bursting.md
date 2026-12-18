# Shilnikov-Cymbalyuk blue-sky catastrophe at the spiking-bursting transition

In a leech heart interneuron model, tonic spiking turns into bursting through a blue-sky catastrophe: a saddle-node periodic orbit vanishes and its unstable manifold returns to it, creating a stable bursting orbit of arbitrarily long period.

Let $\dot z = F(z, \alpha)$ be the reduced leech heart interneuron model, a smooth one-parameter family on $\mathbb{R}^3$, and let $\Sigma$ be a cross-section with Poincare map $P_\alpha$. Assume at $\alpha = \alpha_*$: (i) $P_{\alpha_*}$ has a fixed point $p_*$ (the tonic-spiking orbit $L_*$) with a simple multiplier $1$ and a second multiplier of modulus less than $1$, the saddle-node is nondegenerate (nonzero quadratic coefficient along the centre direction) and unfolds transversally in $\alpha$, so that two fixed points exist for $\alpha < \alpha_*$ and none for $\alpha > \alpha_*$; (ii) the unstable set of $L_*$, the orbit of the centre direction leaving $L_*$ on the side away from the node region, returns to $L_*$ from the node region and is not contained in the strong stable foliation of $L_*$; (iii) the global return map along this orbit is a contraction on a neighbourhood of the returning curve (the Turaev-Shilnikov contraction condition).

**Theorem (Shilnikov and Cymbalyuk, 2005).** Under the hypotheses above, for all $\alpha > \alpha_*$ sufficiently close to $\alpha_*$ the system has a stable periodic orbit $\Gamma_\alpha$ passing near $L_*$, the tonic-spiking orbit having disappeared in a blue-sky catastrophe, and its period and length tend to infinity, with

$$
T(\alpha) \sim \frac{C}{\sqrt{\alpha - \alpha_*}} \quad (\alpha \downarrow \alpha_*) ,
$$

for a constant $C > 0$ set by the quadratic coefficient and the transverse unfolding speed of the saddle-node; $\Gamma_\alpha$ is a bursting orbit whose number of spikes per burst grows without bound at the transition. Shilnikov and Cymbalyuk verify conditions (i)-(iii) for the reduced interneuron model.

## Depends on

None.

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)
- [Banach's fixed-point theorem: existence](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Slow manifold of tonic-spiking cycles of the reduced interneuron model and its saddle-node fold.
2. Turaev-Shilnikov conditions for a blue-sky catastrophe and the homoclinic return of the unstable manifold.
3. Birth of the stable bursting orbit and the inverse-square-root growth of its period.

## Sources

- [A. Shilnikov and G. Cymbalyuk, *Transition between tonic spiking and bursting in a neuron model via the blue-sky catastrophe*, Phys. Rev. Lett. 94 (2005), 048101](https://doi.org/10.1103/PhysRevLett.94.048101)
