# Marvel-Mirollo-Strogatz Mobius group action for sinusoidally coupled oscillators

Identical phase oscillators with global sinusoidal coupling evolve by Mobius transformations of the unit disk: the configuration at time $t$ is the image of the initial one under a disk automorphism solving a three-dimensional ODE, and Ott-Antonsen states are images of the uniform measure.

Let $\dot\theta_j = \omega(t) + \operatorname{Im}\big(H(t) e^{-i\theta_j}\big)$, $j = 1, \dots, N$, with real $\omega$ and complex $H$ continuous in $t$ (possibly depending on the state through the empirical measure), so that $z_j = e^{i\theta_j}$ satisfies $\dot z_j = i\omega z_j + \frac{1}{2}\big(H - \overline{H} z_j^2\big)$. Let $G$ be the group of conformal automorphisms of the unit disk, $M(z) = e^{i\psi}(z - \alpha)/(1 - \bar\alpha z)$ with $|\alpha| < 1$ and $\psi \in \mathbb{R}$.

**Theorem (Marvel, Mirollo and Strogatz, 2009).** Under the hypotheses above, on any interval of existence there is a unique $C^1$ curve $t \mapsto M_t \in G$ with $M_0 = \mathrm{id}$ such that $z_j(t) = M_t(z_j(0))$ for all $j$; it is determined by requiring, for every $z$ in the closed disk,

$$
\frac{d}{dt} M_t(z) = i\omega(t)\, M_t(z) + \frac{1}{2}\Big(H(t) - \overline{H(t)}\, M_t(z)^2\Big) ,
$$

which is a closed ODE for the three real parameters $(\alpha, \psi)$ of $M_t$; the group action description holds for every initial configuration. On the stratum of configurations with at least three distinct points the stabilizer in $G$ is trivial, so the configuration moves on a three-dimensional $G$-orbit, and on the stratum of at least four distinct points the four-point cross-ratios, invariant under $G$, are the conserved quantities transverse to these orbits; configurations with fewer distinct points have lower-dimensional orbits and no cross-ratios. Motion within an orbit can contract, as in attractive identical Kuramoto coupling, where configurations approach synchrony. In the continuum limit the Ott-Antonsen manifold consists of the images of the uniform measure under $G$, the Poisson kernels.

## Depends on

- [Watanabe-Strogatz constants of motion for identical phase oscillators](watanabe-strogatz-constants-of-motion.md)

## Proof depends on

- [Watanabe-Strogatz constants of motion for identical phase oscillators](watanabe-strogatz-constants-of-motion.md)
- [Inverse of a Möbius transformation](../../../../Analysis/complex-analysis/mobius-transformations/inverse-of-a-mobius-transformation.md)
- [Ott–Antonsen invariant manifold for globally coupled phase oscillators](../../coupled-oscillators/ott-antonsen-invariant-manifold-for-globally-coupled-phase-oscillators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Riccati form of the phase equation and the fact that its vector field generates disk automorphisms.
2. Existence and uniqueness of the curve M_t, the reduced ODE for (alpha, psi) and invariance of cross-ratios.
3. Ott-Antonsen measures as G-images of the uniform distribution.

## Sources

- [S. A. Marvel, R. E. Mirollo and S. H. Strogatz, *Identical phase oscillators with global sinusoidal coupling evolve by Mobius group action*, Chaos 19 (2009), 043104](https://doi.org/10.1063/1.3247089)
