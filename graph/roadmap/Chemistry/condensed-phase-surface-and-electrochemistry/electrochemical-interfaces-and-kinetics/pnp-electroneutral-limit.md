# Electroneutral Limit of the Poisson–Nernst–Planck System

As the dimensionless Debye length tends to zero, interior limits of Poisson–Nernst–Planck solutions are electroneutral and obey the Nernst–Planck equations with an implicit potential; for a binary symmetric electrolyte the common concentration solves a linear diffusion equation with the ambipolar diffusivity.

Let $\Omega\subset\mathbb{R}^d$ be open, $T>0$, $z\ge1$, and $D_+,D_->0$. For $\lambda>0$ let $(c_+^\lambda,c_-^\lambda,\phi^\lambda)$ be classical solutions on $\Omega\times(0,T)$ of the dimensionless binary Poisson–Nernst–Planck system

$$
\partial_tc_\pm=D_\pm\nabla\cdot\big(\nabla c_\pm\pm zc_\pm\nabla\phi\big),\qquad -\lambda^2\Delta\phi=z(c_+-c_-).
$$

Assume that on every compact $K\subset\Omega\times(0,T)$, as $\lambda\to0$, $c_\pm^\lambda\to c_\pm$ and $\phi^\lambda\to\phi$ in $C^{2,1}(K)$ (two space derivatives, one time derivative), with $\Delta\phi^\lambda$ bounded on $K$ uniformly in $\lambda$. Then:

1. $c_+=c_-=:c$ in $\Omega\times(0,T)$ (local electroneutrality), and $(c,\phi)$ solves the electroneutral Nernst–Planck system $\partial_tc=D_\pm\nabla\cdot(\nabla c\pm zc\nabla\phi)$.

2. Every classical solution of that electroneutral system satisfies

$$
\partial_tc=D_a\Delta c,\qquad D_a=\frac{2D_+D_-}{D_++D_-},\qquad \nabla\cdot(c\nabla\phi)=\frac{D_--D_+}{z(D_++D_-)}\,\Delta c,
$$

so the potential is determined implicitly by an elliptic equation in $\phi$ whenever $c>0$.

The space-charge density $z(c_+^\lambda-c_-^\lambda)=-\lambda^2\Delta\phi^\lambda$ is $O(\lambda^2)$ on compact sets; near a boundary carrying a fixed potential difference it concentrates in layers of width $O(\lambda)$, which carry the double-layer charge and are excluded by the interior hypothesis.

## Context

The electroneutral limit justifies the classical description of bulk electrolytes by ambipolar diffusion, with all charge separation confined to thin double layers, and it is the starting point of matched-asymptotic theories of diffuse-charge dynamics.

## Depends on

None.

## Proof depends on

None.

## Expansion

From the Poisson equation, $|c_+^\lambda-c_-^\lambda|\le\lambda^2z^{-1}\sup_K|\Delta\phi^\lambda|\to0$, so the limits coincide, and the Nernst–Planck equations pass to the limit term by term under $C^{2,1}$ convergence. For item 2, multiply the cation equation by $D_-$ and the anion equation by $D_+$ and add: the drift terms cancel and $(D_++D_-)\partial_tc=2D_+D_-\Delta c$. Subtracting the two equations divided by their diffusivities gives $2z\nabla\cdot(c\nabla\phi)=(D_+^{-1}-D_-^{-1})\partial_tc$, and inserting $\partial_tc=D_a\Delta c$ gives the potential equation. The substantive missing prerequisite for an unconditional theorem is the uniform-in-$\lambda$ interior regularity (the convergence hypothesis), which requires well-prepared initial data without initial layers, energy or relative-entropy estimates, and an analysis of boundary layers via matched asymptotics.

## Sources

- [J. W. Jerome, Analysis of Charge Transport, Springer (1996), Ch. 4](https://doi.org/10.1007/978-3-642-79987-7)
- [M. Z. Bazant, K. Thornton, A. Ajdari, Diffuse-charge dynamics in electrochemical systems, Phys. Rev. E 70 (2004) 021506](https://doi.org/10.1103/PhysRevE.70.021506)
