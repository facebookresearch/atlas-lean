# Effective Dynamics via Conditional Expectations

For overdamped Langevin dynamics and a scalar reaction coordinate, the effective one-dimensional diffusion with conditionally averaged coefficients is reversible with respect to the equilibrium law of the coordinate, and under a uniform log-Sobolev inequality and weak coupling its time marginals stay close in relative entropy, uniformly in time.

Let $V\in C^\infty(\mathbb R^d)$ with $Z=\int e^{-\beta V}dx<\infty$, $\mu=Z^{-1}e^{-\beta V}dx$, and $dX_t=-\nabla V(X_t)dt+\sqrt{2\beta^{-1}}dW_t$. Let $\xi\in C^\infty(\mathbb R^d,\mathbb R)$ satisfy $0<m\le|\nabla\xi|\le M<\infty$, let $\Sigma_z=\xi^{-1}(z)$, and let $\mu_{\Sigma_z}$ be the probability measure on $\Sigma_z$ proportional to $e^{-\beta V}|\nabla\xi|^{-1}d\sigma_{\Sigma_z}$. Let $e^{-\beta A(z)}$ be the density of the law of $\xi(X)$ for $X\sim\mu$, and define

$$
b(z)=\int_{\Sigma_z}\big(-\nabla V\cdot\nabla\xi+\beta^{-1}\Delta\xi\big)d\mu_{\Sigma_z},\qquad \sigma^2(z)=\int_{\Sigma_z}|\nabla\xi|^2d\mu_{\Sigma_z},\qquad dy_t=b(y_t)dt+\sqrt{2\beta^{-1}}\sigma(y_t)dB_t .
$$

(i) The generator of $y$ is $\beta^{-1}e^{\beta A}\partial_z(\sigma^2e^{-\beta A}\partial_z\cdot)$, so $b=-\sigma^2A'+\beta^{-1}(\sigma^2)'$ and the effective dynamics is reversible with respect to $e^{-\beta A(z)}dz$, the equilibrium law of $\xi$.

(ii) Assume that each $\mu_{\Sigma_z}$ satisfies a logarithmic Sobolev inequality with constant $\rho>0$ uniform in $z$, that is $H(\nu\vert\mu_{\Sigma_z})\le(2\rho)^{-1}I(\nu\vert\mu_{\Sigma_z})$ with $I$ the Fisher information for the surface gradient; that $\kappa=\lVert\nabla_{\Sigma_z}F\rVert_{L^\infty}<\infty$ for the local mean force $F=\frac{\nabla V\cdot\nabla\xi}{|\nabla\xi|^2}-\beta^{-1}\mathrm{div}\big(\frac{\nabla\xi}{|\nabla\xi|^2}\big)$; and that $\lambda=\big\lVert\frac{|\nabla\xi|^2-\sigma^2\circ\xi}{\sigma^2\circ\xi}\big\rVert_{L^\infty}<\infty$. Let $\psi(t,\cdot)$ be the law of $X_t$, let $\xi(X_0)$ and $y_0$ have the same law, and let $E(t)$ be the relative entropy of the law of $\xi(X_t)$ with respect to the law of $y_t$. If $H(\psi(0,\cdot)\vert\mu)<\infty$, then for all $t\ge0$

$$
E(t)\le\frac{M^2}{4m^2}\Big(\lambda^2+\frac{m^2\beta^2\kappa^2}{\rho^2}\Big)\big(H(\psi(0,\cdot)\vert\mu)-H(\psi(t,\cdot)\vert\mu)\big)\le\frac{M^2}{4m^2}\Big(\lambda^2+\frac{m^2\beta^2\kappa^2}{\rho^2}\Big)H(\psi(0,\cdot)\vert\mu).
$$

## Context

Effective dynamics along a reaction coordinate is the mathematical basis for reducing molecular dynamics to one-dimensional diffusions on free energy profiles with position-dependent diffusion coefficients. The estimate quantifies when such a reduction is accurate: fast equilibration within level sets and weak coupling between the coordinate and the orthogonal directions.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (i), Ito's formula gives $L(f\circ\xi)=f'(\xi)L\xi+\beta^{-1}f''(\xi)|\nabla\xi|^2$, and integrating $(g\circ\xi)L(f\circ\xi)$ against $\mu$, using $\int(g\circ\xi)L(f\circ\xi)d\mu=-\beta^{-1}\int g'(\xi)f'(\xi)|\nabla\xi|^2d\mu$ and the coarea disintegration of $\mu$ over the level sets, shows that the effective generator is symmetric in $L^2(e^{-\beta A}dz)$ with Dirichlet form $\beta^{-1}\int\sigma^2f'g'e^{-\beta A}dz$; the drift identity follows by integrating by parts. For (ii), the law of $\xi(X_t)$ solves a Fokker-Planck equation with time-dependent conditional coefficients (Gyongy's mimicking construction), so the time derivative of $E(t)$ is controlled by the differences between conditional averages at time $t$ and at equilibrium. These differences are bounded via the Talagrand inequality implied by the log-Sobolev inequality on each level set, together with the bounds $\kappa$ and $\lambda$, by a multiple of the Fisher information of $\psi(t,\cdot)$ relative to $\mu$, which is the entropy dissipation $-\tfrac{d}{dt}H(\psi(t,\cdot)\vert\mu)$; integrating in time gives the estimate. Prerequisites: the coarea formula, Fokker-Planck equations and entropy dissipation for overdamped Langevin dynamics, the Otto-Villani theorem that log-Sobolev implies Talagrand, and Gyongy's theorem on mimicking marginals.

## Sources

- F. Legoll, T. Lelievre, Effective dynamics using conditional expectations, Nonlinearity 23 (2010) 2131-2163. [doi:10.1088/0951-7715/23/9/006](https://doi.org/10.1088/0951-7715/23/9/006)
