# Fast-synapse quadratic integrate-and-fire voltage transport

Let $T$ be a nonempty open time interval, let $J\in\mathbb R$ be the coupling strength, let $I:T\to\mathbb R$ be a common input, and let $g$ be a probability density on $\mathbb R$ for the time-independent excitability $\eta$. In the fast-synapse quadratic integrate-and-fire model, the voltage $V$ has velocity $F(V,\eta,t)=V^2+\eta+Jr(t)+I(t)$. A spike at $+\infty$ is followed by reinjection at $-\infty$, the reset convention obtained by sending the peak and reset voltages $R$ and $-R$ to their respective infinities as $R\to\infty$. For each $\eta$, the classical continuum model uses a continuously differentiable nonnegative voltage density $\rho(V\mid\eta,t)$ of unit integral in $V$ and imposes

$$\partial_t\rho(V\mid\eta,t)+\partial_V\bigl(F(V,\eta,t)\rho(V\mid\eta,t)\bigr)=0.$$

The finite flux limits at $V=+\infty$ and $V=-\infty$ are required to agree. Writing $q(\eta,t)=\lim_{V\to+\infty}F(V,\eta,t)\rho(V\mid\eta,t)$ for the outgoing flux, the population firing rate is $r(t)=\int_{\mathbb R}q(\eta,t)g(\eta)\,d\eta$, with the flux assumed measurable in $\eta$ and integrable against $g$.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Montbrió, D. Pazó and A. Roxin, Macroscopic description for networks of spiking neurons, Phys. Rev. X 5 (2015), 021028, arXiv:1506.06581v1, Sections I and I A, equations (1), (2), and (4); Section II A, flux formula preceding equation (6) and the population average in equation (7); Section II B, fast-synapse limit following equation (10).
