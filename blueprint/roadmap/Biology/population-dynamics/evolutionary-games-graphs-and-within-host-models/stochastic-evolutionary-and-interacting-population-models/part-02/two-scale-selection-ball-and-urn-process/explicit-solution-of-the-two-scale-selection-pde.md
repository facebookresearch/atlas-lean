# Explicit solution of the two-scale selection PDE

This page concerns the nonlinear measure-valued equation that describes the deterministic limit of the two-scale selection process. It asks whether its solution can be written in closed form in terms of the initial measure.

**Setting.** In [Deterministic limit of two-scale selection](deterministic-limit-of-two-scale-selection.md), the empirical measure of the type-G fractions of the groups converges to a measure-valued solution $\mu_t$, $t\ge0$, of

$$
\frac{d}{dt}\langle f,\mu_t\rangle=-\langle x(1-x)f',\mu_t\rangle+\lambda\big[\langle xf,\mu_t\rangle-\langle f,\mu_t\rangle\langle x,\mu_t\rangle\big]
$$

for every positive $f\in C^1([0,1])$, with initial measure $\mu_0\in\mathcal P([0,1])$. Here $\mathcal P([0,1])$ is the set of probability measures on $[0,1]$, $C^1([0,1])$ is the set of continuously differentiable functions on $[0,1]$, $f'$ is the derivative of $f$, $\langle f,\mu\rangle=\int_0^1 f\,d\mu$, and $x$ inside $\langle\cdot,\mu\rangle$ denotes the identity function on $[0,1]$. The parameter is $\lambda=wr/s$, where $1+s$ is the birth rate of type I individuals (type G individuals have rate $1$), $w>0$ is the rate of group-level events relative to individual-level events, and $r\ge0$ is the group-level selection coefficient; time is sped up by the factor $s$.

Let $\phi_t$ be the time-$t$ map of the logistic flow $\dot x=-x(1-x)$ on $[0,1]$, that is $\phi_t(p)=\frac{p}{p-(p-1)e^{t}}$, and let $\phi_t^{-1}$ be its inverse. The measure $\mu_0\circ\phi_t^{-1}$ is the push-forward of $\mu_0$ under $\phi_t$: $(\mu_0\circ\phi_t^{-1})(A)=\mu_0(\phi_t^{-1}(A))$ for Borel sets $A\subset[0,1]$. The product $(\mu_0\circ\phi_t^{-1})(dx)\,w_t(x)$ is the measure with density $w_t$ with respect to this push-forward, and $z$ is the variable of integration in time.

**Lemma.** Let $\mu_t$ be the solution of the equation above with initial measure $\mu_0$. With $h(t)=\langle x,\mu_t\rangle$ the mean type-G fraction,

$$
\mu_t(dx)=(\mu_0\circ\phi_t^{-1})(dx)\,w_t(x),\qquad \phi_t^{-1}(x)=\frac{x}{e^{-t}+x(1-e^{-t})},\qquad w_t(x)=\Big[\big(e^{-t}+x(1-e^{-t})\big)e^{\,t-\int_0^t h(z)\,dz}\Big]^{\lambda}.
$$

Within-group selection transports mass toward $0$ along the logistic flow $\dot x=-x(1-x)$, and between-group selection reweights it by the replicator factor $\lambda(x-h(t))$.

## Expansion

The explicit formula follows from the method of characteristics applied to the linear equation obtained by freezing $h(t)$; consistency (total mass one) holds exactly when $h$ equals the mean of the solution.

## Sources

- Shishi Luo and Jonathan C. Mattingly, *Scaling limits of a model for selection at two scales*, arXiv:1507.00397 (2015), Lemma 5 (Section 3, "Properties of the deterministic limit"). <https://doi.org/10.48550/arXiv.1507.00397>. Published version: Nonlinearity 30(4) (2017), 1682–1707, <https://doi.org/10.1088/1361-6544/aa5499>; the locator refers to the arXiv version.
