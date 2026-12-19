# Nåsell's approximations of the quasi-stationary distribution of the SIS logistic epidemic

For the stochastic SIS logistic epidemic in a population of size $N$, the mean time to extinction from quasi-stationarity grows like $N^{-1/2}e^{NV(R_0)}$ with $V(R_0)=\ln R_0-1+1/R_0$ when $R_0>1$, stays bounded when $R_0<1$, and scales like $\sqrt N$ near threshold.

Let $I_t\in\{0,1,\dots,N\}$ be the birth-death process with infection rate $\lambda i(1-i/N)$ and recovery rate $\mu i$ in state $i$, $\lambda,\mu>0$, and $R_0=\lambda/\mu$. Let $q^{(N)}$ be its quasi-stationary distribution on $\{1,\dots,N\}$ and $\tau_Q$ the time to extinction started from $q^{(N)}$, so that $\mathbb{E}\tau_Q=1/(\mu q^{(N)}_1)$. Let $V(R)=\ln R-1+1/R$.

**Theorem (Nåsell, 1996).** Under the hypotheses above, as $N\to\infty$ with $R_0>1$ fixed,

$$
\mathbb{E}\tau_Q\sim\frac{\sqrt{2\pi}\,R_0}{\mu\,(R_0-1)^2\sqrt{N}}\,e^{N V(R_0)} ,
$$

while for fixed $R_0<1$ the quasi-stationary distribution is approximately geometric and $\mathbb{E}\tau_Q\to 1/(\mu(1-R_0))$, and in the transition region $R_0=1+\rho/\sqrt N$ with $\rho$ fixed, $\mathbb{E}\tau_Q\sim\sqrt N\,H(\rho)/\mu$ for an explicit function $H$; for $R_0>1$ the quasi-stationary distribution is approximately normal with mean $N(1-1/R_0)$ and variance $N/R_0$.

## Depends on

None.

## Proof depends on

- [Extinction time of the stochastic logistic SIS epidemic](../../sir-seir-and-sis-models/sis-epidemic-model/extinction-time-of-the-stochastic-logistic-epidemic.md)
- [Watson's lemma for Laplace integrals](../../../../Analysis/asymptotic-analysis/watson-laplace-integral-asymptotic.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Birth-death formulation of the SIS epidemic, the quasi-stationary distribution and the identity $\mathbb{E}\tau_Q=1/(\mu q_1)$.
2. Bounding processes with explicit stationary laws that sandwich the quasi-stationary distribution.
3. Laplace-method asymptotics in the three parameter regions.

## Sources

- [I. Nåsell, *The quasi-stationary distribution of the closed endemic sis model*, Advances in Applied Probability 28 (1996), 895-932](https://doi.org/10.2307/1428186)
