# Trapman et al. conservative growth-rate estimate of R0 on configuration networks

For an SIR epidemic on a configuration-model network with a deterministic infectivity profile, estimating $R_0$ from the growth rate and the individual contact-interval distribution as if mixing were homogeneous strictly overestimates the network's $R_0$, because only first contacts along an edge transmit.

Let a large population form a configuration-model network with degree distribution $D$, $0<\mathbb{E}[D]$, $\mathbb{E}[D^2]<\infty$ and mean excess degree $\kappa=\mathbb{E}[D(D-1)]/\mathbb{E}[D]$. Every infective has the same infectivity profile $\lambda:[0,\infty)\to[0,\infty)$, integrable with $A=\int_0^\infty\lambda\in(0,\infty)$, and makes contacts with each neighbour at the points of a Poisson process of rate $\lambda(t)$, only the first contact along an edge transmitting. With $\Lambda(t)=\int_0^t\lambda$, the network's basic reproduction number is $R_0=\kappa(1-e^{-A})$, and if $R_0>1$ its growth rate $r>0$ solves $\kappa\int_0^\infty e^{-rt}\lambda(t)e^{-\Lambda(t)}\,dt=1$. Let $g=\lambda/A$ be the contact-interval density and $\hat R=1/\int_0^\infty e^{-rt}g(t)\,dt$ the homogeneous-mixing estimate.

**Theorem (Trapman, Ball, Dhersin, Tran, Wallinga and Britton, 2016).** Under the hypotheses above, if $R_0>1$ then

$$
\hat R=\frac{1}{\int_0^\infty e^{-rt}g(t)\,dt}\ >\ R_0=\frac{1}{\int_0^\infty e^{-rt}g_1(t)\,dt},\qquad g_1(t)=\frac{\lambda(t)\,e^{-\Lambda(t)}}{1-e^{-A}},
$$

because on the set $\{t:\lambda(t)>0\}$ the generation-interval density satisfies $g_1(t)/g(t)=Ae^{-\Lambda(t)}/(1-e^{-A})$, a nonincreasing function of $t$ that is not constant there (as $\Lambda$ increases from $0$ to $A$), while both densities vanish where $\lambda=0$; hence $g_1$ is strictly smaller than $g$ in the likelihood-ratio order and the strictly decreasing function $e^{-rt}$ has a strictly larger mean under $g_1$. For household models the corresponding comparison holds in the most commonly studied cases but can be reversed in others, as recorded in the ordering of household reproduction numbers.

## Depends on

None.

## Proof depends on

- [Lotka–Euler equation for SIR epidemics on configuration networks](../../epidemics-on-networks/real-time-growth-rate-of-network-epidemics-with-general-infectivity/lotka-euler-equation-for-sir-epidemics-on-configuration-networks.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Configuration-model SIR epidemic with a deterministic infectivity profile, its $R_0$ and the network Lotka–Euler equation.
2. Contact-interval and generation-interval densities and their likelihood ratio.
3. Strict comparison of Laplace transforms and the overestimate $\hat R>R_0$.

## Sources

- [P. Trapman, F. Ball, J.-S. Dhersin, V. C. Tran, J. Wallinga and T. Britton, *Inferring $R_0$ in emerging epidemics—the effect of common population structure is small*, Journal of the Royal Society Interface 13 (2016), 20160288](https://doi.org/10.1098/rsif.2016.0288)
