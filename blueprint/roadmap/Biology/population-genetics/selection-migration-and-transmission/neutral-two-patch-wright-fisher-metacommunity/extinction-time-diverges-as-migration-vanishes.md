# Extinction time diverges as migration vanishes

This page concerns the large-population mean extinction time of a neutral two-patch Wright–Fisher metacommunity. It asks how this time behaves, at a fixed ratio of patch sizes, when the exchange rate between the patches tends to zero.

**Model.** Two habitat patches (forest patches joined by a corridor) host $N_1=N$ and $N_2=dN$ plants, $0<d\le1$, of two neutral species $\alpha,\beta$. Let $x=(x_1,x_2)\in\mathcal{D}=[0,1]^2$ be the frequencies of $\alpha$ in the two patches. With time step $\delta t=1/N$, one step is a deterministic exchange followed by independent Wright–Fisher resampling in each patch:

$$x_1\mapsto(1-\kappa d\,\delta t)x_1+\kappa d\,\delta t\,x_2,\qquad x_2\mapsto\kappa\,\delta t\,x_1+(1-\kappa\,\delta t)x_2,$$

then $Nx_1\sim\mathrm{Bin}(N,x_1)$ and $dNx_2\sim\mathrm{Bin}(dN,x_2)$ independently, where $\kappa>0$ is the exchange rate. The states $(0,0)$ and $(1,1)$ (one species lost from the metacommunity) are absorbing.

**Operator.** With $M=\begin{pmatrix}d&-d\\-1&1\end{pmatrix}$ define

$$L_du(x)=\frac{x_1(1-x_1)}{2}\,u_{x_1x_1}+\frac{x_2(1-x_2)}{2d}\,u_{x_2x_2}-\kappa\,Mx\cdot\nabla u .$$

**Extinction time.** Let $\tau_N$ be the polynomial interpolating the mean extinction times of the chain on the grid. The extinction time is the time, counted at $\delta t=1/N$ per step, at which the chain first reaches $(0,0)$ or $(1,1)$. When $\tau_N$ converges as $N\to\infty$, its limit $\tau$ is the solution of $-L_d\tau=1$ vanishing at $(0,0)$ and $(1,1)$. Write $\tau_{d,\kappa}$ for $\tau$ when its dependence on $d$ and $\kappa$ matters.

**Proposition.** Assume that $\tau_N$ converges as $N\to\infty$. Assume also that $\tau$ is smooth up to the boundary of $\mathcal D$ except at $(0,0)$ and $(1,1)$, so that the comparison principle applies to it (a regularity the source admits without proof). Then, for fixed $d$, $\tau_{d,\kappa}(x)\to+\infty$ as $\kappa\to0$ at every $x\ne(0,0),(1,1)$.

## Depends on

- [Neutral Wright–Fisher transition matrix](../../wright-fisher-markov-chain/wright-fisher.md)
- [Limit equation for the two-patch extinction time](limit-equation-for-the-two-patch-extinction-time.md)

## Proof depends on

- [Comparison principles for the two-patch operator](comparison-principles-for-the-two-patch-operator.md)

## Sources

- Gauthier Delvoye, Olivier Goubet and Frédéric Paccaut, "Comparison principles and applications to mathematical modelling of vegetal meta-communities", arXiv:2004.01417 (2020), Proposition 4.4 (locators follow arXiv v3), <https://doi.org/10.48550/arXiv.2004.01417>; published in *Mathematics in Engineering* 4(5) (2022), <https://doi.org/10.3934/mine.2022035>.
