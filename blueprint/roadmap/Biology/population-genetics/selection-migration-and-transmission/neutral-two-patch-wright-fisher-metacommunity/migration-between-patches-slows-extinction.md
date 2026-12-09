# Migration between patches slows extinction

This page concerns the large-population limit of a neutral two-patch Wright–Fisher metacommunity linked by migration. It compares the mean time until one of two species is lost there with the mean time in a single merged patch of the same total capacity.

**Model.** Two habitat patches (forest patches joined by a corridor) host $N_1=N$ and $N_2=dN$ plants, $0<d\le1$, of two neutral species $\alpha,\beta$. Let $x=(x_1,x_2)\in\mathcal{D}=[0,1]^2$ be the frequencies of $\alpha$ in the two patches. With time step $\delta t=1/N$, one step is a deterministic exchange followed by independent Wright–Fisher resampling in each patch:

$$x_1\mapsto(1-\kappa d\,\delta t)x_1+\kappa d\,\delta t\,x_2,\qquad x_2\mapsto\kappa\,\delta t\,x_1+(1-\kappa\,\delta t)x_2,$$

then $Nx_1\sim\mathrm{Bin}(N,x_1)$ and $dNx_2\sim\mathrm{Bin}(dN,x_2)$ independently, where $\kappa>0$ is the exchange rate. The states $(0,0)$ and $(1,1)$ (one species lost from the metacommunity) are absorbing.

**Operator.** With $M=\begin{pmatrix}d&-d\\-1&1\end{pmatrix}$ define

$$L_du(x)=\frac{x_1(1-x_1)}{2}\,u_{x_1x_1}+\frac{x_2(1-x_2)}{2d}\,u_{x_2x_2}-\kappa\,Mx\cdot\nabla u .$$

**Extinction time.** Let $\tau_N$ be the polynomial interpolating the mean extinction times of the chain on the grid. The extinction time is the time, counted at $\delta t=1/N$ per step, at which the chain first reaches $(0,0)$ or $(1,1)$. When $\tau_N$ converges as $N\to\infty$, its limit $\tau$ is the solution of $-L_d\tau=1$ vanishing at $(0,0)$ and $(1,1)$. A *subsolution* of $-L_d\tau=1$ is a function $v$ vanishing at $(0,0)$ and $(1,1)$ with $-L_dv\le1$.

**Theorem.** Assume that $\tau_N$ converges as $N\to\infty$. Assume in addition that $\tau$ is smooth up to the boundary of $\mathcal D$ except at $(0,0)$ and $(1,1)$, so that the comparison principle applies to it (a regularity the source admits without proof). Let $H(z)=-2\big(z\ln z+(1-z)\ln(1-z)\big)$ and $z=(x_1+dx_2)/(1+d)$. The mean extinction time of a single merged patch of capacity $(1+d)N$, $\underline\tau=(1+d)H(z)$, is a subsolution, so $\underline\tau\le\tau$: splitting the community into two patches linked by migration never shortens the mean time to loss of a species.

## Depends on

- [Neutral Wright–Fisher transition matrix](../../wright-fisher-markov-chain/wright-fisher.md)
- [Limit equation for the two-patch extinction time](limit-equation-for-the-two-patch-extinction-time.md)

## Proof depends on

- [Comparison principles for the two-patch operator](comparison-principles-for-the-two-patch-operator.md)

## Expansion

A direct computation gives

$$-L_d\underline\tau=\frac{x_1(1-x_1)+d\,x_2(1-x_2)}{(1+d)\,z(1-z)}\le1$$

by concavity of $x(1-x)$, and the elliptic comparison principle turns the subsolution into a lower bound.

## Sources

- Gauthier Delvoye, Olivier Goubet and Frédéric Paccaut, "Comparison principles and applications to mathematical modelling of vegetal meta-communities", arXiv:2004.01417 (2020), Theorem 4.3 (regularity assumption: Remark 4.2) (locators follow arXiv v3), <https://doi.org/10.48550/arXiv.2004.01417>; published in *Mathematics in Engineering* 4(5) (2022), <https://doi.org/10.3934/mine.2022035>.
