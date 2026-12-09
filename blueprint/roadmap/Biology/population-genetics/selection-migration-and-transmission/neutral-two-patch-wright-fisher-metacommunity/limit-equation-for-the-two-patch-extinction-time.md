# Limit equation for the two-patch extinction time

This page concerns the mean time until one of two neutral species is lost from a two-patch Wright–Fisher metacommunity with migration between the patches. It asks which equation the large-population limit of this mean extinction time satisfies.

**Model.** Two habitat patches (forest patches joined by a corridor) host $N_1=N$ and $N_2=dN$ plants, $0<d\le1$, of two neutral species $\alpha,\beta$. Let $x=(x_1,x_2)\in\mathcal{D}=[0,1]^2$ be the frequencies of $\alpha$ in the two patches. With time step $\delta t=1/N$, one step is a deterministic exchange followed by independent Wright–Fisher resampling in each patch:

$$x_1\mapsto(1-\kappa d\,\delta t)x_1+\kappa d\,\delta t\,x_2,\qquad x_2\mapsto\kappa\,\delta t\,x_1+(1-\kappa\,\delta t)x_2,$$

then $Nx_1\sim\mathrm{Bin}(N,x_1)$ and $dNx_2\sim\mathrm{Bin}(dN,x_2)$ independently, where $\kappa>0$ is the exchange rate. The states $(0,0)$ and $(1,1)$ (one species lost from the metacommunity) are absorbing.

**Operator.** With $M=\begin{pmatrix}d&-d\\-1&1\end{pmatrix}$ define

$$L_du(x)=\frac{x_1(1-x_1)}{2}\,u_{x_1x_1}+\frac{x_2(1-x_2)}{2d}\,u_{x_2x_2}-\kappa\,Mx\cdot\nabla u .$$

**Extinction time.** The extinction time $\Theta_N$ is the time, counted at $\delta t=1/N$ per step, at which the chain first reaches $(0,0)$ or $(1,1)$. Let $T_N$ be the vector of mean extinction times $\mathbb E_x(\Theta_N)$ at the grid points $x$ other than $(0,0)$ and $(1,1)$. Let $\tau_N$ be the polynomial interpolating the mean extinction times of the chain on the grid, of degree $N$ in $x_1$ and $x_2$. The elliptic comparison principle for $L_d$ states that a function $u$ in the domain of $L_d$ with $-L_du\ge0$ on $\mathcal D$ is nonnegative.

**Theorem.** If $\tau_N$ converges as $N\to\infty$ (an assumption the source makes and does not prove), the limit is the solution $\tau$ of $-L_d\tau=1$ vanishing at $(0,0)$ and $(1,1)$, which is unique by the elliptic comparison principle.

## Depends on

- [Neutral Wright–Fisher transition matrix](../../wright-fisher-markov-chain/wright-fisher.md)
- [Comparison principles for the two-patch operator](comparison-principles-for-the-two-patch-operator.md)

## Proof depends on

- [Comparison principles for the two-patch operator](comparison-principles-for-the-two-patch-operator.md)

## Expansion

The mean absorption time solves $N(I-\tilde P_N)T_N=\mathbf{1}$, where $\tilde P_N$ is the transition matrix of the chain restricted to the non-absorbing states. This equation is the discrete analogue of $-L_d\tau=1$.

## Sources

- Gauthier Delvoye, Olivier Goubet and Frédéric Paccaut, "Comparison principles and applications to mathematical modelling of vegetal meta-communities", arXiv:2004.01417 (2020), Section 4.1, Theorem 4.1 (locators follow arXiv v3), <https://doi.org/10.48550/arXiv.2004.01417>; published in *Mathematics in Engineering* 4(5) (2022), <https://doi.org/10.3934/mine.2022035>.
