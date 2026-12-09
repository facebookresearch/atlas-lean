# Hydrodynamic limit of a two-patch metacommunity

This page concerns the large-population limit of a neutral two-patch Wright–Fisher metacommunity, in which a deterministic migration step between the patches alternates with resampling in each patch. It asks what the expectations of functions of the state converge to as the population grows and the time step shrinks.

**Model.** Two habitat patches (forest patches joined by a corridor) host $N_1=N$ and $N_2=dN$ plants, $0<d\le1$, of two neutral species $\alpha,\beta$. Let $x=(x_1,x_2)\in\mathcal{D}=[0,1]^2$ be the frequencies of $\alpha$ in the two patches. With time step $\delta t=1/N$, one step is a deterministic exchange followed by independent Wright–Fisher resampling in each patch:

$$x_1\mapsto(1-\kappa d\,\delta t)x_1+\kappa d\,\delta t\,x_2,\qquad x_2\mapsto\kappa\,\delta t\,x_1+(1-\kappa\,\delta t)x_2,$$

then $Nx_1\sim\mathrm{Bin}(N,x_1)$ and $dNx_2\sim\mathrm{Bin}(dN,x_2)$ independently, where $\kappa>0$ is the exchange rate. The states $(0,0)$ and $(1,1)$ (one species lost from the metacommunity) are absorbing.

**Operator.** With $M=\begin{pmatrix}d&-d\\-1&1\end{pmatrix}$ define

$$L_du(x)=\frac{x_1(1-x_1)}{2}\,u_{x_1x_1}+\frac{x_2(1-x_2)}{2d}\,u_{x_2x_2}-\kappa\,Mx\cdot\nabla u .$$

**Expectations along the chain.** Let $x^n$ be the state after $n$ steps, and let $x^t$ be its continuous interpolation, piecewise linear in time, with $x^t=x^n$ at $t=n\,\delta t$. The function is interpolated analogously in space off the grid. For a function $f$ on $\mathcal D$ set $u_N(t,x)=\mathbb E\big(f(x^t)\mid x^0=x\big)$, and fix $T>0$.

**Theorem.** For $f\in C^2(\mathcal{D})$ vanishing at $(0,0)$ and $(1,1)$, the expectations $u_N(t,x)$ of $f$ along the chain converge uniformly on $[0,T]\times\mathcal{D}$ to the solution of $\partial_tu=L_du$, $u(0)=f$.

## Depends on

- [Neutral Wright–Fisher transition matrix](../../wright-fisher-markov-chain/wright-fisher.md)

## Proof depends on

- [Comparison principles for the two-patch operator](comparison-principles-for-the-two-patch-operator.md)

## Expansion

The migration step is a stochastic matrix $I-\frac{\kappa}{N}M$, contributing the drift $-\kappa Mx$ at rate $N$, while the Bernstein (binomial) resampling contributes the Wright–Fisher variances $x_i(1-x_i)/N_i$ per step; the two scale together when $\delta t=1/N$.

## Sources

- Gauthier Delvoye, Olivier Goubet and Frédéric Paccaut, "Comparison principles and applications to mathematical modelling of vegetal meta-communities", arXiv:2004.01417 (2020), Theorem 3.1 (locators follow arXiv v3), <https://doi.org/10.48550/arXiv.2004.01417>; published in *Mathematics in Engineering* 4(5) (2022), <https://doi.org/10.3934/mine.2022035>.
