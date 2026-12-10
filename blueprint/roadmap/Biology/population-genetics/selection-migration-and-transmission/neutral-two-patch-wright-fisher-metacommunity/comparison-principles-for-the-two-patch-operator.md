# Comparison principles for the two-patch operator

This page concerns the diffusion operator that arises as the large-population limit of a neutral two-patch Wright–Fisher metacommunity. It asks whether that operator obeys parabolic and elliptic comparison principles, even though only the two absorbing corners of the square carry boundary information.

**Model.** Two habitat patches (forest patches joined by a corridor) host $N_1=N$ and $N_2=dN$ plants, $0<d\le1$, of two neutral species $\alpha,\beta$. Let $x=(x_1,x_2)\in\mathcal{D}=[0,1]^2$ be the frequencies of $\alpha$ in the two patches. With time step $\delta t=1/N$, one step is a deterministic exchange followed by independent Wright–Fisher resampling in each patch:

$$x_1\mapsto(1-\kappa d\,\delta t)x_1+\kappa d\,\delta t\,x_2,\qquad x_2\mapsto\kappa\,\delta t\,x_1+(1-\kappa\,\delta t)x_2,$$

then $Nx_1\sim\mathrm{Bin}(N,x_1)$ and $dNx_2\sim\mathrm{Bin}(dN,x_2)$ independently, where $\kappa>0$ is the exchange rate. The states $(0,0)$ and $(1,1)$ (one species lost from the metacommunity) are absorbing.

**Operator.** With $M=\begin{pmatrix}d&-d\\-1&1\end{pmatrix}$ define

$$L_du(x)=\frac{x_1(1-x_1)}{2}\,u_{x_1x_1}+\frac{x_2(1-x_2)}{2d}\,u_{x_2x_2}-\kappa\,Mx\cdot\nabla u .$$

**Domain and comparison principles.** Let $E=\{f\in C(\mathcal D): f(0,0)=f(1,1)=0\}$. Let $P_{\delta t}f(x)=\mathbb E\big(f(x^{n+1})\mid x^n=x\big)$ be the one-step transition operator of the chain (exchange, then resampling). The domain $D(L_d)$ is the set of $f\in E$ such that $(P_{\delta t}f-f)/\delta t\to L_df$ in $E$ as $\delta t\to0$.

- The *parabolic comparison principle* for $L_d$ says the following. If $u\in C(\mathbb R^+,D(L_d))$ satisfies $u_t-L_du\ge0$ in $\mathbb R^+\times[0,1]^2$ and $u(0,x)=f(x)\ge0$ for $x\in[0,1]^2$, then $u(t,x)\ge0$.
- The *elliptic comparison principle* says that if $u\in D(L_d)$ satisfies $-L_du\ge0$ in $[0,1]^2$, then $u\ge0$.

**Theorem.** $L_d$ satisfies parabolic and elliptic comparison principles.

## Depends on

- [Neutral Wright–Fisher transition matrix](../../wright-fisher-markov-chain/wright-fisher.md)

## Proof depends on

None.

## Sources

- Gauthier Delvoye, Olivier Goubet and Frédéric Paccaut, "Comparison principles and applications to mathematical modelling of vegetal meta-communities", arXiv:2004.01417 (2020), Theorem 3.10 (locators follow arXiv v3), <https://doi.org/10.48550/arXiv.2004.01417>; published in *Mathematics in Engineering* 4(5) (2022), <https://doi.org/10.3934/mine.2022035>.
