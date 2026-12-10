# Mean and correlation in the Yule–OU–jump model

This page concerns a trait on a random Yule phylogeny that is pulled toward an optimum between speciations and can jump at each speciation. It asks what the mean and variance of one tip, and the covariance and correlation of two tips, are in this constrained model.

**Model.** A phylogeny is a Yule tree with rate $\lambda=1$ conditioned on $n$ tips. In the Yule–Brownian-motion–jumps model a trait starts at the root value $X_0$ and evolves along each branch as Brownian motion with variance rate $\sigma_a^2$ (anagenetic change). At each speciation event, independently on each daughter lineage, a jump with mean $0$ and variance $\sigma_c^2<\infty$ is added with probability $p$ (cladogenetic change). A jump in exactly one randomly chosen daughter lineage at each speciation has the same first and second moments as this mechanism with $p=\tfrac12$. Below, $B$ is a standard Brownian motion, $\alpha>0$ is the rate of adaptation and $\theta$ is the optimum. Let $X$ be the trait of a uniformly chosen tip and $X_1,X_2$ the traits of two distinct uniformly chosen tips; all moments are unconditional on the tree. Put

$$\kappa=\frac{2p\sigma_c^2}{\sigma_a^2+2p\sigma_c^2},\qquad \delta=\frac{|X_0-\theta|}{\sqrt{\sigma_a^2/(2\alpha)}},\qquad b_{n,y}=\frac{\Gamma(n+1)\Gamma(y+1)}{\Gamma(n+y+1)}\ (y>-1),$$

with $\Gamma$ the gamma function and $H_n=\sum_{k=1}^{n}1/k$ the $n$-th harmonic number, and let

$$V^{(n)}_a(\alpha,\delta)=1-b_{n,2\alpha}+\delta^2\bigl(b_{n,2\alpha}-b_{n,\alpha}^2\bigr),\qquad V^{(n)}_c(\alpha)=1-(1+2\alpha)b_{n,2\alpha},$$

$$C^{(n)}_a(\alpha,\delta)=\begin{cases}\frac{2-(n+1)(2\alpha+1)b_{n,2\alpha}}{(n-1)(2\alpha-1)}-b_{n,2\alpha}+\delta^2\bigl(b_{n,2\alpha}-b_{n,\alpha}^2\bigr), & \alpha\neq\tfrac12,\\ \frac{2}{n-1}(H_n-1)-\frac{2}{n+1}+\delta^2\bigl(\frac{1}{n+1}-b_{n,1/2}^2\bigr), & \alpha=\tfrac12,\end{cases}$$

$$C^{(n)}_c(\alpha)=\begin{cases}\frac{2-(2\alpha n-2\alpha+2)(2\alpha+1)b_{n,2\alpha}}{(n-1)(2\alpha-1)}, & \alpha\neq\tfrac12,\\ \frac{2}{n-1}\Bigl(H_n-\frac{5n-1}{2(n+1)}\Bigr), & \alpha=\tfrac12.\end{cases}$$

Here $V^{(n)}_a$ and $C^{(n)}_a$ are the anagenetic parts and $V^{(n)}_c$ and $C^{(n)}_c$ the cladogenetic parts.

**Theorem.** If the Brownian motion is replaced by an Ornstein–Uhlenbeck process $dX=-\alpha(X-\theta)dt+\sigma_a dB$ and one daughter lineage receives a jump at each speciation, the mean is $\mathbb{E}[X]=b_{n,\alpha}X_0+(1-b_{n,\alpha})\theta$ with $b_{n,\alpha}=\Gamma(n+1)\Gamma(\alpha+1)/\Gamma(n+\alpha+1)$, and the variance, covariance and correlation are explicit $\kappa$-weighted mixtures of an anagenetic and a cladogenetic part:

$$\operatorname{Var}[X]=\frac{\sigma_a^2+2p\sigma_c^2}{2\alpha}\Bigl((1-\kappa)V^{(n)}_a(\alpha,\delta)+\kappa V^{(n)}_c(\alpha)\Bigr),\qquad \operatorname{Cov}[X_1,X_2]=\frac{\sigma_a^2+2p\sigma_c^2}{2\alpha}\Bigl((1-\kappa)C^{(n)}_a(\alpha,\delta)+\kappa C^{(n)}_c(\alpha)\Bigr),$$

$$\rho_n=\frac{(1-\kappa)C^{(n)}_a(\alpha,\delta)+\kappa C^{(n)}_c(\alpha)}{(1-\kappa)V^{(n)}_a(\alpha,\delta)+\kappa V^{(n)}_c(\alpha)}.$$

## Depends on

None.

## Proof depends on

- [Speciation event counts on a conditioned Yule tree](speciation-event-counts-on-a-conditioned-yule-tree.md)

## Sources

- Krzysztof Bartoszek, "Quantifying the effects of anagenetic and cladogenetic evolution", arXiv:1305.2378 (2013), Section 3.2 (Constrained model), Theorem 3.2, with its proof in Appendix A, <https://doi.org/10.48550/arXiv.1305.2378>. Published version: Mathematical Biosciences 254 (2014), 42–57, <https://doi.org/10.1016/j.mbs.2014.06.002>; locators above refer to the arXiv version.
