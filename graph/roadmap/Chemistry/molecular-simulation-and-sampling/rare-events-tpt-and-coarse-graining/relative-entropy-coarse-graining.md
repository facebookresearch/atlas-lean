# Relative Entropy Coarse-Graining and Maximum Likelihood

Minimizing the relative entropy of a coarse-grained model is equivalent to maximum likelihood on mapped atomistic configurations; its gradient is a difference of ensemble averages, a histogram pair basis yields pair-distribution matching, and it implies a Gibbs-Bogoliubov free-energy bound.

Let $\Gamma\subset\mathbb R^{3n}$ be a bounded open configuration domain with atomistic probability density $p$ on $\Gamma$, and let $M:\mathbb R^{3n}\to\mathbb R^{3N}$ be linear and surjective. Disintegrating Lebesgue measure along $M$ gives finite fibre measures $\sigma_R$ on $M^{-1}(R)\cap\Gamma$ with total mass $\Omega(R)$, and the mapped density is $p_{\mathrm{AA}}(R)=\int p d\sigma_R$ on $\Gamma_{\mathrm{CG}}=M(\Gamma)$. Assume $p_{\mathrm{AA}}>0$ on $\Gamma_{\mathrm{CG}}$ and $\int p|\log p|dr<\infty$. Let $\phi_1,\dots,\phi_K$ be bounded measurable functions on $\Gamma_{\mathrm{CG}}$ and, for $\theta\in\mathbb R^K$,

$$
U_\theta=\sum_{k=1}^K\theta_k\phi_k,\qquad p_\theta=e^{-\beta U_\theta}/Z_\theta,\qquad F_\theta=-\beta^{-1}\log Z_\theta .
$$

Define the mapping entropy $S_{\mathrm{map}}=\int_\Gamma p(r)\log\frac{p(r)\Omega(Mr)}{p_{\mathrm{AA}}(Mr)}dr$ and the relative entropy $S_{\mathrm{rel}}(\theta)=\int_\Gamma p(r)\log\frac{p(r)\Omega(Mr)}{p_\theta(Mr)}dr$.

(i) $S_{\mathrm{map}}\ge0$ does not depend on $\theta$, and $S_{\mathrm{rel}}(\theta)=\mathrm{KL}(p_{\mathrm{AA}}\Vert p_\theta)+S_{\mathrm{map}}=-\mathbb E_{\mathrm{AA}}[\log p_\theta(R)]+c$ with $c$ independent of $\theta$. Hence minimizers of $S_{\mathrm{rel}}$ are exactly maximizers of the expected log-likelihood of mapped configurations, and the empirical version is maximum likelihood estimation.

(ii) $S_{\mathrm{rel}}$ is smooth and convex on $\mathbb R^K$, with

$$
\partial_{\theta_k}S_{\mathrm{rel}}=\beta\big(\langle\phi_k\rangle_{\mathrm{AA}}-\langle\phi_k\rangle_\theta\big),\qquad \nabla^2S_{\mathrm{rel}}=\beta^2\mathrm{Cov}_\theta(\phi),
$$

and it is strictly convex when $\mathrm{Cov}_\theta(\phi)$ is positive definite for every $\theta$.

(iii) If $\phi_k(R)$ counts the pairs $I<J$ with $|R_I-R_J|\in[b_{k-1},b_k)$ for bins $0\le b_0<b_1<\dots<b_K$, then $\theta$ is stationary if and only if the coarse-grained model reproduces the expected atomistic pair counts in every bin, that is, the bin-averaged mapped pair distribution.

(iv) Writing $p_{\mathrm{AA}}=e^{-\beta W}/Z_W$ with $F_W=-\beta^{-1}\log Z_W$, one has $\beta^{-1}\mathrm{KL}(p_{\mathrm{AA}}\Vert p_\theta)=\langle U_\theta-W\rangle_{\mathrm{AA}}-(F_\theta-F_W)\ge0$, so $F_\theta-F_W\le\langle U_\theta-W\rangle_{\mathrm{AA}}$, with equality iff $U_\theta-W$ is almost everywhere constant.

## Context

Relative entropy minimization is a principal bottom-up strategy for building coarse-grained molecular models, unifying structure matching and information-theoretic model selection. Its likelihood interpretation connects coarse-graining with statistical learning, and its stationarity condition explains why structure-based methods reproduce pair correlations.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) is the chain rule for Kullback-Leibler divergence: $p$ disintegrates into its marginal $p_{\mathrm{AA}}$ and fibre conditionals, while $p_\theta(Mr)/\Omega(Mr)$ and $p_{\mathrm{AA}}(Mr)/\Omega(Mr)$ are densities with marginals $p_\theta$ and $p_{\mathrm{AA}}$ and uniform fibre conditionals, so $S_{\mathrm{map}}$ is a divergence, hence nonnegative, and the cross-entropy decomposition gives the likelihood form. Part (ii) follows from $S_{\mathrm{rel}}(\theta)=\beta\langle U_\theta\rangle_{\mathrm{AA}}+\log Z_\theta+c'$ and the standard derivatives of the log-partition function of an exponential family with bounded statistics, whose Hessian is a covariance matrix. Part (iii) is the stationarity condition of (ii) for the pair-count statistics, and (iv) is the direct expansion of $\mathrm{KL}$ with $\log p_{\mathrm{AA}}=-\beta W+\beta F_W$ and $\log p_\theta=-\beta U_\theta+\beta F_\theta$, together with nonnegativity of $\mathrm{KL}$ and its equality case. Prerequisites: disintegration of Lebesgue measure along linear maps, the chain rule for relative entropy, and convexity of log-partition functions of exponential families.

## Sources

- M. S. Shell, The relative entropy is fundamental to multiscale and inverse thermodynamic problems, J. Chem. Phys. 129 (2008) 144108. [doi:10.1063/1.2992060](https://doi.org/10.1063/1.2992060)
- A. Chaimovich, M. S. Shell, Coarse-graining errors and numerical optimization using a relative entropy framework, J. Chem. Phys. 134 (2011) 094112. [doi:10.1063/1.3557038](https://doi.org/10.1063/1.3557038)
