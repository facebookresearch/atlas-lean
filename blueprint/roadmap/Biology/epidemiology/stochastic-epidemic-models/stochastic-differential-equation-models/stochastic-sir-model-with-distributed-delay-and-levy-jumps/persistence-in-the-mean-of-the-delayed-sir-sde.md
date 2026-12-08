# Persistence in the mean of the delayed SIR SDE

This page concerns the stochastic SIR model with distributed delay, Brownian noise and Lévy jumps. It asks which threshold condition on the parameters and noise intensities keeps the infected population $I$ positive on average over long times.

**Setting.** In the SIR model with susceptible population $S$, infected population $I$, recruitment $A>0$, natural death rates $\mu_1,\mu_2>0$, recovery rate $\gamma>0$ and transmission $\beta>0$, infection is driven by the delayed force $\mathcal D(t)=\int_{-\infty}^t\eta e^{-\eta(t-s)}I(s)\,ds$ (a Gamma, here exponential, memory kernel with fading rate $\eta>0$). The linear chain trick turns the deterministic delay model into an ODE whose threshold is

$$\mathcal T^\star=\frac{\beta A}{\mu_1(\mu_2+\gamma)}.$$

Perturbing each equation by Brownian noise $\sigma_iX\,dW_i$ with positive noise intensities $\sigma_1,\sigma_2,\sigma_4>0$ and compensated Poisson jumps $\int_{\mathcal U}\lambda_i(u)X(t^-)\,\widetilde N(dt,du)$ with bounded continuous jump coefficients $\lambda_i$ ($i=1,2,4$) gives the system below. Here $X$ stands for $S$, $I$ or $\mathcal D$ for $i=1,2,4$ respectively, and $X(t^-)$ is its left limit at $t$. $W_1,W_2,W_4$ are mutually independent Brownian motions that are also independent of the Poisson random measure $N$ (with finite characteristic Lévy measure $\nu$ on a measurable subset $\mathcal U\subset(0,\infty)$, $\nu(\mathcal U)<\infty$, and compensated measure $\widetilde N(dt,du)=N(dt,du)-\nu(du)\,dt$):

$$dS=(A-\mu_1S-\beta S\mathcal D)\,dt+\sigma_1S\,dW_1+\int_{\mathcal U}\lambda_1(u)S(t^-)\widetilde N(dt,du),$$

$$dI=(\beta S\mathcal D-(\mu_2+\gamma)I)\,dt+\sigma_2I\,dW_2+\int_{\mathcal U}\lambda_2(u)I(t^-)\widetilde N(dt,du),$$

$$d\mathcal D=\eta(I-\mathcal D)\,dt+\sigma_4\mathcal D\,dW_4+\int_{\mathcal U}\lambda_4(u)\mathcal D(t^-)\widetilde N(dt,du).$$

Assume $(\mathcal H_1)$: $\int_{\mathcal U}\lambda_i^2\,d\nu<\infty$, and $(\mathcal H_2)$: $1+\lambda_i>0$ and $\int_{\mathcal U}(\lambda_i-\ln(1+\lambda_i))\,d\nu<\infty$, for $i=1,2,4$, and write

$$\bar\sigma_i=\tfrac12\sigma_i^2+\int_{\mathcal U}\big(\lambda_i(u)-\ln(1+\lambda_i(u))\big)\,\nu(du).$$

The source also assumes the following, with $\bar\sigma:=\max\{\sigma_1^2,\sigma_2^2,\sigma_4^2\}$, $\vartheta:=\min\{\mu_1,\mu_2+\gamma-\eta,\eta\}$, $\bar\lambda(u):=\max_i\lambda_i(u)$, $\underline\lambda(u):=\min_i\lambda_i(u)$ ($i=1,2,4$), $\hat\zeta_p:=(1+\bar\lambda)^p-1-p\bar\lambda$, $\check\zeta_p:=(1+\underline\lambda)^p-1-p\underline\lambda$ and $\ell_p:=\int_{\mathcal U}\max\{\hat\zeta_p,\check\zeta_p\}\,d\nu$:

- $(\mathcal H_3)$: $\int_{\mathcal U}\big[\ln(1+\lambda_i(u))\big]^2\nu(du)<\infty$ for $i=1,2,4$;
- $(\mathcal H_4)$: $\int_{\mathcal U}\big[(1+\bar\lambda(u))^2-1\big]^2\nu(du)<\infty$;
- $(\mathcal H_5)$: there is $p>2$ with $\chi_{1,p}:=\vartheta-\frac{p-1}2\bar\sigma-\frac1p\ell_p>0$.

Let

$$\widetilde{\mathcal T}^\star=\beta\,\frac{A}{\mu_1+\bar\sigma_1}\Big((\mu_2+\gamma+\bar\sigma_2)+\beta\,\frac{A}{\mu_1+\bar\sigma_1}\,\frac{\bar\sigma_4}{\eta}\Big)^{-1}.$$

**Theorem.** Assume $(\mathcal H_1)$–$(\mathcal H_5)$. If $\widetilde{\mathcal T}^\star>1$, then $\liminf_{t\to\infty}\frac1t\int_0^tI(s)\,ds>0$ almost surely.

With no noise ($\bar\sigma_i=0$), $\widetilde{\mathcal T}^\star$ reduces to $\mathcal T^\star$: noise and jumps raise the effective death and removal rates by $\bar\sigma_i$ and so make persistence harder.

## Expansion

For persistence, apply Itô's formula with jumps to $\ln I$ and $\ln\mathcal D$ with weights chosen from the linear chain: the jump terms contribute exactly $-\bar\sigma_i$ to the drift, and comparing $S$ with the solution $\psi$ of the disease-free stochastic logistic-type equation $d\psi=(A-\mu_1\psi)dt+\dots$, whose time averages satisfy $\frac1t\int_0^t\psi\to A/\mu_1$, gives a lower bound on $\frac1t\int_0^tI$ that is positive exactly when $\widetilde{\mathcal T}^\star>1$.

## Sources

- Driss Kiouach, Yassine Sabbar, "The long-time behaviour of a stochastic SIR epidemic model with distributed delay and multidimensional Lévy jumps", arXiv:2003.08219 (2020), Theorem 3.10 (Subsection 3.2), <https://doi.org/10.48550/arXiv.2003.08219>.
