# Well-posedness of the delayed SIR SDE with jumps

This page concerns the stochastic SIR model with distributed delay, driven by Brownian noise and Lévy jumps, in its reduced form for $S$, $I$ and the delayed force $\mathcal D$. It asks whether this jump-diffusion system has a solution for all time that stays positive.

**Setting.** In the SIR model with susceptible population $S$, infected population $I$, recruitment $A>0$, natural death rates $\mu_1,\mu_2>0$, recovery rate $\gamma>0$ and transmission $\beta>0$, infection is driven by the delayed force $\mathcal D(t)=\int_{-\infty}^t\eta e^{-\eta(t-s)}I(s)\,ds$ (a Gamma, here exponential, memory kernel with fading rate $\eta>0$). The linear chain trick turns the deterministic delay model into an ODE.

Perturbing each equation by Brownian noise $\sigma_iX\,dW_i$ with positive noise intensities $\sigma_1,\sigma_2,\sigma_4>0$ and compensated Poisson jumps $\int_{\mathcal U}\lambda_i(u)X(t^-)\,\widetilde N(dt,du)$ with bounded continuous jump coefficients $\lambda_i$ ($i=1,2,4$) gives the system below. Here $X$ stands for $S$, $I$ or $\mathcal D$ for $i=1,2,4$ respectively, and $X(t^-)$ is its left limit at $t$. $W_1,W_2,W_4$ are mutually independent Brownian motions that are also independent of the Poisson random measure $N$ (with finite characteristic Lévy measure $\nu$ on a measurable subset $\mathcal U\subset(0,\infty)$, $\nu(\mathcal U)<\infty$, and compensated measure $\widetilde N(dt,du)=N(dt,du)-\nu(du)\,dt$):

$$dS=(A-\mu_1S-\beta S\mathcal D)\,dt+\sigma_1S\,dW_1+\int_{\mathcal U}\lambda_1(u)S(t^-)\widetilde N(dt,du),$$

$$dI=(\beta S\mathcal D-(\mu_2+\gamma)I)\,dt+\sigma_2I\,dW_2+\int_{\mathcal U}\lambda_2(u)I(t^-)\widetilde N(dt,du),$$

$$d\mathcal D=\eta(I-\mathcal D)\,dt+\sigma_4\mathcal D\,dW_4+\int_{\mathcal U}\lambda_4(u)\mathcal D(t^-)\widetilde N(dt,du).$$

Assume $(\mathcal H_1)$: $\int_{\mathcal U}\lambda_i^2\,d\nu<\infty$, and $(\mathcal H_2)$: $1+\lambda_i>0$ and $\int_{\mathcal U}(\lambda_i-\ln(1+\lambda_i))\,d\nu<\infty$, for $i=1,2,4$. Write $\mathbb R^3_+$ for the set of triples $(S,I,\mathcal D)$ of positive numbers.

**Theorem.** Under $(\mathcal H_1)$–$(\mathcal H_2)$, for every initial value in $\mathbb R^3_+$ there is a unique global solution, which stays in $\mathbb R^3_+$ almost surely.

## Expansion

Global positivity uses a logarithmic Lyapunov function and a stopping-time argument; hypothesis $1+\lambda_i>0$ keeps jumps from crossing zero.

## Sources

- Driss Kiouach, Yassine Sabbar, "The long-time behaviour of a stochastic SIR epidemic model with distributed delay and multidimensional Lévy jumps", arXiv:2003.08219 (2020), Theorem 2.1 (Section 2), <https://doi.org/10.48550/arXiv.2003.08219>.
