# Master equation of the bursty protein network

This page is about the evolution equation for the probability density of the protein levels in the bursty protein network model. That equation describes how the time-dependent distribution of the model changes in time.

**Setting.** The protein levels $P(t) = (P_1(t), \dots, P_n(t)) \in \mathbb{R}_+^n$ of $n$ genes evolve as follows. Between bursts each $P_i$ decays at rate $d_{1,i}$, so $P_i' = -d_{1,i} P_i$. At rate $k^\theta_{\mathrm{on},i}(P)$, $P_i$ jumps by an independent exponential burst size $h$ with density $c_i e^{-c_i h}$. The burst-rate functions are

$$k^\theta_{\mathrm{on},i}(P) = k_{0,i} + (k_{1,i} - k_{0,i})\,\sigma_i^\theta(P), \qquad \sigma^\theta_i(P) = \Big(1 + \exp\big(-\beta_i - \textstyle\sum_{j} \theta_{ij} P_j\big)\Big)^{-1},$$

with $0 < k_{0,i} < k_{1,i}$, basal activity $\beta_i$ and network matrix $\theta = (\theta_{ij})$. Here $x \in \mathbb{R}_+^n$ is a point of the protein space, and $e_i$ is the vector of size $n$ with entry $1$ at position $i$ and $0$ elsewhere.

**Proposition.** The density $u(t, x)$ of $P(t)$ satisfies the integro-differential equation

$$\partial_t u(t,x) = \sum_{i=1}^n \Big[ \partial_{x_i}\big(d_{1,i} x_i\, u(t,x)\big) + \int_0^{x_i} k^\theta_{\mathrm{on},i}(x - h e_i)\, u(t, x - h e_i)\, c_i e^{-c_i h}\, dh - k^\theta_{\mathrm{on},i}(x)\, u(t,x) \Big].$$

## Expansion

The drift term $\partial_{x_i}(d_{1,i}x_i u)$ is the Liouville transport for exponential decay. The integral is the inflow of probability from states $x - he_i$ that burst by $h$ (density $c_i e^{-c_i h}$). The last term is the outflow from $x$ at rate $k_{\mathrm{on},i}$.

## Sources

- E. Ventre, "Reverse engineering of a mechanistic model of gene expression using metastability and temporal dynamics", *In Silico Biology* 14(3–4) (2021) 89–113. Appendix B, Eq. (18). <https://doi.org/10.3233/isb-210226>. PMCID: PMC8842760.
