# Reproduction number and bifurcation in an age- and infection-age-structured malaria model

**Model.** Humans are susceptible $S_h(t,a)$, infected $I_h(t,a,\tau)$ (age $a$, time since infection $\tau$) or recovered $R_h(t,a,\eta)$ (time since recovery $\eta$); mosquitoes are susceptible $S_m(t,a)$ or infected $I_m(t,a,\tau)$. Humans and mosquitoes are recruited at rates $\Lambda_h, \Lambda_m$ and die at age-dependent rates $\mu_h(a), \mu_m(a)$; infected humans recover at rate $\gamma_h(a,\tau)$ and die of the disease at rate $\nu_h(a,\tau)$, infected mosquitoes die of infection at rate $\nu_m(a,\tau)$, and recovered humans lose immunity at rate $k_h(a,\eta)$, returning to $S_h$. Transmission occurs through bites at rate $\theta$, with per-bite transmission probabilities $\beta_m(a,\tau)$ (mosquito to human) and $\beta_h(a,\tau)$ (human to mosquito) depending on the infector's age and infection age; each population evolves by transport in $(a,\tau,\eta)$ with these rates and with new infections entering at $\tau = 0$. Let $\pi_h(a) = e^{-\int_0^a\mu_h}$, $\pi_m(a) = e^{-\int_0^a\mu_m}$, and

$$\mathcal K_{h\to m}(\xi,\tau) = \beta_h(\tau+\xi,\tau)\,e^{-\int_0^\tau(\nu_h+\gamma_h)(\sigma+\xi,\sigma)\,d\sigma}\,\frac{\pi_h(\xi+\tau)}{\int_0^\infty\pi_h}, \qquad \mathcal K_{m\to h}(\xi,\tau) = \beta_m(\tau+\xi,\tau)\,e^{-\int_0^\tau\nu_m(\sigma+\xi,\sigma)\,d\sigma}\,\frac{\pi_m(\xi+\tau)}{\int_0^\infty\pi_m},$$

the infectiousness of an infected human (resp. mosquito) of age $\xi + \tau$ and infection age $\tau$.

**Theorem.** Assume (the source's Assumption 3.1) that $\Lambda_h, \Lambda_m, \theta > 0$ are constants; that $\mu_h, \mu_m$ and $\nu_h, \nu_m$ are bounded and nonnegative, with $\mu_h(a) \ge \mu_0$ and $\mu_m(a) \ge \mu_0$ for all $a$ and some constant $\mu_0 > 0$; that $\beta_h, \beta_m, \gamma_h, k_h$ are bounded and nonnegative; and that the initial data are bounded and nonnegative with positive total initial susceptible human and mosquito masses. Fix $\bar\varepsilon \in \big(0, \Lambda_h/(\|\mu_h\|_{L^\infty} + \|\nu_h\|_{L^\infty} + \|k_h\|_{L^\infty} + \|\gamma_h\|_{L^\infty})\big)$. Then the model generates a global, bounded, positive semiflow on the states whose total human mass $\int S_h + \iint I_h + \iint R_h$ is at least $\bar\varepsilon$, and there is a disease-free equilibrium $E_0$ with $S^0_h = \Lambda_h\pi_h$, $S^0_m = \Lambda_m\pi_m$. Assuming $\beta_h, \beta_m$ are not identically zero on $\{(s+\tau,\tau)\}$, the basic reproduction number (spectral radius of the next-generation operator) satisfies

$$\mathcal R_0^2 = \frac{\Lambda_m\int_0^\infty\pi_m}{\Lambda_h\int_0^\infty\pi_h}\ \times\ \theta^2\int_0^\infty\!\!\int_0^\infty\mathcal K_{m\to h}(\xi,\tau)\,d\xi\,d\tau\ \times\ \int_0^\infty\!\!\int_0^\infty\mathcal K_{h\to m}(\xi,\tau)\,d\xi\,d\tau,$$

the product of the vector-to-host ratio, the mosquito-to-human transmission and the human-to-mosquito transmission per bite; and

1. $E_0$ is unstable if $\mathcal R_0 > 1$ and locally asymptotically stable if $\mathcal R_0 < 1$;
2. if $\mu_h, \nu_h, \gamma_h, k_h$ and $\beta_h$ do not depend on human age (the source's Assumption 3.5), then for $\mathcal R_0 > 1$ an endemic equilibrium exists; and if

$$\int_0^\infty\pi_h(\tau)\,e^{-\int_0^\tau(\nu_h+\gamma_h)(s)\,ds}\Big(\frac{\nu_h(\tau)}{\mu_h} - 1\Big)\,d\tau \le 0,$$

an endemic equilibrium exists if and only if $\mathcal R_0 > 1$, and it is then unique.

## Depends on

- [Spectral bound and reproduction number for infinite-dimensional population structure](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/spectral-bound-and-reproduction-number-for-infinite-dimensional-structure.md)

## Expansion

Linearizing at $E_0$ and integrating the transport equations along characteristics expresses new infections in each species as an integral operator applied to new infections in the other; the composition human $\to$ mosquito $\to$ human is rank one in the age variables after normalization by the stationary age distributions, so its spectral radius is the product of the three scalar factors, which is $\mathcal R_0^2$ (two generations of transmission). Local stability follows from the characteristic equation of this renewal system. Under Assumption 3.5, $\mu_h$ is a constant and $\pi_h(\tau) = e^{-\mu_h\tau}$. Write $c_1(\tau) = \pi_h(\tau)\,e^{-\int_0^\tau(\nu_h+\gamma_h)(s)\,ds}$, $c_2 = \theta\int_0^\infty\beta_hc_1$, and

$$\Phi(K) = \int_0^\infty\!\!\int_\tau^\infty\beta_m(a,\tau)\,\pi_m(a)\,e^{-\int_0^\tau\nu_m(s+a-\tau,s)\,ds}\,e^{-(a-\tau)c_2K}\,da\,d\tau.$$

Solving the stationary transport equations in terms of the scaled human force of infection $K$ (with $i_h^*(\tau) = Kc_1(\tau)$) shows that an endemic equilibrium exists if and only if $f(\mathcal R_0^2, K) = 1$ for some $K > 0$, where, as in the source's eq. (14),

$$f(R,K) = R\Big(1 + \frac{K}{\mu_h}\int_0^\infty\nu_hc_1\Big)\,\frac{\Phi(K)}{\Phi(0)}\,\Big[1 - K\int_0^\infty c_1(\tau)\Big(1 + \gamma_h(\tau)\int_0^\infty\pi_h(\eta)\,e^{-\int_0^\eta k_h}\,d\eta\Big)d\tau\Big].$$

Since $f(R,0) = R$, $f$ vanishes at the right end of the admissible range of $K$, and $f$ is strictly decreasing in $K$ under the integral condition above, this gives statement 2. The direction of the bifurcation at $\mathcal R_0 = 1$ is decided by

$$C_{\mathrm{bif}} = \partial_Kf(1,0) = \frac{c_2}{\Phi(0)}\int_0^\infty\!\!\int_\tau^\infty\beta_m(a,\tau)(\tau-a)\,\pi_m(a)\,e^{-\int_0^\tau\nu_m(s+a-\tau,s)\,ds}\,da\,d\tau - \int_0^\infty\gamma_hc_1\int_0^\infty\pi_h(\eta)\,e^{-\int_0^\eta k_h}\,d\eta + \int_0^\infty c_1(\tau)\Big(\frac{\nu_h(\tau)}{\mu_h} - 1\Big)d\tau$$

(the source's Theorem 3.6): if $C_{\mathrm{bif}} > 0$ the bifurcation is backward, with two endemic equilibria for $\mathcal R_0 < 1$ close to $1$ and an endemic equilibrium also at $\mathcal R_0 = 1$; if $C_{\mathrm{bif}} < 0$ it is forward, with a unique endemic equilibrium for $\mathcal R_0 > 1$ close to $1$ and none for $\mathcal R_0 < 1$ close to $1$. The integral condition of statement 2 forces $C_{\mathrm{bif}} < 0$.

The source's printed eq. (15) for $C_{\mathrm{bif}}$ differs from this expression in two terms. Its last term reads $\int_0^\infty e^{-\int_0^\tau\pi_h(\tau)(\nu_h(s)+\gamma_h(s))\,ds}(\nu_h(\tau)/\mu_h - 1)\,d\tau$, with $\pi_h(\tau)$ inside the exponent, and its middle term reads $-\int_0^\infty\gamma_h(\tau)\,e^{-\int_0^\tau(\mu_h+k_h(s))\,ds}\,d\tau$. Differentiating eq. (14) at $K = 0$, as in the source's own formula (50) for $\partial_Kf$, gives the factor $\pi_h(\tau)$ outside the exponent (as also in the source's condition (16)) and the product of $\int_0^\infty\gamma_hc_1$ with $\int_0^\infty e^{-\int_0^\eta(\mu_h+k_h)}\,d\eta = \int_0^\infty\pi_h(\eta)\,e^{-\int_0^\eta k_h}\,d\eta$, as stated above. The display of $\partial_Kf$ at $K = 0$, $\mathcal R_0 = 1$ in the source's proof of Theorem 3.6 has the factor outside the exponent but repeats the printed middle term, which does not follow from (50).

## Sources

- Quentin Richard, Marc Choisy, Thierry Lefèvre, Ramsès Djidjou-Demasse, "Human-vector malaria transmission model structured by age, time since infection and waning immunity", arXiv (2020). Section 2 (model), Theorem 3.2, Section 3.2 (formula for $\mathcal R_0$, Theorem 3.4), Section 3.3 (existence condition, $C_{\mathrm{bif}}$, Theorem 3.6). <https://doi.org/10.48550/arXiv.2012.15147>. Published version: Nonlinear Analysis: Real World Applications 63 (2022), article 103393, <https://doi.org/10.1016/j.nonrwa.2021.103393>; locators above refer to the arXiv version.
