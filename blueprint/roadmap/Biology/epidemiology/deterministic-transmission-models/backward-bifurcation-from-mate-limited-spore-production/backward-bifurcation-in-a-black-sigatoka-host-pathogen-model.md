# Backward bifurcation in a Black Sigatoka host–pathogen model

**Model.** Healthy leaf biomass $H$ and partially resistant biomass $R$ (fraction $1-\kappa$ of new biomass, susceptibility reduced by $\delta$), exposed $E$ and infected $I$ biomass, asexual spores (conidia) $A$ and sexual spores (ascospores) $S$:

$$\begin{aligned}
\dot H &= \kappa\Lambda - \beta\bigl(\theta S + \psi \tfrac{A}{N}\bigr) H - \mu H, & \dot R &= (1-\kappa)\Lambda - (1-\delta)\beta\bigl(\theta S + \psi\tfrac{A}{N}\bigr) R - \mu R,\\
\dot E &= \beta\bigl(\theta S + \psi\tfrac{A}{N}\bigr)\bigl(H + (1-\delta) R\bigr) - (\gamma + \mu) E, & \dot I &= \gamma E - (\mu + \rho) I,\\
\dot A &= \eta I - (\mu_P + \rho) A, & \dot S &= \alpha\, g(I)\, I - (\mu_P + \rho) S,
\end{aligned}$$

where $\beta = \beta(h, T) = \beta_0\Pi$ with $\Pi = \frac{h}{h+K_h}\exp\!\big(-\frac{(T-\hat T)^2}{2\sigma_T^2}\big)$ depends on humidity $h$ and temperature $T$, $\rho$ is the removal (sanitation) rate, and the mating function $g(I) = \lambda I/(1 + \lambda I)$, $\lambda > 0$, satisfies $g(I) \sim \lambda I$ as $I \to 0$ (mate limitation of sexual reproduction). Here $N = H + R + E + I$ is the total leaf biomass. The parameters satisfy $\Lambda, \beta_0, \gamma, \eta, \alpha, \mu, \mu_P, \theta, \psi, \lambda, h, K_h, \hat T > 0$, $\sigma_T \ne 0$, $\rho \ge 0$, $\kappa, \delta \in [0, 1]$ and $\delta\kappa + (1 - \delta) > 0$. The disease-free equilibrium is $\mathcal E^0 = (\kappa\Lambda/\mu, (1-\kappa)\Lambda/\mu, 0, 0, 0, 0)$.

**Theorem.**
1. Write $\dot{\mathbf x} = \mathbf f(\mathbf x, \beta_0)$ with $\mathbf x = (H, R, E, I, A, S)$, and split $\mathbf f$ on the infected coordinates $(E, I, A)$ as $\mathcal F - \mathcal V$, where $\mathcal F = \bigl(\beta(\theta S + \psi\tfrac{A}{N})(H + (1-\delta)R), 0, 0\bigr)$ collects the new infections. The basic reproduction number is $\mathcal R_0 = \rho(FV^{-1})$, the spectral radius of the next-generation matrix, with $F$ and $V$ the Jacobians of $\mathcal F$ and $\mathcal V$ in $(E, I, A)$ at $\mathcal E^0$. Since ascospore production is quadratic in $I$ near the disease-free state, only conidia enter it:

$$\mathcal R_0 = \frac{\beta\,\psi\,\eta\,\gamma\,[\delta\kappa + (1 - \delta)]}{(\gamma + \mu)(\mu_P + \rho)(\mu + \rho)} .$$

2. Let $\beta_0^* = \frac{(\gamma+\mu)(\mu_P+\rho)(\mu+\rho)}{\Pi\psi\eta\gamma[\delta\kappa+(1-\delta)]}$ be the base transmission rate at which $\mathcal R_0 = 1$, and let $J$ be the Jacobian of $\mathbf f$ at $(\mathcal E^0, \beta_0^*)$. Assume that $0$ is a simple eigenvalue of $J$ and that every other eigenvalue of $J$ has negative real part, and let $\mathbf w \ne 0$ and $\mathbf v$ be right and left eigenvectors of $J$ for the eigenvalue $0$, with $\mathbf v\cdot\mathbf w = 1$ and $w_E, w_I, w_A, w_S \ge 0$. With the center-manifold bifurcation coefficients

$$a = \sum_{k,i,j=1}^6 v_kw_iw_j\frac{\partial^2 f_k}{\partial x_i\partial x_j}(\mathcal E^0, \beta_0^*), \qquad b = \sum_{k,i=1}^6 v_kw_i\frac{\partial^2 f_k}{\partial x_i\partial \beta_0}(\mathcal E^0, \beta_0^*),$$

the model undergoes a backward bifurcation at $\mathcal R_0 = 1$ when $a > 0$, $b > 0$ and

$$\lambda > \lambda^{\mathrm{crit}} = \frac{\beta_0^*\Pi\mu\psi^2\eta^2[(1-\delta)+\delta\kappa(2+\delta)]}{\alpha\theta\Lambda^2(\mu_P+\rho)[\delta\kappa+(1-\delta)]}.$$

Here backward bifurcation is in the sense of Castillo-Chavez and Song (Theorem 4.1(i), $a>0$, $b>0$): for $\beta_0<\beta_0^*$ close to $\beta_0^*$ ($\mathcal R_0<1$ close to $1$) the disease-free equilibrium $\mathcal E^0$ is locally asymptotically stable and an unstable endemic equilibrium bifurcates from it, nonnegative in every compartment and positive in $E$, $I$, $A$, $S$ (an unrecruited host compartment may vanish), while for $\beta_0>\beta_0^*$ close to $\beta_0^*$ the equilibrium $\mathcal E^0$ is unstable. The theorem gives no stable endemic equilibrium.

## Expansion

At low infected biomass the two mating types rarely meet, so sexual spores scale like $I^2$ and contribute nothing to invasion, but at moderate infection they add a positive feedback that the linearisation misses. The Castillo-Chavez–Song center-manifold theorem turns this into the sign of $a$, which becomes positive when the ascospore pathway is strong enough ($\lambda > \lambda^{\mathrm{crit}}$).

## Proof depends on

- [Castillo-Chavez–Song centre-manifold bifurcation theorem](backward-bifurcation/castillo-chavez-song-centre-manifold-bifurcation-theorem.md)

## Sources

- B. A. Afful, L. F. Gordillo, "The Curse of Black Sigatoka: A Backward Bifurcation Perspective", *Bulletin of Mathematical Biology* 88(11) (2026), 202, model (Section 2), basic reproduction number (Section 3) and Theorem 1, <https://doi.org/10.1007/s11538-026-01769-2> (preprint arXiv:2604.26060).
