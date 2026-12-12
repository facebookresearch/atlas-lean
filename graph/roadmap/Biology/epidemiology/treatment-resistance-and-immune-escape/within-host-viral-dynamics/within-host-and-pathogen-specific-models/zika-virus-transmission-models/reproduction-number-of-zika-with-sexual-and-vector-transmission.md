# Reproduction number of Zika virus with combined sexual and vector transmission

**Model.** Following the ZIKV sub-model of the published article (*Bull. Math. Biol.* 87 (2025), 54, Section 2.2, system (14)), humans are susceptible ($S$), Zika-infected ($I_z$) or recovered ($R$), with $N_z = S + I_z + R$, and mosquitoes are susceptible ($S_m$) or infected ($I_m$). Transmission has standard incidence:

$$\begin{aligned}
\dot S &= \Lambda - \Big(\beta_m\frac{I_m}{N_z} + \beta_z\frac{I_z}{N_z}\Big)S - \mu S, & \dot I_z &= \Big(\beta_m\frac{I_m}{N_z} + \beta_z\frac{I_z}{N_z}\Big)S - (\mu_z + \delta_z + \mu)I_z, & \dot R &= \delta_z I_z - \mu R,\\
\dot S_m &= \Lambda_m - \alpha_m\frac{I_z}{N_z}S_m - \mu_m S_m, & \dot I_m &= \alpha_m\frac{I_z}{N_z}S_m - \mu_m I_m,
\end{aligned}$$

with recruitment $\Lambda, \Lambda_m$, natural death rates $\mu, \mu_m$, disease death $\mu_z$, recovery $\delta_z$, sexual transmission $\beta_z$, mosquito-to-human transmission $\beta_m$ and human-to-mosquito transmission $\alpha_m$, all positive except that $\beta_z \ge 0$ is allowed. The region $\Omega_z = \{0 \le N_z \le \Lambda/\mu,\ 0 \le S_m + I_m \le \Lambda_m/\mu_m\}$ is positively invariant ((15)), and the disease-free equilibrium is $E_z^0 = (S, I_z, R, S_m, I_m) = (\Lambda/\mu, 0, 0, \Lambda_m/\mu_m, 0)$ ((16)).

**Proposition.** Let $\kappa = \mu_z + \delta_z + \mu$ and

$$\mathcal{R}_{z_1} = \frac{\beta_z}{2\kappa}, \qquad \bar{\mathcal{R}}_{z_2} = \frac{\beta_m\alpha_m\Lambda_m\mu}{\Lambda\mu_m^2\kappa}.$$

1. *(Basic reproduction number, (17)–(18).)* The next-generation basic reproduction number is

$$\mathcal{R}_z = \rho(FV^{-1}) = \mathcal{R}_{z_1} + \sqrt{\mathcal{R}_{z_1}^2 + \bar{\mathcal{R}}_{z_2}},$$

the positive root of $\lambda^2 - 2\mathcal{R}_{z_1}\lambda - \bar{\mathcal{R}}_{z_2} = 0$. Without sexual transmission ($\beta_z = 0$) it reduces to $\sqrt{\bar{\mathcal{R}}_{z_2}}$ (Remark 1); without vectors ($\bar{\mathcal{R}}_{z_2} = 0$) it is $2\mathcal{R}_{z_1}$.
2. *(Threshold quantity, Lemma 1.)* Let $\mathcal{R}_z^* = 2\mathcal{R}_{z_1} + \bar{\mathcal{R}}_{z_2} = \mathcal{R}_z^2 + 2\mathcal{R}_{z_1}(1 - \mathcal{R}_z)$ ((19)). If $\mathcal{R}_z^* < 1$, then $2\mathcal{R}_{z_1} < 1$ and $\mathcal{R}_z < 1$. If $\mathcal{R}_z^* > 1$ and $2\mathcal{R}_{z_1} < 1$, then $\mathcal{R}_z > 1$. If $\mathcal{R}_z^* = 1$, then $\mathcal{R}_z = 1$.
3. *(Equilibria and stability, Proposition 2.)* System (14) always has the disease-free equilibrium $E_z^0$. If $\mathcal{R}_z^* > 1$, it has an endemic equilibrium $E_z^*$ with $I_z^* \in (0, \Lambda/\kappa)$, $R^* = \delta_z I_z^*/\mu$ and, by (21),

$$S^* = \frac{\Lambda - \kappa I_z^*}{\mu}, \qquad S_m^* = \frac{\Lambda_m - \mu_m I_m^*}{\mu_m}, \qquad I_m^* = \frac{\alpha_m\mu I_z^* S_m^*}{\mu_m\big[\mu S^* + (\mu + \delta_z)I_z^*\big]},$$

where $I_z^*$ solves the $I_z$-equation of the equilibrium system (20) after these substitutions. Moreover:
   - (i) if $\mathcal{R}_z^* < 1$, then $E_z^0$ is locally asymptotically stable;
   - (ii) if $\mathcal{R}_z^* > 1$, then $E_z^*$ is locally asymptotically stable in $\Omega_z$.

**Where the page departs from the printed text.**
- Lemma 1 (iii) of the article prints "If $\mathcal{R}^*_z > 1$ and $2\mathcal{R}_{z_1} > 1$, then $\mathcal{R}_z < 1$". The page leaves it out because it is false: by (17), $\mathcal{R}_z \ge 2\mathcal{R}_{z_1}$, so $2\mathcal{R}_{z_1} > 1$ gives $\mathcal{R}_z > 1$.
- Proposition 2 (i) of the article prints "If $\mathcal{R}^*_z < 1$, then $E_{z0}$ is GAS". The page states only local asymptotic stability, which holds because $\mathcal{R}_z < 1$ (item 2) and $\mathcal{R}_z = \rho(FV^{-1})$. Global stability fails when disease death is large: for $\Lambda = \Lambda_m = \mu = \mu_m = 1$, $\mu_z = 5$, $\delta_z = 0.1$, $\beta_z = 0$, $\alpha_m = 0.1$ and $\beta_m = 57.95$ (so $\kappa = 6.1$ and $\mathcal{R}_z^* = 0.95$), system (14) has two endemic equilibria in $\Omega_z$, and the one at $(S, I_z, R, S_m, I_m) \approx (0.0586, 0.1543, 0.0154, 0.9367, 0.0633)$ is locally asymptotically stable (Jacobian eigenvalues about $-19.04$, $-4.45$, $-0.74$, $-1$, $-1$), so trajectories starting near it do not tend to $E_z^0$.
- The page does not use the article's explicit quadratic (22)–(24) for $I_z^*$: with $\beta_z = 0$ its leading coefficient $a = \alpha_m\beta_z\mu^4\mu_m$ vanishes, so (22) would have at most one root, while the example above has two endemic equilibria. The page characterizes $I_z^*$ by the equilibrium equations (20)–(21) instead. The matrix $F$ printed with (17) carries the preprint's mass-action entries; the printed $FV^{-1}$ and (17)–(18) are those of (14).
- The preprint arXiv:2309.12385v2 (Section 2) analyses a mass-action version of this sub-model, with different formulas for $\mathcal{R}_{z_1}$, $\bar{\mathcal{R}}_{z_2}$ and $E_z^*$; the published article replaces it by the standard-incidence model above, which this page follows.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof sketch

At $E_z^0$, $S/N_z = 1$ and $S_m/N_z = \mu\Lambda_m/(\mu_m\Lambda)$, so new infections in $(I_z, I_m)$ are generated by $F = \begin{pmatrix}\beta_z & \beta_m\\ \alpha_m\Lambda_m\mu/(\mu_m\Lambda) & 0\end{pmatrix}$ and removed by $V = \mathrm{diag}(\kappa, \mu_m)$. Then $FV^{-1}$ has characteristic polynomial $\lambda^2 - 2\mathcal{R}_{z_1}\lambda - \bar{\mathcal{R}}_{z_2}$, and $\mathcal{R}_z$ is its spectral radius; by the van den Driessche–Watmough theorem $E_z^0$ is locally asymptotically stable when $\mathcal{R}_z < 1$. The polynomial is negative exactly between its roots, its value at $\lambda = 1$ is $1 - \mathcal{R}_z^*$, and $2\mathcal{R}_{z_1} \le \mathcal{R}_z^*$, which gives the cases of item 2. At an endemic equilibrium, $\dot R = 0$ gives $R = \delta_z I_z/\mu$, adding the $S$ and $I_z$ equations gives $\mu S = \Lambda - \kappa I_z$, so $\mu N_z = \Lambda - \mu_z I_z$, and adding the mosquito equations gives $S_m + I_m = \Lambda_m/\mu_m$. Dividing the $I_z$ equation by $I_z$ leaves $h(I_z) = \kappa$ with $h(I) = \big(\beta_m I_m/I + \beta_z\big)(\Lambda - \kappa I)/(\Lambda - \mu_z I)$ continuous on $[0, \Lambda/\kappa]$, $h(0) = \kappa\mathcal{R}_z^*$ and $h(\Lambda/\kappa) = 0$, so $\mathcal{R}_z^* > 1$ gives a root $I_z^* \in (0, \Lambda/\kappa)$, at which $S^* > 0$. For item 3 (ii) the article orders the variables as $(S, S_m, I_z, I_m, R)$, splits off the eigenvalue $-\mu$, factors $y + \mu_m$ out of the characteristic polynomial of the remaining block at $E_z^*$, and applies the Routh–Hurwitz criterion to the cubic factor, whose coefficients it writes in terms of $\mathcal{R}_z^* - 1$ and $1 - 2\mathcal{R}_{z_1}$ ((27)–(28)).

## Sources

- Jhoana P. Romero-Leiton, Idriss Sekkak, Julien Arino, Iain Moyles and Bouchra Nasri, "Mathematical Modelling of the First HIV/ZIKV Co-infection Cases in Colombia and Brazil", *Bulletin of Mathematical Biology* 87 (2025), 54, Section 2.2 (system (14), (15)–(21), Remark 1, Lemma 1, Proposition 2), <https://doi.org/10.1007/s11538-025-01429-x>. Preprint version, with a mass-action ZIKV sub-model: Jhoana P. Romero-Leiton, Idriss Sekkak, Julien Arino and Bouchra Nasri, arXiv:2309.12385v2 (2024), Section 2, <https://doi.org/10.48550/arXiv.2309.12385>.
