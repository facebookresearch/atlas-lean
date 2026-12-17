# Global threshold dynamics and optimal control of the human-vector SIS model

Let $x \in [0,1]$ be the fraction of infected humans, $y \ge 0$ the quantity of non-carrier vectors and $z \ge 0$ the quantity of carrier vectors. With human recovery rate $\gamma > 0$, human contagion rate $\beta_h > 0$, vector contagion rate $\beta_v > 0$, vector birth rate $\omega > 0$ and vector death rate $\mu > 0$, the HV-SIS model is

$$\dot x = -\gamma x + \beta_h(1 - x)z, \qquad \dot y = \omega - \mu y - \beta_v x y, \qquad \dot z = \beta_v x y - \mu z,$$

on $\mathcal{D} = \{x,y,z \ge 0,\ x \le 1\}$; the sets $\{y + z \le \omega/\mu\}$ and $\{y + z \ge \omega/\mu\}$ are both forward invariant. Define the epidemic threshold

$$\sigma_0 = \frac{\beta_h\beta_v\omega}{\gamma\mu^2} .$$

**Theorem.**

1. (Equilibria) The model has the disease-free equilibrium $(0, \omega/\mu, 0)$ and, if and only if $\sigma_0 > 1$, the endemic equilibrium

$$(\bar x, \bar y, \bar z) = \Big(\frac{\omega\beta_h\beta_v - \mu^2\gamma}{\omega\beta_h\beta_v + \mu\gamma\beta_v},\ \frac{\gamma\mu + \beta_h\omega}{\beta_h(\beta_v + \mu)},\ \frac{\omega\beta_h\beta_v - \mu^2\gamma}{\mu\beta_h\beta_v + \mu^2\beta_h}\Big).$$

2. (Global dynamics) If $\sigma_0 \le 1$, every trajectory converges to the disease-free equilibrium. If $\sigma_0 > 1$, every trajectory with $x(0) \ne 0$ or $z(0) \ne 0$ converges to the endemic equilibrium.
3. (Control) If vector control raises the vector death rate to $\mu + u_1$ and personal protection lowers the human contagion rate to $\beta_h - u_2$ ($u_1 \ge 0$, $0 \le u_2 \le \beta_h$), the controlled threshold is $\sigma_c = (\beta_h - u_2)\beta_v\omega / (\gamma(\mu + u_1)^2)$ and the same dichotomy holds with $\sigma_c$. Let $C(u_1,u_2)$ be a differentiable cost, strictly increasing in both arguments, and consider the cheapest controls guaranteeing eradication ($\sigma_c \le 1$). If $\sigma_0 \le 1$, the unique optimum is $u_1^* = u_2^* = 0$. If $\sigma_0 > 1$, every optimum $(u_1^*,u_2^*)$ satisfies $\sigma_c = 1$ and the Karush–Kuhn–Tucker conditions: there are multipliers $\lambda \ge 0$, $\nu_1 \ge 0$, $\nu_2 \ge 0$ with

$$\partial_{u_1}C - 2\lambda\gamma(\mu + u_1) - \nu_1 = 0, \qquad \partial_{u_2}C - \lambda\beta_v\omega - \nu_2 = 0, \qquad (\beta_h - u_2)\beta_v\omega = \gamma(\mu + u_1)^2, \qquad \nu_1u_1 = \nu_2u_2 = 0,$$

the bound $u_2 \le \beta_h$ being inactive there. In particular, an optimum with $u_1^* > 0$ and $u_2^* > 0$ satisfies the system with $\nu_1 = \nu_2 = 0$.

This differs from the source's Theorem 2, which prints: "Under Assumption 1, the optimal solution $(u_1^*,u_2^*)$ of Eq. (15) solves the following system of equations: $\partial_{u_1}C(u_1,u_2) - 2\lambda\gamma(\mu + u_1) = 0$, $\partial_{u_2}C(u_1,u_2) - \lambda\beta_v\omega = 0$, $(\beta_h - u_2)\beta_v\omega - \gamma(\mu + u_1)^2 = 0$" (its (16)), for every value of $\sigma_0$. Its proof attaches a multiplier to the eradication constraint only and ignores $u_1 \ge 0$ and $0 \le u_2 \le \beta_h$, and its own proof shows that the optimum is $(0,0)$ when $\sigma_0 \le 1$. The printed system fails in both cases. With $\omega = \beta_h = \beta_v = 0.2$, $\gamma = 0.4$, $\mu = 0.1$ ($\sigma_0 = 2$) and $C = u_1 + u_2$, the linear-cost clause below gives the optimum $(\sqrt{0.02} - 0.1,\ 0) \approx (0.0414, 0)$; there the second printed equation forces $\lambda = 25$ and the first reads $1 - 2\cdot 25\cdot 0.4\cdot 0.1414 \approx -1.83 \ne 0$, while the conditions above hold with $\lambda = 1/(0.8\cdot 0.1414) \approx 8.84$, $\nu_1 = 0$, $\nu_2 = 1 - 0.04\lambda \approx 0.65$. With $\mu = 0.2$ instead ($\sigma_0 = 1/2$) the optimum is $(0,0)$, where the third printed equation reads $0.008 - 0.016 = -0.008 \ne 0$. The page also asks $C$ to be strictly increasing, which the source's proof uses (it concludes $C(\tilde u_1^*(\Delta u),u_2^*) < C(u_1^*,u_2^*)$), where its Assumption 1 says "monotonically increasing".

For linear cost $C=c_1u_1+c_2u_2$ and $\sigma_0>1$, every optimum is a single-measure policy: $u_1^*=\sqrt{\beta_h\beta_v\omega/\gamma}-\mu$, $u_2^*=0$ is the unique optimum unless $(c_1,c_2)\in\mathcal C$; for $(c_1,c_2)\in\mathcal C$ the policy $u_1^*=0$, $u_2^*=(\beta_h\beta_v\omega-\gamma\mu^2)/(\beta_v\omega)$ is optimal, uniquely when the second inequality defining $\mathcal C$ is strict, and when $(\tfrac{c_1}{c_2}\beta_v\omega-\gamma\mu)^2=\beta_h\beta_v\gamma\omega$ both single-measure policies are optimal, where

$$\mathcal{C} = \Big\{(c_1,c_2) : \frac{c_1}{c_2} > \frac{2\gamma\mu}{\beta_v\omega},\ \Big(\frac{c_1}{c_2}\beta_v\omega - \gamma\mu\Big)^2 \ge \beta_h\beta_v\gamma\omega\Big\}.$$

## Expansion

The total vector population $w = y + z$ obeys $\dot w = \omega - \mu w$ and converges to $\omega/\mu$, so the dynamics reduce asymptotically to the planar system in $(x,z)$ with $y = \omega/\mu - z$. That system is cooperative (infected humans increase carrier production and carriers increase human infections), so trajectories are eventually monotone and converge to equilibria; the Jacobian at the disease-free equilibrium has spectral abscissa of the sign of $\sigma_0 - 1$, and the endemic equilibrium, when it exists, is the unique positive one and is locally stable. If $\sigma_0 \le 1$, the zero control is feasible and, the cost being strictly increasing, cheapest. If $\sigma_0 > 1$, the eradication constraint $\sigma_c \le 1$ is active at every optimum, since lowering a positive control at a point with $\sigma_c < 1$ keeps $\sigma_c \le 1$ and lowers the cost. On the curve $u_2 = \beta_h - \gamma(\mu + u_1)^2/(\beta_v\omega)$ the bound $u_2 = \beta_h$ is impossible ($\mu > 0$), and $u_1 = u_2 = 0$ is excluded because $\sigma_0 > 1$, so at most one sign constraint is active besides $\sigma_c \le 1$; their gradients are linearly independent, and the Karush–Kuhn–Tucker conditions hold at every optimum. That curve is concave in $u_1$, so a linear cost restricted to it is minimized at one of its two endpoints, pure vector control or pure personal protection; comparing the two endpoint costs gives the set $\mathcal{C}$.

## Sources

- Lorenzo Zino, Alessandro Casu, Alessandro Rizzo, "A Human-Vector Susceptible–Infected–Susceptible Model for Analyzing and Controlling the Spread of Vector-Borne Diseases", in 2025 European Control Conference (ECC) (2025), 1219–1224, <https://doi.org/10.23919/ecc65951.2025.11186881>. Published version of arXiv:2510.14787, cited next; locators there refer to the arXiv version.
- Lorenzo Zino, Alessandro Casu, Alessandro Rizzo, "A Human-Vector Susceptible-Infected-Susceptible Model for Analyzing and Controlling the Spread of Vector-Borne Diseases", arXiv (2025). Equation (model), Lemma 1, Proposition 1, Theorem 1, Corollary 1, Theorem 2, Corollary 2. <https://doi.org/10.48550/arXiv.2510.14787>
