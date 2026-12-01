# Stackelberg mean field game for optimal epidemic incentives

**Setting.** A continuum of agents moves between finitely many health states $E = \{1,\dots,m\}$ (e.g. $S, I, R$) as a continuous-time Markov chain. A representative agent picks an action $\alpha_t \in A$ (a **contact factor**), and its jump rates $q(t,i,j,\alpha,\rho)$ depend on its action and on the joint law $\rho_t$ of states and actions in the population; in the SIR case a susceptible is infected at rate $\beta\,\lambda^{(I)}_t\,\alpha_t\,p_t(I)$ and recovers at rate $\gamma$. A regulator (principal) announces a policy $(\boldsymbol{\lambda},\xi)$: a deterministic recommended contact level $\lambda_t$ per state and a terminal payment or penalty $\xi$, a random variable depending on the agent's path. Given the policy, agents play a **mean field Nash equilibrium** $(\hat{\boldsymbol\alpha},\hat{\boldsymbol\rho})$: $\hat{\boldsymbol\alpha}$ minimises the agent's cost $J^{\boldsymbol\lambda,\xi}(\boldsymbol\alpha,\hat{\boldsymbol\rho})$ (running cost $f$, including a deviation penalty $\frac{c_\lambda}{2}(\lambda^{(S)} - \alpha)^2$ for susceptibles, minus a terminal utility $U(\xi)$; the source's (2.3)), and $\hat\rho_t$ is the law of $(\hat\alpha_t, X_t)$. The regulator minimises its own cost (epidemic burden $c_0(t,p_t)$, policy cost $f_0(t,\lambda_t)$ and the expected payment) over admissible policies, those with a unique mean field Nash equilibrium (the source's Definition 2.2), that keep the agents' equilibrium cost at most $\kappa$; $V(\kappa)$ denotes this infimum (the source's (2.5)).

**Notation (the source's Sections 2.1–2.3).** Write $E = \{e_1,\dots,e_m\}$ (basis vectors of $\mathbb R^m$), $A = [0,1]$, and $\mathcal R$ for the Borel probability measures on $A \times E$, with $1$-Wasserstein distance $W_{\mathcal R}$. Let $G$ be the set of allowed transitions $(i,j)$. Under the reference measure $\mathbb P$, $X_0$ has law $p_0$ and $X$ is a continuous-time Markov chain jumping from $e_i$ to $e_j$ at rate $1$ for $(i,j) \in G$ and $0$ otherwise; $Q^0$ is its rate matrix, $\mathcal M_t = X_t - X_0 - \int_0^t (Q^0)^* X_{s-}\,ds$ its $\mathbb P$-martingale, and $Q(t,\alpha,\rho) = (q(t,i,j,\alpha,\rho))_{i,j}$ the controlled rate matrix. Set (the source's (2.1)–(2.2))

$$\psi(e_i) = \operatorname{diag}(Q^0 e_i) - Q^0\operatorname{diag}(e_i) - \operatorname{diag}(e_i)Q^0, \qquad \psi_t = \psi(X_{t-}), \qquad \|z\|_{e_i}^2 = z^*\psi(e_i)z, \quad z \in \mathbb R^m,$$

with $\psi_t^+$ the Moore–Penrose inverse of $\psi_t$. The agent's Hamiltonian and its reduced form in state $e_i$ are (the source's (2.8))

$$H(t,x,z,\alpha,\rho) = x^*\big(Q(t,\alpha,\rho) - Q^0\big)z + f(t,x,\alpha,\rho;\lambda_t), \qquad H_i(t,z,\alpha,\rho) = H(t,e_i,z,\alpha,\rho),$$

and, when $\alpha \mapsto H_i(t,z,\alpha,\rho)$ has a unique minimiser $\hat a_i(t,z,\rho)$, $\hat H_i(t,z,\rho) = H_i(t,z,\hat a_i(t,z,\rho),\rho)$, $\hat H(t,e_i,z,\rho) = \hat H_i(t,z,\rho)$ and $\hat a(t,e_i,z,\rho) = \hat a_i(t,z,\rho)$ (the source's (2.9)).

**Theorem.**
Hypotheses (the source's Hypotheses 2.3–2.6 and 2.8):

- (2.3) $0 < C_1 < q(t,i,j,\alpha,\rho) < C_2$ for $(i,j) \in G$, $q = 0$ off $G$, and $|q(t,i,j,\alpha,\rho) - q(t,i,j,\alpha',\rho')| \le C(|\alpha - \alpha'| + W_{\mathcal R}(\rho,\rho'))$;
- (2.4) the running cost satisfies $|f(t,e_i,\alpha,\rho;\ell) - f(t,e_i,\alpha',\rho';\ell)| \le C(|\alpha - \alpha'| + W_{\mathcal R}(\rho,\rho'))$;
- (2.5) for all $(t,i,z,\rho)$ the agent's reduced Hamiltonian $\alpha \mapsto H_i(t,z,\alpha,\rho)$ has a unique minimiser $\hat a_i(t,z,\rho)$, measurable in $(t,z,\rho)$;
- (2.6) $|\hat a_i(t,z,\rho) - \hat a_i(t,z',\rho)| \le C\|z - z'\|_{e_i}$ with $C$ independent of the policy;
- (2.8) $U$ is invertible and $c_0$, $f_0$ are measurable.

1. (Equilibria as McKean–Vlasov BSDEs, the source's Proposition 2.7.) Under Hypotheses 2.3–2.6, $(\boldsymbol\alpha,\boldsymbol\rho)$ is a mean field Nash equilibrium if and only if it is part of a solution $(\boldsymbol Y,\boldsymbol Z,\boldsymbol\alpha,\boldsymbol\rho,\mathbb{Q})$ ($Y$ real, square integrable and càdlàg, $Z$ $\mathbb R^m$-valued, left-continuous with $\mathbb E\int_0^T\|Z_t\|^2_{X_{t-}}dt < \infty$, where $\|z\|^2_{X_{t-}} = z^*\psi_tz$) of the McKean–Vlasov backward SDE, $\mathbb P$-a.s. for all $t \in [0,T]$,

$$Y_t = -U(\xi) + \int_t^T \hat H(s,X_{s-},Z_s,\rho_s)\,ds - \int_t^T Z_s^*\,d\mathcal M_s, \qquad \mathcal E_t = 1 + \int_0^t \mathcal E_{s-}X_{s-}^*\big(Q(s,\alpha_s,\rho_s) - Q^0\big)\psi_s^+\,d\mathcal M_s,$$

$$\rho_t = \mathbb Q \circ (\alpha_t, X_t)^{-1}, \qquad \frac{d\mathbb Q}{d\mathbb P} = \mathcal E_T, \qquad \alpha_t = \hat a(t,X_{t-},Z_t,\rho_t),$$

(the source's (2.4)); for a mean field Nash equilibrium $(\hat{\boldsymbol\alpha},\hat{\boldsymbol\rho})$ the solution has $\alpha = \hat\alpha$ $d\mathbb P \otimes dt$-a.e. and $\rho_t = \hat\rho_t$ $dt$-a.e.
2. (Reduction of the Stackelberg problem, the source's Proposition 2.9.) Under Hypotheses 2.3–2.6 and 2.8, the regulator's bilevel value $V(\kappa)$ equals the value

$$\widetilde V(\kappa) = \inf_{Y_0 :\, \mathbb E[Y_0] \le \kappa}\ \inf_{\boldsymbol Z,\, \boldsymbol\lambda}\ \mathbb E^{\mathbb Q^{\boldsymbol Z,\boldsymbol\lambda,Y_0}}\Big[\int_0^T \big(c_0(t,\hat p_t^{\boldsymbol Z,\boldsymbol\lambda,Y_0}) + f_0(t,\lambda_t)\big)\,dt + C_0\big(\hat p_T^{\boldsymbol Z,\boldsymbol\lambda,Y_0}\big) + U^{-1}\big(-Y_T^{\boldsymbol Z,\boldsymbol\lambda,Y_0}\big)\Big]$$

(the source's (2.12)), over $\mathcal F_0$-measurable $Y_0$, $Z$ as in item 1 and recommendations $\boldsymbol\lambda$, of the forward system (the source's (2.11))

$$Y_t = Y_0 - \int_0^t \hat H(s,X_{s-},Z_s,\hat\rho_s)\,ds + \int_0^t Z_s^*\,d\mathcal M_s, \qquad \mathcal E_t = 1 + \int_0^t \mathcal E_{s-}X_{s-}^*\big(Q(s,\hat\alpha_s,\hat\rho_s) - Q^0\big)\psi_s^+\,d\mathcal M_s,$$

$$\hat\rho_t = \mathbb Q^{\boldsymbol Z,\boldsymbol\lambda,Y_0} \circ (\hat\alpha_t, X_t)^{-1}, \qquad \frac{d\mathbb Q^{\boldsymbol Z,\boldsymbol\lambda,Y_0}}{d\mathbb P} = \mathcal E_T, \qquad \hat\alpha_t = \hat a(t,X_{t-},Z_t,\hat\rho_t), \qquad \hat p_t(\cdot) = \hat\rho_t(A,\cdot),$$

where $C_0$ is the regulator's terminal cost on the state distribution: every terminal payment is represented as $\xi = U^{-1}(-Y_T)$ with $Y$ run forward from $Y_0$. (The source's (2.4), and its sentence after (2.12), write the terminal value as $U(\xi)$ and the payment as $U^{-1}(Y_T)$; its (2.3), which subtracts $U(\xi)$ from the agent's cost, and its (2.12), which pays $U^{-1}(-Y_T)$, require $Y_T = -U(\xi)$, the sign used here.)
3. (SIR solution, Proposition 4.1.) Consider the SIR model with reinfection rate $\eta \ge 0$ ($\eta = 0$: no reinfection), terminal utility $U(\xi) = \xi$ (as in the source's Sec. 4.1, for which its (4.3) and (4.7) are built), and the specific regulator costs of the source's (4.2): no terminal cost on the state distribution ($C_0 = 0$), $c_0(t,p) = c_{\mathrm{Inf}}\,p(I)^2$ and $f_0(t,\lambda) = \sum_{i \in \{S,I,R\}} \frac{\bar\beta^{(i)}}{2}\big(\lambda^{(i)} - \bar\lambda^{(i)}\big)^2$, with constants $c_{\mathrm{Inf}} > 0$ and $\bar\lambda, \bar\beta \in \mathbb{R}^m_+$. Let $\widetilde H(t,\pi,y,\tilde\alpha,\lambda) = (y(I) - y(S))\beta\lambda^{(I)}\tilde\alpha\,\pi(I)\pi(S) + (y(R) - y(I))\gamma + (y(S) - y(R))\eta + c_0(t,\pi) + f_0(t,\lambda) + \frac{c_\lambda}{2}(\lambda^{(S)} - \tilde\alpha)^2\pi(S) + c_I\pi(I)$ be the regulator's reduced Hamiltonian (the source's (4.3)). (The source proves the semi-explicit contract only for these costs; for general $c_0$, $f_0$ it solves the problem numerically.) If the first-order conditions $(\nabla_{\tilde\alpha}, \nabla_\lambda)\widetilde H = 0$ have a unique admissible solution and $(\pi, y)$ solves the forward–backward ODE $\dot\pi = \nabla_y\widetilde H$, $\pi_0 = p_0$, $\dot y = -\nabla_\pi\widetilde H$, $y_T = 0$, then the induced recommendation $\hat{\boldsymbol\lambda}$ together with the payment $\hat\xi$ given by an explicit Stieltjes integral along the agent's path is an optimal contract, and the resulting equilibrium state distribution is $\hat\pi$.

## Depends on

- [Pseudoinverse of a linear map](../../../../../../LinearAlgebra/matrix-decompositions/pseudoinverse/moore-penrose-pseudoinverse.md)

## Expansion

The approach transplants Sannikov-style contract theory to mean field games. The agent's best response is encoded in its continuation value $Y_t$, whose martingale integrand $Z_t$ (one coordinate per possible jump) determines the optimal action through the Hamiltonian minimiser. Because the principal can implement any $Z$ by choosing $\xi$ as the terminal value of the corresponding BSDE, it optimises directly over $(Y_0, \boldsymbol Z)$, and the agents' participation constraint becomes the scalar constraint $\mathbb{E}[Y_0] \le \kappa$. In the SIR case the incentive $Z$ is nonzero only for susceptibles, since only their contact choice affects transmission, and it equals $c_\lambda(\hat\alpha - \hat\lambda^{(S)})/(\beta\hat\lambda^{(I)}\hat\pi(I))$: the reward for keeping contacts low is scaled by how much an extra contact raises the infection risk. The general case is solved numerically by Monte Carlo simulation with neural-network parametrisations of $Y_0$ and $Z$, and extends to SEIRD dynamics.

## Sources

- Alexander Aurell, René Carmona, Gökçe Dayanikli, Mathieu Laurière, "Optimal Incentives to Mitigate Epidemics: A Stackelberg Mean Field Game Approach", SIAM Journal on Control and Optimization 60 (2022), S294–S322, <https://doi.org/10.1137/20m1377862>. Published version of arXiv:2011.03105, cited next; locators there refer to the arXiv version.
- Alexander Aurell, Rene Carmona, Gokce Dayanikli, Mathieu Lauriere, "Optimal incentives to mitigate epidemics: a Stackelberg mean field game approach", arXiv:2011.03105 (2020), Section 1.1 (SIR extended MFG with contact factor control), Section 2 (Definitions 2.1–2.2, Hypotheses 2.3–2.8, Propositions 2.7, 2.9 and 2.12) and Section 4 ("A semi-explicitly solvable Stackelberg game", Proposition 4.1), <https://doi.org/10.48550/arXiv.2011.03105>.
