
# Directed search on the job with dynamic contracts

Time is discrete; workers and firms discount by $\beta \in (0, 1)$.

- **Agents and technology.** A unit measure of workers has period utility $\upsilon \colon \mathbb R \to \mathbb R$, twice continuously differentiable, strictly increasing and weakly concave, with $\upsilon' \in [\underline\upsilon', \bar\upsilon']$ for constants $0 < \underline\upsilon' \le \bar\upsilon'$. A match produces $y + z$, where the aggregate component $y$ lies in a finite set $Y = \{y_1 < \dots < y_{N(y)}\}$, $N(y) \ge 2$, and the match component $z$ in a finite set $Z = \{z_1 < \dots < z_{N(z)}\}$; new matches start at $z_0 \in Z$. Next period's components are drawn from $\Phi_{\hat y}(\cdot \mid y)$ and $\Phi_{\hat z}(\cdot \mid z)$, independently across matches. Unemployed workers produce and consume $b \in (0, \bar y + \bar z)$, where $\bar y = \max Y$ and $\bar z = \max Z$.
- **Submarkets.** Search is directed to submarkets $x \in X = [\underline x, \bar x]$, the lifetime utility firms there promise, with $\underline x < \upsilon(b)/(1 - \beta)$ and $\bar x > \upsilon(\bar y + \bar z)/(1 - \beta)$. The aggregate state is $\psi = (y, u, g)$, with $u$ the unemployment rate and $g$ the distribution of employed workers over lifetime utilities and match components; $\theta(x, \psi) \ge 0$ is the tightness of submarket $x$. A worker in $x$ meets a vacancy with probability $p(\theta)$ and a vacancy meets a worker with probability $q(\theta) = p(\theta)/\theta$, where $p$ is twice continuously differentiable, strictly increasing and strictly concave with $p(0) = 0$ and $p'(0) < \infty$, $q$ is twice continuously differentiable, strictly decreasing and convex with $q(0) = 1$ and $q'(0) < 0$, and $p \circ q^{-1}$ is concave. A vacancy costs $k > 0$.
- **Timing.** In each period: separation, in which an employed worker loses the job with probability $\delta \in (0, 1)$ and may also quit into unemployment; search, in which only workers already unemployed before separation may search as unemployed, with probability $\lambda_u \in (0, 1]$, while employed workers who did not separate may search with probability $\lambda_e \in (0, 1]$ and newly separated workers must wait until the next period; matching; and production.
- **Workers.** The return to search of a worker with lifetime utility $V$ and its maximizer $m(V, \psi)$, with $\tilde p(V, \psi) = p(\theta(m(V, \psi), \psi))$, and the value of unemployment satisfy

    $$R(V, \psi) = \max_{x \in X} p(\theta(x, \psi))\,(x - V), \qquad U(\psi) = \upsilon(b) + \beta E_{\hat\psi}\bigl[U(\hat\psi) + \lambda_u \max\{0, R(U(\hat\psi), \hat\psi)\}\bigr].$$

- **Dynamic contracts.** With $s = (\psi, z)$, a firm that owes its worker the lifetime utility $V$ chooses a two-point lottery $c = (\pi_i, w_i, d_i, \hat V_i)_{i = 1, 2}$ over the current wage $w_i \in \mathbb R$, the separation probability $d_i \colon \Psi \times Z \to [\delta, 1]$ and the continuation utility $\hat V_i \colon \Psi \times Z \to X$, where $\Psi$ is the set of aggregate states, to attain

    $$J(V, s) = \max_c \sum_{i = 1}^2 \pi_i \Bigl\{y + z - w_i + \beta E_{\hat s}\bigl[(1 - d_i(\hat s))\bigl(1 - \lambda_e \tilde p(\hat V_i(\hat s), \hat\psi)\bigr) J(\hat V_i(\hat s), \hat s)\bigr]\Bigr\},$$

    subject to $\pi_i \in [0, 1]$, $\pi_1 + \pi_2 = 1$, $d_i(\hat s) = \delta$ if

    $$U(\hat\psi) \le \hat V_i(\hat s) + \lambda_e R(\hat V_i(\hat s), \hat\psi)$$

    and $d_i(\hat s) = 1$ otherwise, and the promise-keeping constraint

    $$\sum_{i = 1}^2 \pi_i \Bigl\{\upsilon(w_i) + \beta E_{\hat s}\bigl[d_i(\hat s)\, U(\hat\psi) + (1 - d_i(\hat s))\bigl(\hat V_i(\hat s) + \lambda_e R(\hat V_i(\hat s), \hat\psi)\bigr)\bigr]\Bigr\} = V.$$

- **Tightness.** In every submarket, $k \ge q(\theta(x, \psi))\, J(x, \psi, z_0)$ and $\theta(x, \psi) \ge 0$, with complementary slackness.
- **Equilibrium.** A *recursive equilibrium* consists of functions $\theta$, $R$ with policy $m$, $U$, $J$ with contract policy $c$, and a transition probability for the aggregate state, such that $\theta$ satisfies the tightness condition, $R$, $m$ and $U$ satisfy the workers' equations, $J$ and $c$ solve the contract problem, and the transition is derived from the policies $(m, c)$ and the distributions of $(\hat y, \hat z)$. A *block recursive equilibrium* is a recursive equilibrium in which $\theta$, $R$, $m$, $U$, $J$ and $c$ depend on $\psi$ only through $y$.
- **Firm values.** For constants $\bar B_J \ge \underline B_J > 0$ and $\underline J \le \bar J$, let $\mathcal J$ be the set of functions $J \colon X \times Y \times Z \to \mathbb R$ such that, for all $(y, z)$:

    $$-\bar B_J (V_2 - V_1) \le J(V_2, y, z) - J(V_1, y, z) \le -\underline B_J (V_2 - V_1)$$

    whenever $V_1 \le V_2$; $\underline J \le J \le \bar J$; and $J(\cdot, y, z)$ is concave.

## Expansion

Statement prerequisites:

None: the model is stated directly; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- G. Menzio and S. Shi, "Block recursive equilibria for stochastic models of search on the job", *Journal of Economic Theory* 145(4):1453–1494, 2010, <https://doi.org/10.1016/j.jet.2009.10.016> (version read: the publisher's typeset accepted article, marked "article in press"): Section 2 (agents and markets, the contractual environment with dynamic contracts, the worker's problem (2.1)–(2.2), the firm's problem (2.3) and market tightness (2.7)) and Section 3 (Definitions 3.1 and 3.2 and the set $\mathcal J$ with (J1)–(J3)).
