# Persistence and extinction thresholds of stochastic Lotka–Volterra food chains

**Setting.** A food chain of $n$ species consists of a prey $X_1$ with logistic self-limitation and predators $X_2,\dots,X_n$, each eating only the species below it:

$$dX_1 = X_1(a_{10} - a_{11}X_1 - a_{12}X_2)\,dt + X_1\,dE_1, \qquad dX_j = X_j(-a_{j0} + a_{j,j-1}X_{j-1} - a_{j,j+1}X_{j+1})\,dt + X_j\,dE_j \quad (2 \le j \le n),$$

with $a_{n,n+1} = 0$, positive coefficients, and environmental noise $E = \Gamma^\top B$ for a standard Brownian motion $B$, covariance $\Sigma = \Gamma^\top\Gamma = (\sigma_{ij})$. Define the stochastic growth rate of the prey $\tilde a_{10} = a_{10} - \sigma_{11}/2$ and stochastic death rates $\tilde a_{j0} = a_{j0} + \sigma_{jj}/2$ for $j \ge 2$. For $1 \le j \le n$ consider the linear system

$$-a_{11}x_1 - a_{12}x_2 = -\tilde a_{10}, \qquad a_{i,i-1}x_{i-1} - a_{i,i+1}x_{i+1} = \tilde a_{i0}\ (2 \le i < j), \qquad a_{j,j-1}x_{j-1} = \tilde a_{j0}$$

(for $j = 1$, the single equation $a_{11}x_1 = \tilde a_{10}$), written $A_jx = b^{(j)}$ with a $j \times j$ matrix $A_j$; set $x^{(j)} = A_j^{-1}b^{(j)}$. The **invasion rate** of predator $j+1$ into the community $(X_1,\dots,X_j)$ is $\mathcal{I}_{j+1} = -\tilde a_{j+1,0} + a_{j+1,j}\,x_j^{(j)}$, with $\mathcal{I}_1 = \tilde a_{10}$.

**Persistence notions** (the source's Definitions 1.1 and 1.5). The species $(X_1,\dots,X_j)$ are *time-average persistent in probability* if for every $\varepsilon > 0$ there is a compact set $K_\varepsilon \subset (0,\infty)^j$ with $\liminf_{t\to\infty}\frac1t\int_0^t \mathbb{P}_x\{(X_1(s),\dots,X_j(s)) \in K_\varepsilon\}\,ds \ge 1 - \varepsilon$. The chain is *strongly stochastically persistent* if it has a unique invariant probability measure $\pi^*$ on the open orthant and $\lim_{t\to\infty}\|P_X(t,x,\cdot) - \pi^*\|_{TV} = 0$ for every $x$ there. The *occupation measures* are $\tilde\Pi_t(B) = \frac1t\int_0^t \mathbf{1}\{X(s) \in B\}\,ds$, and $\delta^*$ is the Dirac measure at the origin.

**Theorem.** Assume $a_{11} > 0$ and $X(0)$ in the open orthant.
1. (Persistence.) If $\mathcal{I}_n > 0$, the chain is time-average persistent in probability and

$$\lim_{t\to\infty}\frac1t\int_0^t \mathbb{E}\,X_k(s)\,ds = x_k^{(n)} > 0, \qquad k = 1,\dots,n.$$

If moreover $\Sigma$ is positive definite, the chain is strongly stochastically persistent: it has a unique invariant probability measure $\pi^{(n)}$ on the open orthant and converges to it in total variation, with $\mathbb{E}_{\pi}X_k = x_k^{(n)}$.
2. (Truncation of the chain.) If $\mathcal{I}_{j^\ast} > 0$ and $\mathcal{I}_{j^\ast + 1} \le 0$ for some $1 \le j^\ast < n$, the top predators $X_{j^\ast+1},\dots,X_n$ go extinct weakly in mean, $\lim_{t\to\infty}\frac1t\int_0^t\mathbb{E}\,X_k(s)\,ds = 0$ for $k > j^\ast$, while $X_1,\dots,X_{j^\ast}$ are time-average persistent in probability with $\lim_{t\to\infty}\frac1t\int_0^t\mathbb{E}\,X_k(s)\,ds = x_k^{(j^\ast)} > 0$ for $k \le j^\ast$.
3. (Two species.) For $n = 2$: if $\mathcal{I}_1 \le 0$, almost surely the occupation measures $\tilde\Pi_t$ converge weakly to $\delta^*$ as $t \to \infty$, $\frac1t\ln X_1 \to \tilde a_{10}$ and $\frac1t\ln X_2 \to -\tilde a_{20}$ (so $X_2$, and $X_1$ when $\mathcal{I}_1 < 0$, go extinct exponentially fast); if $\mathcal{I}_1 > 0$ and $\mathcal{I}_2 < 0$, almost surely the occupation measures converge weakly to the unique invariant probability measure $\pi^{(1)}$ of the prey alone on $(0,\infty)$ and $\frac1t\ln X_2 \to \mathcal{I}_2$, so the predator goes extinct exponentially fast at rate $\mathcal{I}_2$.

## Sources

- Alexandru Hening, Dang H. Nguyen, "Stochastic Lotka–Volterra food chains", Journal of Mathematical Biology 77 (2018), 135–163, <https://doi.org/10.1007/s00285-017-1192-8>. Published version of arXiv:1703.04809, cited next; locators there refer to the arXiv version.
- Alexandru Hening, Dang H. Nguyen, "Stochastic Lotka-Volterra food chains", arXiv:1703.04809 (2017), Section 1 (models, Theorem 1.1, Definitions 1.1–1.5, Theorem 1.2, Remarks 1.3–1.5), Section 2 (occupation measures, defined in the mathematical framework), Section 3 (Lemmas 3.2–3.6) and Section 4 (Lemma 4.1, Remark 4.1), <https://doi.org/10.48550/arXiv.1703.04809>.
