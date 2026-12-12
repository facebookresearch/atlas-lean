# Three classes of travelling waves in the mutant–immune cell model

**Setting.** After reduction to a slow invariant manifold, the densities of mutant epithelial cells $M(x,t)$ and immune cells $I(x,t)$, both in $[0,1]$, obey

$$
M_t = M_{xx} + I M (1-M), \qquad I_t = D I_{xx} + \delta^{-1} f(M,I),
$$

$$
f(M,I) = \frac{a(\sigma)\, I\,\big(b(\sigma)(\sigma-1) + b(\sigma) M - I\big)}{\alpha_2 I + \beta_2 (1-M)}, \qquad a(\sigma) = \beta_1(\beta_2\sigma + \alpha_2), \quad b(\sigma) = \frac{\beta_2}{\beta_2\sigma + \alpha_2},
$$

with $D, \beta_2, \alpha_2 > 0$, $\delta > 0$ small (slow mutant growth relative to the immune response) and $\sigma > 0$ a ratio of growth to decay rates of the non-mutant components, $\beta_1 = \beta_1(\sigma) = \alpha_2/(\sigma\beta_2)$, so that $\sigma = \alpha_2/(\beta_1\beta_2)$. A **full-transition permanent form travelling wave** (FPTW) is a solution of the travelling-wave equations in $z = x - vt$, with speed $v > 0$ and $(M,I) \in [0,1]^2$, that tends to the fully mutant inflamed state $(1, b(\sigma)\sigma)$ as $z \to -\infty$ and to $(0,0)$ as $z \to +\infty$. An upper-transition wave (UPTW) tends to $(1, b(\sigma)\sigma)$ at $-\infty$ and to $(0, b(\sigma)(\sigma-1))$ at $+\infty$, and a lower-transition wave (LPTW) to $(0, b(\sigma)(\sigma-1))$ at $-\infty$ and to $(0,0)$ at $+\infty$. As $\delta \to 0$ the immune density is slaved, $I \approx b(\sigma)\,(M-(1-\sigma))_+$ (made precise in item 1), and $M$ solves the reduced problem

$$
\tilde M'' + v \tilde M' + F(\tilde M) = 0, \qquad F(X) = H_0(X)\,X(1-X), \quad H_0(X) = b(\sigma)\,(X-(1-\sigma))_+ ,
$$

for $\sigma < 1$ with $\tilde M(0) = 1-\sigma$ (a monotone profile from $1$ to $0$); for $\sigma = 1$ it is $F(X) = b(1)X^2(1-X)$ with $\tilde M(0) = 1/2$.

**Theorem.** There is $\delta_0 > 0$ such that for $0 < \delta < \delta_0$:

1. (Bistable reaction with cut-off, $\sigma < 1$.) The reduced problem has a monotone profile with $0 < \tilde M < 1$ for the speed $v$ exactly when $v = v^*(\sigma)$, the profile is then unique, and $\tilde M(z) = (1-\sigma)e^{-v^*(\sigma) z}$ for $z \ge 0$. The function $v^*$ is positive, continuous and strictly increasing on $(0,1)$, with $v^*(\sigma) = O(\sigma^{3/2})$ as $\sigma \to 0^+$ and $v^*(\sigma) \to \sqrt{b(1)/2}$ as $\sigma \to 1^-$. For $\delta \le \sigma < 1$ there is an FPTW with $M(0) = 1-\sigma$, and it is unique, in speed and profile, among those with $M(0) = 1-\sigma$; its speed tends to $v^*(\sigma)$ as $\delta \to 0^+$, its mutant profile converges uniformly to $\tilde M$, and its immune profile converges pointwise to $H_0(\tilde M)$.
2. (Cubic Fisher reaction, $\sigma = 1$.) There is a unique FPTW up to translation for each speed $v \ge v_m(\delta)$, where $v_m(\delta) > 0$ and $v_m(\delta) \to \sqrt{b(1)/2}$ as $\delta \to 0^+$, and there is none for $0 \le v < v_m(\delta)$. The reduced cubic Fisher problem $\tilde M'' + v\tilde M' + b(1)\tilde M^2(1-\tilde M) = 0$ with $\tilde M(0) = 1/2$ has a strictly decreasing profile from $1$ to $0$ for each $v \ge \sqrt{b(1)/2}$, unique, and none for $0 \le v < \sqrt{b(1)/2}$. At the minimal speed $v^* = \sqrt{b(1)/2}$ the profile is $\tilde M(z) = e^{-v^* z}/(1+e^{-v^* z})$, while for $v > v^*$ it decays algebraically, $\tilde M(z) \sim v/(b(1) z)$ as $z \to \infty$. At the minimal speed, and for each $v > v^*$, there are FPTWs with $M(0) = 1/2$ for small $\delta$ whose mutant profile converges uniformly to the reduced profile and whose immune profile converges uniformly to $b(1)\tilde M$.
3. (KPP reaction, $\sigma > 1$.) There are no FPTWs. Every lower-transition wave has $M \equiv 0$ and $I > 0$, and, rescaled, solves the KPP problem $J'' + v' J' + G(J) = 0$ with $G(X) = X(1-X)/(1+\gamma X)$, which satisfies $G(X) \le X$ on $[0,1]$, and $\gamma = \alpha_2 b(\sigma)(\sigma-1)/\beta_2$; this problem has a strictly decreasing profile from $1$ to $0$ exactly when $v' \ge 2$. Lower-transition waves exist, unique up to translation, for each speed $v$ at least the minimal lower speed $2\sqrt{a(\sigma)b(\sigma)(\sigma-1)/\beta_2}\,\sqrt{D}/\sqrt{\delta}$, and none for smaller speeds. Upper-transition waves exist, unique up to translation, exactly for speeds at least a minimal speed $v_m^U(\delta,\sigma)$, which tends as $\delta \to 0^+$ to $V_m(\sigma)\sqrt{b(\sigma)(\sigma-1)}$, where $V_m(\sigma) = \sqrt2\sqrt{\sigma-1} + (\sqrt2\sqrt{\sigma-1})^{-1}$ for $1 < \sigma < 3/2$ and $V_m(\sigma) = 2$ for $\sigma \ge 3/2$. At leading order they follow the Fisher problem $M'' + VM' + R(M) = 0$ with $R(X) = X(1 + (\sigma-1)^{-1}X)(1-X)$, which is Fisher-type without the KPP gradient constraint and has a strictly decreasing profile from $1$ to $0$ exactly when $V \ge V_m(\sigma)$; for each $V > V_m(\sigma)$, upper-transition waves of speed $V\sqrt{b(\sigma)(\sigma-1)}$ converge, after a shift $\xi(\delta)$ and the rescaling $y = S z$ with $S = \sqrt{b(\sigma)(\sigma-1)}$, uniformly to such a profile $M^*$: $M(y/S + \xi(\delta)) \to M^*(y)$ and $I(z + \xi(\delta)) \to b(\sigma)\big((\sigma-1) + M^*(Sz)\big)$.

## Sources

- Blaine van Rensburg, David J. Needham, Fabian Spill, Alexandra Tzella, "The role of mutants in the spatio-temporal progression of inflammatory bowel disease: three classes of permanent form travelling waves", arXiv (2025). Section 2 and Section 4 (Definitions 4.1–4.3, Theorems 4.1–4.9). <https://doi.org/10.48550/arXiv.2501.07205>. Published version: SIAM Journal on Applied Dynamical Systems 25(2) (2026), 902–939, <https://doi.org/10.1137/25m1781760>; locators above refer to the arXiv version.
