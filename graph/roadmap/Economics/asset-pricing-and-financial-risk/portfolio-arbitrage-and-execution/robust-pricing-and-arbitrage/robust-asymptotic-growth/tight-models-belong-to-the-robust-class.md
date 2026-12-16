# Tight models belong to the robust class

For the [robust asymptotic growth problem](robust-asymptotic-growth-problem.md), let $P \in \Pi$ be such that $X$ is tight in $E$ under $P$: for every $\varepsilon > 0$ there is a compact $K_\varepsilon \subset E$ with $\sup_{t \ge 0} P[X_t \notin K_\varepsilon] \le \varepsilon$. Then $P \in \Pi^*$, whichever $\eta^*$ defines $\Pi^*$.

## Depends on

- [Robust asymptotic growth problem](robust-asymptotic-growth-problem.md)

## Proof

Fix $\varepsilon, \delta > 0$. Since $\eta^*$ is continuous and strictly positive, $\beta_\varepsilon = \max_{x \in K_\varepsilon}|\log\eta^*(x)|$ is finite. For $t > \beta_\varepsilon/\delta$, the event $\{t^{-1}\log\eta^*(X_t) < -\delta\}$ forces $X_t \notin K_\varepsilon$, so

$$P[t^{-1}\log\eta^*(X_t) < -\delta] \le P[X_t \notin K_\varepsilon] \le \varepsilon.$$

Hence $\lim_{t \to \infty} P[t^{-1}\log\eta^*(X_t) \ge -\delta] = 1$, so the constant $-\delta$ is admissible in the essential supremum defining $P\text{-}\liminf_{t \to \infty} t^{-1}\log\eta^*(X_t)$, which is therefore at least $-\delta$ almost surely. As $\delta > 0$ is arbitrary, $P \in \Pi^*$.

## Sources

- C. Kardaras and S. Robertson, "Robust maximization of asymptotic growth", *The Annals of Applied Probability* 22(4):1576–1610, 2012, <https://doi.org/10.1214/11-AAP802>, read from the IMS electronic reprint arXiv:1005.3454v4, which differs from the original only in pagination and typographic detail: Section 2.1, Remark 2.2.
