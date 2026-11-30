# Mean of the sufficient statistic

Let $X$ be a finite set, $\iota$ a finite index set, $h : X \to \mathbb{R}$ base weights and $T : X \to \mathbb{R}^\iota$ a sufficient statistic, with [density](density-2.md) $p_\eta(x) = h(x) e^{\eta \cdot T(x) - A(\eta)}$, where $A(\eta) = \log \sum_x h(x) e^{\eta \cdot T(x)}$ is the [log-partition function](log-partition-2.md), with $\log y = \log|y|$ for $y < 0$ and $\log 0 = 0$. The mean of the sufficient statistic at $\eta \in \mathbb{R}^\iota$ is

$$\mu(\eta) = \sum_{x \in X} p_\eta(x)\, T(x),$$

for any real $h$. It is the mean of $T$ under the exponential-family distribution when $h \ge 0$ and $\sum_x h(x) > 0$.
