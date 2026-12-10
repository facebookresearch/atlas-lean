# The tail-network recursion has a unique solution

Use the [nested CES production network economy](nested-ces-production-network-economy.md), with labor share $1 - \alpha$, so that $0 \le \alpha < 1$, input weights $A_{i,j} \ge 0$ with $\sum_j A_{i,j} = 1$, and elasticities $\sigma_i > 0$. Let $S_i = \{j : A_{i,j} > 0\}$, which is nonempty, and for $\varphi \in \mathbb{R}^N$ let

$$f_i(\varphi) = \begin{cases} \max_{j \in S_i} \varphi_j & \text{if } \sigma_i < 1, \\ \sum_j A_{i,j} \varphi_j & \text{if } \sigma_i = 1, \\ \min_{j \in S_i} \varphi_j & \text{if } \sigma_i > 1. \end{cases}$$

**Theorem.** For every direction $\theta \in \mathbb{R}^N$ there is exactly one $\varphi(\theta) \in \mathbb{R}^N$ with

$$\varphi_i(\theta) = -\theta_i + \alpha f_i\bigl(\varphi(\theta)\bigr) \qquad (i = 1, \dots, N),$$

and $\theta \mapsto \varphi(\theta)$ is continuous.

In Lemma 1 of the source, $\varphi_i(\theta)$ is the slope in $t$ of the asymptote of the log price of good $i$ when log productivities are $z = \theta t$ with $\theta^{\top}\theta = 1$ and $t \to \infty$. This page states the recursion for these slopes and its solution, not that asymptotic statement.

**Proof.** Each $f_i$ is $1$-Lipschitz for the sup norm. If $\max_{j \in S_i} \varphi_j = \varphi_k$, then

$$\max_{S_i} \varphi - \max_{S_i} \psi \le \varphi_k - \psi_k \le \|\varphi - \psi\|_\infty,$$

and by symmetry $|\max_{S_i} \varphi - \max_{S_i} \psi| \le \|\varphi - \psi\|_\infty$. The same argument applies to the minimum, and

$$|\sum_j A_{i,j}(\varphi_j - \psi_j)| \le \sum_j A_{i,j} \|\varphi - \psi\|_\infty = \|\varphi - \psi\|_\infty.$$

Hence $T_\theta(\varphi) = -\theta + \alpha f(\varphi)$ satisfies

$$\|T_\theta \varphi - T_\theta \psi\|_\infty \le \alpha \|\varphi - \psi\|_\infty,$$

and by induction

$$\|T_\theta^n \varphi - T_\theta^n \psi\|_\infty \le \alpha^n \|\varphi - \psi\|_\infty,$$

with $\alpha^n \to 0$. Since $\mathbb{R}^N$ with the sup metric is a nonempty complete metric space, $T_\theta$ has a fixed point by [fixed points of maps whose iterates have null Lipschitz constants](../../../../Analysis/fixed-point-theory/exists-fixed-point-of-iterate-lipschitz.md). Two fixed points $\varphi, \psi$ satisfy $\|\varphi - \psi\|_\infty \le \alpha \|\varphi - \psi\|_\infty$, so they coincide. Finally,

$$\varphi(\theta) - \varphi(\theta') = -(\theta - \theta') + \alpha\bigl(f(\varphi(\theta)) - f(\varphi(\theta'))\bigr)$$

gives

$$\|\varphi(\theta) - \varphi(\theta')\|_\infty \le \|\theta - \theta'\|_\infty + \alpha \|\varphi(\theta) - \varphi(\theta')\|_\infty.$$

Hence

$$\|\varphi(\theta) - \varphi(\theta')\|_\infty \le \|\theta - \theta'\|_\infty/(1 - \alpha),$$

so $\varphi$ is continuous. ∎

## Depends on

- [Nested CES production network economy](nested-ces-production-network-economy.md)

## Proof depends on

- [Fixed points of maps whose iterates have null Lipschitz constants](../../../../Analysis/fixed-point-theory/exists-fixed-point-of-iterate-lipschitz.md)

## Sources

- I. Dew-Becker, "Tail risk in production networks", *Econometrica* 91(6):2089–2123, 2023, <https://doi.org/10.3982/ECTA21064>: Section 3.1 (the polar representation (5), Lemma 1 and the recursion (7)) and Appendix A.1 (the fixed-point argument for (44)–(46)). Locators are to the published article: pages 2095–2096 and 2117–2118. The source writes the labor share of sector $i$ as $1 - \alpha_i$ in (7); the economy here has one labor share.
