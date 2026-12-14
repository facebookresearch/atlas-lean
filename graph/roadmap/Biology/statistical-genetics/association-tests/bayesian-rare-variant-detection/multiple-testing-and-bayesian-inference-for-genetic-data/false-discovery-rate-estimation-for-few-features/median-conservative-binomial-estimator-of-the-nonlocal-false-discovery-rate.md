# Median-conservative binomial estimator of the nonlocal false discovery rate

**Setting.** Let $N \ge 0$ be a number of features, $\pi_0 \in [0,1]$ the probability that a feature's null hypothesis is true, and $\Pi_0(\mathcal{T}), \Pi_1(\mathcal{T}) \in [0,1]$ the probabilities that its test statistic lies in a rejection region $\mathcal{T}$ when its null hypothesis is true and when it is false. Let

$$\Pi(\mathcal{T}) = \pi_0 \Pi_0(\mathcal{T}) + (1 - \pi_0) \Pi_1(\mathcal{T}),$$

and let the **nonlocal false discovery rate** be $\Phi(\mathcal{T}) = \pi_0 \Pi_0(\mathcal{T}) / \Pi(\mathcal{T})$, with $\Phi(\mathcal{T}) = 0$ when $\Pi(\mathcal{T}) = 0$.

For a success probability $\Pi' \in [0,1]$ and a count $x \in \{0, 1, 2, \dots\}$, let $S_1(\Pi'; x) = \Pr(Y > x) + \Pr(Y = x)$, where $Y$ has the binomial law with parameters $N$ and $\Pi'$. For a real $\alpha$ let

$$S_1^{-1}(\alpha; x) = \inf\{\Pi' \in [0,1] : \alpha \le S_1(\Pi'; x)\},$$

with $S_1^{-1}(\alpha; x) = 0$ when no $\Pi' \in [0,1]$ has $\alpha \le S_1(\Pi'; x)$. The **confidence-posterior median** estimate is

$$\widetilde\Phi(\mathcal{T}; x) = \min\bigl(\Pi_0(\mathcal{T}) / S_1^{-1}(1/2; x),\ 1\bigr),$$

with $\widetilde\Phi(\mathcal{T}; x) = 1$ when $S_1^{-1}(1/2; x) = 0$.

**Proposition.** If the number $X$ of statistics in $\mathcal{T}$ has the binomial law with parameters $N$ and $\Pi(\mathcal{T})$, then $\widetilde\Phi(\mathcal{T}; X)$ is median conservative, that is,

$$\Pr\bigl(\widetilde\Phi(\mathcal{T}; X) \ge \Phi(\mathcal{T})\bigr) \ge \tfrac12 .$$

This holds for every $N$, $N = 0$ included, and every $\pi_0, \Pi_0(\mathcal{T}), \Pi_1(\mathcal{T}) \in [0,1]$.

## Sources

- D. R. Bickel, "Simple estimators of false discovery rates given as few as one or two p-values without strong parametric assumptions", *Statistical Applications in Genetics and Molecular Biology* 12 (2013), 529–543, <https://doi.org/10.1515/sagmb-2013-0003>; preprint arXiv:1106.4490v1 (2011), Section 2, equations (2), (5), (6) and (8) and Proposition 1, <https://doi.org/10.48550/arXiv.1106.4490>. The source states the proposition under the independence of $T_1, \dots, T_N$, for $\pi_0, \Pi_0(\mathcal{T}), \Pi(\mathcal{T}) \in [0,1]$, and defines $S_C^{-1}$ for $C \in [0,1]$ by $S_C^{-1}(S_C(\Pi(\mathcal{T}); x); x) = \Pi(\mathcal{T})$ (equation (6)); this page takes $C = 1$. The source does not state the form of $\Pi(\mathcal{T})$ above, the infimum, the case $N = 0$ or the values at a zero denominator.
