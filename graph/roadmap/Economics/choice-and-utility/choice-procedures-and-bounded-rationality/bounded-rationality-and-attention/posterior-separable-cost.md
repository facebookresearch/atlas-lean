# Posterior-separable information cost

A posterior-separable cost charges for information through the expected value of a convex function of the posterior minus its value at the prior, generalizing the Shannon cost while keeping its tractable concavification structure.

**Setting.** $\Omega$ is finite and $\mu\in\Delta(\Omega)$. An information structure induces a finitely supported distribution $Q$ of posteriors $\gamma\in\Delta(\Omega)$ that is Bayes plausible: $\sum_\gamma Q(\gamma)\gamma=\mu$.

**Definition (Posterior-separable cost).** Given a convex continuous $T_\mu:\Delta(\Omega)\to\mathbb{R}$, the cost is

$$
K(Q;\mu)=\sum_{\gamma}Q(\gamma)\,T_\mu(\gamma)-T_\mu(\mu).
$$

The cost is uniformly posterior separable (UPS) if $T_\mu=T$ does not depend on the prior.

**Conventions.** Jensen's inequality gives $K\ge0$, with $K=0$ for the uninformative structure $Q=\delta_\mu$. Taking $T(\gamma)=-\lambda H(\gamma)$ recovers $\lambda$ times mutual information. Strict convexity of $T$ makes every nontrivial structure strictly costly.

## Depends on

- [Mutual-information attention cost](mutual-information-attention-cost.md)

## Proof depends on

None.

## Sources

- [Rationally Inattentive Behavior: Characterizing and Generalizing Shannon Entropy](https://doi.org/10.1086/719276) — Caplin, A., Dean, M. and Leahy, J. (2022), Journal of Political Economy 130, 1676–1715.
