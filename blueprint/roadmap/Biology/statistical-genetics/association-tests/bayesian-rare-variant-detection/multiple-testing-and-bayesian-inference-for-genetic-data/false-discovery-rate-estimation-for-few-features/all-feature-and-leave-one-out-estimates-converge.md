# All-feature and leave-one-out estimates converge

This page compares two minimum-codelength parameters as the number $N$ of features grows. One is fitted to all features, and the other is fitted after leaving a single feature out. The statistics are drawn independently from a common distribution.

**Setting.** For $j = 1, 2, \dots$, a function $T$ reduces the data vector $X_j$ of feature $j$ (a gene, protein or metabolite) to a scalar statistic $T(X_j)$. The family $\{g_\theta : \theta\in\Theta\}$ is a parametric family of probability density functions of the statistic, indexed by the parameter of interest $\theta$ in the parameter space $\Theta$. For each $\theta$, $g_\theta$ is the density of the statistic when the feature's parameter equals $\theta$, and $\theta_0\in\Theta$ is the known null value, so $g_{\theta_0}$ is the null density. The **all-feature parameter** $\theta^{\ddagger}$ minimizes $\sum_{j=1}^N \min\big(-\log g_\theta(T(X_j)), -\log g_{\theta_0}(T(X_j))\big)$ over $\theta\in\Theta$. For $i\in\{1,\dots,N\}$, the **leave-feature-$i$-out parameter** $\theta_i^{\dagger}$ minimizes the same sum with the term $j = i$ removed. The probability distribution $P_\star$ is a distribution of each $X_j$, $E_\star$ is the expectation with respect to $P_\star$, and almost-sure convergence is with respect to $P_\star$.

**Theorem.** If the $X_j$ are IID under some $P_\star$, with $E_\star \log g_\theta(T(X_j)) < \infty$ for all $\theta$ and the relevant maximizers almost surely unique, then the all-feature parameter and each leave-feature-$i$-out parameter differ by a quantity that tends to $0$ almost surely as $N\to\infty$. Here the relevant maximizers are $\theta^{\ddagger}$ and $\theta_i^{\dagger}$, and the conclusion is $\theta^{\ddagger} - \theta_i^{\dagger} \to 0$ almost surely for every $i\in\{1,\dots,N\}$.

The correction therefore matters only when the number of features is small.

## Depends on

None.

## Proof depends on

- [Approximate codelength parameter is an MLE](approximate-codelength-parameter-is-an-mle.md)

## Expansion

The strong law of large numbers applied to the averages over $\{1,\dots,N\}$ and over $\{1,\dots,N\}\setminus\{i\}$ gives the same limiting objective, so the two argmax values converge to each other.

## Sources

- M. Padilla and D. R. Bickel, "Estimators of the local false discovery rate designed for small numbers of tests", *Statistical Applications in Genetics and Molecular Biology* 11(5) (2012), article 4, <https://doi.org/10.1515/1544-6115.1807>; preprint "Empirical Bayes methods corrected for small numbers of tests", arXiv:1009.5981 (2010), Appendix A, Theorem 3, <https://doi.org/10.48550/arXiv.1009.5981>.
