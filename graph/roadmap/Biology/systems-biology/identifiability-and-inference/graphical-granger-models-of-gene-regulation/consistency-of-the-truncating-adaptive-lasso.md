# Consistency of the truncating adaptive lasso

**Hypotheses.** In the [truncating lasso estimator](truncating-lasso-estimator-of-a-graphical-granger-model.md) of a graphical Granger model with $p$ genes, let $s$ be the total number of true edges and $\mathrm{pa}_i$ the set of true regulators of gene $i$. Assume that the $n$ replicates are independent and identically distributed draws of a zero-mean Gaussian vector $(X^1_{1:p},\dots,X^T_{1:p})$, and, as $n \to \infty$:

1. $p = p(n) = O(n^a)$ for some $a > 0$ and $|\mathrm{pa}_i| = O(n^b)$ with $s\,n^{2b-1}\log n = o(1)$;
2. there is $\nu > 0$ with $\operatorname{Var}(X^T_i \mid X^{T-d:T-1}_{1:p}) \ge \nu$ for all $n$ and $i$;
3. there are $\delta > 0$ and $\xi > b$ such that every partial correlation $\pi_{ij}$ between $X_i$ and a true regulator $X_j$ satisfies $|\pi_{ij}| \ge \delta n^{-(1-\xi)/2}$;
4. $\lambda \asymp n^{-(1-\zeta)/2}$ for some $b < \zeta < \xi$, the adaptive weights come from an initial lasso fit with penalty $\lambda^0 = O(\sqrt{\log p / n})$, and $\Psi^t = (g e^n)^{\mathbb{1}\{\|A^{(t-1)}\|_0 < p^2\beta/(T-t)\}}$ for a large constant $g$ (that is, $M = g e^n$);
5. the number of true causal effects diminishes with the lag.

**Theorem.** Then (i) with probability tending to $1$ no false Granger-causal effect is included and the signs of the included effects are correct; (ii) if $\beta = 0$, with probability tending to $1$ the included effects are exactly the true Granger-causal effects, so the largest lag carrying an estimated effect equals the largest lag carrying a true effect (the order of the autoregression).

The source states (ii) for every $\beta$: "With probability asymptotically larger than 1 − β, true Granger-causal effects and the order of the VAR model are correctly determined." For $\beta > 0$ this fails under hypotheses 1–5. Take $\beta = 1/2$, $p = 4$, $T = 3$ and a fixed Gaussian autoregression of order $2$ with two true effects at lag $1$ (coordinates $1$ and $2$ into coordinate $4$) and one at lag $2$ (coordinate $3$ into coordinate $4$), the other coordinates pure innovations; then $s = 3$, $b = 0$, any $0 < \zeta < \xi < 1$ works, and the number of effects diminishes with the lag. When lag $1$ is estimated correctly it carries $2 < p^2\beta/(T-2) = 8$ edges, so $\Psi^2 = g e^n$ and the KKT condition forces the lag-$2$ coefficient to $0$ with probability tending to $1$, while overfilling lag $1$ is excluded by (i); so the probability of recovering the true effects and the order tends to $0$, not to at least $1 - 1/2$. The source's proof bounds the fraction of true effects lost after the truncation by $\beta$, which does not bound the probability of missing none. The page therefore states (ii) for $\beta = 0$ only, where the penalty never truncates.

## Expansion

For $\beta = 0$ the indicator in $\Psi^t$ is never $1$, so $\Psi^t = 1$ for every lag and the estimator is the adaptive lasso on the time-ordered DAG; variable-selection and sign consistency follow from the corresponding high-dimensional DAG result (Theorem 3 of Shojaie and Michailidis, Biometrika 2010, stated for zero-mean Gaussian variables observed in $n$ i.i.d. samples, which is why the Gaussian i.i.d. assumption is needed), which gives (ii) and, since $\beta$ does not affect false positives, (i) for every $\beta$. For $\beta > 0$, let $t_0$ be the first lag with fewer than $p^2\beta/(T-t_0)$ estimated edges. By the KKT conditions a coefficient at lag $t \ge t_0$ enters only if $|2n^{-1}(\mathcal{X}^t_j)^\top(\mathcal{X}^T_i - \mathcal{X}^t\theta^t)| > \Psi^t\lambda w^t_j$; the left side grows polynomially in $n$ while $\Psi^t$ grows exponentially, so all such coefficients vanish. A false positive before $t_0$ could lead to overestimating the order, which happens only with exponentially small probability; a true edge missed before $t_0$, or a true lag that carries fewer than $p^2\beta/(T-t)$ true effects, triggers the truncation early and leads to underestimating it, which the example above shows can happen with probability tending to $1$.

## Depends on

- [Truncating lasso estimator of a graphical Granger model](truncating-lasso-estimator-of-a-graphical-granger-model.md)

## Sources

- Shojaie A, Michailidis G, "Discovering graphical Granger causality using the truncating lasso penalty", Bioinformatics (2010), Appendix A, Theorem (Consistency of Truncating Adaptive Lasso) and its proof, <https://doi.org/10.1093/bioinformatics/btq377>, PMCID PMC2935442.
- Shojaie A, Michailidis G, "Penalized likelihood methods for estimation of sparse high-dimensional directed acyclic graphs", Biometrika 97 (2010) 519–538, Theorem 3 (the Gaussian i.i.d. setting of the consistency argument), <https://doi.org/10.1093/biomet/asq038>.
