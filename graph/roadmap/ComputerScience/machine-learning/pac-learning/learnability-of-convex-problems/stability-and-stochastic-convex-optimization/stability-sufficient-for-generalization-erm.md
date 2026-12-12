# Stability is sufficient for generalization and necessary and sufficient for consistency of ERM

For bounded losses, a symmetric algorithm that is leave-one-out stable in three senses generalizes, and for empirical risk minimization on a fixed class, leave-one-out stability of the predictions is equivalent to universal consistency.

Let $\mathcal{H}$ be a hypothesis class, $V(h, z) \in [0, M]$ a measurable loss, $S = (z_1, \dots, z_n)$ i.i.d. from $\mu$, $S^{i}$ the sample with $z_i$ removed ($n \ge 2$), $I[h] = \mathbb{E}_\mu V(h, z)$, $I_S[h] = \frac1n\sum_iV(h, z_i)$ and $I_{S^i}$ the empirical risk on $S^i$. For a symmetric algorithm $S \mapsto L_S \in \mathcal{H}$ define, with sequences $\beta_n, \delta_n \to 0$ and suprema over all $\mu$ and $i$:
CVloo stability: $\Pr(|V(L_{S^i}, z_i) - V(L_S, z_i)| > \beta_n) \le \delta_n$;
Eloo stability: $\Pr(|I[L_{S^i}] - I[L_S]| > \beta_n) \le \delta_n$;
EEloo stability: $\Pr(|I_{S^i}[L_{S^i}] - I_S[L_S]| > \beta_n) \le \delta_n$.

**Theorem (Mukherjee-Niyogi-Poggio-Rifkin).** (i) If $L$ is CVloo, Eloo and EEloo stable, then it generalizes: $I[L_S] - I_S[L_S] \to 0$ in probability, uniformly over $\mu$. (ii) For empirical risk minimization on $\mathcal{H}$ (an algorithm returning an exact empirical minimizer, assumed to exist, or an almost-ERM in the source's sense), CVloo stability is necessary and sufficient for universal consistency, $I[L_S] - \inf_{h \in \mathcal{H}}I[h] \to 0$ in probability uniformly over $\mu$. This statement concerns the given ERM rule on the given class; it does not identify consistency of a particular regularized rule with uniform convergence over $\mathcal{H}$.

## Expansion

For (i), decompose $I[L_S] - I_S[L_S]$ through leave-one-out errors: CVloo stability makes the leave-one-out estimate close to the empirical error, and Eloo/EEloo stability control the fluctuation of the true error, yielding convergence in probability via a variance bound of Devroye-Wagner type. For (ii), an exact empirical minimizer satisfies $V(L_{S^i}, z_i) - V(L_S, z_i) \ge 0$, and the mean of this difference is $\mathbb{E}\,I[L_{S^i}] - \mathbb{E}\,I_S[L_S]$; relate its smallness to consistency of the given rule. Consistency of one fixed rule does not give uniform convergence over $\mathcal{H}$: with loss $V(h, z) = h(z)$ and the indicators of finite sets, the rule returning the empty set is an exact and consistent empirical minimizer. A good expansion adds pages for the leave-one-out stability notions and the variance bound for leave-one-out estimates.

## Depends on

- [Leave One Out Risk](../../../generalization-bounds-and-concentration/algorithmic-stability/leave-one-out-risk.md)
- [Uniform convergence property and eps-representative samples](../../agnostic-pac-learning-and-uniform-convergence/uniform-convergence-property-and-eps-representative-samples.md)

## Proof depends on

- [On-average replace-one stability](../../../generalization-bounds-and-concentration/algorithmic-stability/on-average-replace-one-stability.md)
- [VC classes have uniform convergence (upper half of the quantitative fundamental theorem)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/vc-classes-have-uniform-convergence.md)
- [Uniform convergence implies ERM is an agnostic PAC learner](../../agnostic-pac-learning-and-uniform-convergence/uniform-convergence-implies-erm-is-an-agnostic-pac-learner.md)

## Sources

- Sayan Mukherjee, Partha Niyogi, Tomaso Poggio, Ryan Rifkin, *Learning theory: stability is sufficient for generalization and necessary and sufficient for consistency of empirical risk minimization*, Advances in Computational Mathematics 25(1-3) (2006), Theorems 3.5 and 3.7 and Section 3 (CVEEEloo stability and consistency of ERM). <https://doi.org/10.1007/s10444-004-7634-z>
