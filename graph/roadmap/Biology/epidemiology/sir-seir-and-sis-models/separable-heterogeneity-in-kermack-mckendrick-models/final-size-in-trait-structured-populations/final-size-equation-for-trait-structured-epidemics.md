# Final size equation for trait-structured epidemics

**Model.** Hosts carry a static trait $x$ in a metric space $\Omega$ that the Euclidean distance identifies with a Borel subset of $\mathbb R^n$ (an isometry onto a Borel set), with its Borel $\sigma$-algebra; compactness in items 5–6 is for this metric ([trait model](trait-model.md), [standing hypotheses](admissible.md)). The traits are distributed according to a probability measure $\Phi$ in a population of size $N > 0$. The integrated infectivity $k_0(x, \xi) \ge 0$ from a host with trait $\xi$ to a host with trait $x$ is bounded and jointly measurable.

**Next-generation operator.** The next-generation operator in terms of fractions is $(\mathcal K_0\psi)(x) = N\int_\Omega k_0(x, \xi)\psi(\xi)\,\Phi(d\xi)$ on $L^1(\Phi)$, and $R_0$ is its [spectral radius](../../../reproduction-numbers/next-generation-operator-and-basic-reproduction/generation-growth.md) there, $R_0 = \lim_m\|\mathcal K_0^m\|^{1/m}$.

**Final size equation.** For a real profile $y$ on $\Omega$ let $F(y)(x) = 1 - e^{-(\mathcal K_0 y)(x)}$ ([final size operator](final-size-op.md)). A [solution](is-final-size-solution.md) of the final size equation is a measurable attack-rate profile $y \ge 0$ with $y = F(y)$ pointwise.

**Hypotheses.** [(H1)](has-equicontinuous-kernel.md) For every $\epsilon > 0$ there is $\delta > 0$ with $\int_\Omega|k_0(x_1, \xi) - k_0(x_2, \xi)|\,\Phi(d\xi) < \epsilon$ whenever $|x_1 - x_2| < \delta$. [(H2)](has-uniformly-positive-iterate.md) Some [iterated kernel](iter-kernel.md) is uniformly positive: there is $m$ such that for every $n \ge m$, $\inf_{x,\xi}k^n(x, \xi) > 0$, where $k^1 = k_0$ and $k^{n+1}(x, \xi) = \int_\Omega k_0(x, \eta)k^n(\eta, \xi)\,\Phi(d\eta)$.

**Theorem.**

1. $F$ is order preserving on bounded measurable profiles: $y_1 \le y_2$ implies $F(y_1) \le F(y_2)$.
2. Every solution satisfies $y < 1$ pointwise.
3. If $R_0 < 1$, the final size equation has only the trivial solution $y = 0$.
4. Under (H2), every nontrivial solution is strictly positive on $\Omega$.
5. If $\Omega$ is compact and (H1), (H2) hold, there is at most one nontrivial solution.
6. If $\Omega$ is compact, (H1), (H2) hold and $R_0 > 1$, there is exactly one nontrivial solution, and its values are bounded away from $0$ and $1$.

## Remarks

The source takes $R_0$ as the spectral radius of $\mathcal K_0$ on the bounded measurable functions with the supremum norm (Section 3); the statement above takes it on $L^1(\Phi)$.

## Sources

- Martin Bootsma, Danny Chan, Odo Diekmann and Hisashi Inaba, "The effect of host population heterogeneity on epidemic outbreaks", Mathematics in Applied Sciences and Engineering 5 (2024), 1–35, <https://doi.org/10.5206/mase/16718>; numbering as in arXiv:2308.06593v2: Section 2 (renewal equation), Section 3 (next-generation operator and $R_0$), Section 5, Lemma 5.1, Theorem 5.2, Lemma 5.3, Theorems 5.4 and 5.5 (Lemma 4.1 to Theorem 4.5 in v1): Lemma 5.1 (items 1–2), Theorem 5.2 (item 3), Lemma 5.3 (item 4), Theorems 5.4 and 5.5 (items 5–6).
