# Exact causal tail coefficient asymmetry in heavy-tailed linear SCMs

In a heavy-tailed linear SCM on a DAG with positive edge weights and independent regularly varying disturbances of common tail index $\alpha > 0$, the causal tail coefficient admits an exact closed form yielding $\Gamma_{j_1 \to j_2} = 1$ versus $\Gamma_{j_2 \to j_1} < 1$ whenever $j_1$ causes $j_2$, even with unobserved confounders.

Let $G = (V, E)$ be a finite DAG on $V = \{1, \dots, p\}$ (where a subset $O \subseteq V$ is observed and $V \setminus O$ may represent unobserved confounders) and consider the heavy-tailed linear SCM

$$
X_j = \sum_{k \in \mathrm{pa}(j, G)} \beta_{jk} X_k + \varepsilon_j, \qquad j \in V,
$$

where every edge weight $\beta_{jk}$ ($k \in \mathrm{pa}(j, G)$) is strictly positive and the disturbances $\varepsilon_1, \dots, \varepsilon_p$ are mutually independent continuous real random variables with comparable regularly varying upper tails of common index $\alpha > 0$: there exist a slowly varying function $\ell \in \mathrm{RV}_0$ and constants $c_h > 0$ ($h \in V$) such that $\mathbb{P}(\varepsilon_h > x) \sim c_h\, \ell(x) x^{-\alpha}$ and $\mathbb{P}(\varepsilon_h < -x) = o(\ell(x) x^{-\alpha})$ as $x \to \infty$. The page assumes continuous disturbances and the lower-tail condition $\mathbb{P}(\varepsilon_h < -x) = o(\ell(x) x^{-\alpha})$; Gnecco et al. (Section 2.1, Eq. 4) assume only the comparable upper tails. Denote by $\beta_{h \to j} = ((I_p - B)^{-1})_{jh}$ the sum of path weights over all directed paths from $h$ to $j$ (with $\beta_{j \to j} = 1$, and $\beta_{h \to j} > 0$ for every $h \in \mathrm{An}(j, G)$), and set $A_{jk} = \mathrm{An}(j, G) \cap \mathrm{An}(k, G)$.

1. **Closed-form causal tail coefficient (Lemma 1, Eq. 6).** For every pair of distinct nodes $j, k \in V$, the causal tail coefficient $\Gamma_{j \to k}$ exists and equals

$$
\Gamma_{j \to k} = \frac{1}{2} + \frac{1}{2}\, \frac{\sum_{h \in A_{jk}} c_h\, \beta_{h \to j}^\alpha}{\sum_{h \in \mathrm{An}(j, G)} c_h\, \beta_{h \to j}^\alpha} = 1 - \frac{1}{2}\, \frac{\sum_{h \in \mathrm{An}(j, G) \setminus \mathrm{An}(k, G)} c_h\, \beta_{h \to j}^\alpha}{\sum_{h \in \mathrm{An}(j, G)} c_h\, \beta_{h \to j}^\alpha}
$$

(when all $c_h$ are equal they cancel from the ratio, recovering Eq. 6 of Gnecco et al. 2021; the denominator is strictly positive since $j \in \mathrm{An}(j, G)$ contributes $c_j > 0$).

2. **Four-way causal classification (Theorem 1, Table 1).** For any two distinct observed nodes $j_1, j_2 \in O$:
   - $j_1$ causes $j_2$ ($j_1 \in \mathrm{An}(j_2, G)$, possibly with additional common causes) if and only if $\Gamma_{j_1 \to j_2} = 1$ and $\Gamma_{j_2 \to j_1} \in (1/2, 1)$;
   - $j_2$ causes $j_1$ if and only if $\Gamma_{j_2 \to j_1} = 1$ and $\Gamma_{j_1 \to j_2} \in (1/2, 1)$;
   - $j_1$ and $j_2$ share an ancestor ($A_{j_1 j_2} \ne \emptyset$) with neither causing the other if and only if $\Gamma_{j_1 \to j_2} \in (1/2, 1)$ and $\Gamma_{j_2 \to j_1} \in (1/2, 1)$;
   - $A_{j_1 j_2} = \emptyset$ (no causal link or common cause) if and only if $\Gamma_{j_1 \to j_2} = \Gamma_{j_2 \to j_1} = 1/2$.

## Depends on

- [Causal tail coefficient and its rank-based estimator](causal-tail-coefficient.md)
- [Breiman's lemma and the single-big-jump principle for regularly varying sums](../../infinite-divisibility-regular-variation/multivariate-regular-variation-extremal-graphs/breiman-lemma-and-single-big-jump.md)
- [Solution of linear structural equations](../../../ComputerScience/machine-learning/causal-inference/finite-node-linear-structural-equation-models-an/solve.md)
- [Recursive linear structural equations have a unique solution](../../../ComputerScience/machine-learning/causal-inference/finite-node-linear-structural-equation-models-an/eq-solve-iff.md)

## Proof depends on

- [Causal tail coefficient and its rank-based estimator](causal-tail-coefficient.md)
- [Breiman's lemma and the single-big-jump principle for regularly varying sums](../../infinite-divisibility-regular-variation/multivariate-regular-variation-extremal-graphs/breiman-lemma-and-single-big-jump.md)
- [Probability integral transform](../../distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)
- [Regularly varying function](../../infinite-divisibility-regular-variation/regular-variation/is-regularly-varying.md)

## Sources

- N. Gnecco, N. Meinshausen, J. Peters, and S. Engelke, *Causal discovery in heavy-tailed models*, Annals of Statistics 49 (2021), 1755–1778, [DOI:10.1214/20-AOS2021](https://doi.org/10.1214/20-AOS2021), Section 2.1 (Eqs. 4–5), Section 2.2 (Lemma 1, Eq. 6, Theorem 1, and Table 1), and Section 4.2 (hidden confounders).
