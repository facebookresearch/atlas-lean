# Tsybakov's minimax optimal aggregation rates

Under Gaussian regression with bounded dictionary size $M \ge 2$ and $n$ observations, the minimax optimal aggregation rates are $\frac{\log M}{n}$ for model selection, $\min\bigl(\frac{M}{n}, \sqrt{\frac{\log(1 + M/\sqrt{n})}{n}}\bigr)$ for convex aggregation, and $\frac{M}{n}$ (for $M \le n$) for linear aggregation.

Consider the Gaussian regression model $Y_i = f^*(X_i) + \xi_i$ with $\xi_i \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \sigma^2)$ independent of i.i.d. covariates $X_i \sim P_X$, $n \ge 1$, and a dictionary $\mathcal{D} = \{f_1, \dots, f_M\}$ with $M \ge 2$ and $\|f_j\|_{L^2(P_X)} \le 1$ (and $\|f_j\|_\infty \le L$ for the upper bounds). Then the minimax optimal aggregation rates $\psi_n(M)$ over $\Theta_{\mathrm{MS}}$, $\Theta_{\mathrm{C}}$, and $\Theta_{\mathrm{L}}$ (with $M \le n$ for linear aggregation) are, up to multiplicative constants depending only on $\sigma^2$ and $L$,

$$
\psi_n^{\mathrm{MS}}(M) = \frac{\log M}{n}, \qquad \psi_n^{\mathrm{C}}(M) = \begin{cases} \dfrac{M}{n}, & \text{if } M \le \sqrt{n}, \\[8pt] \sqrt{\dfrac{\log(1 + M / \sqrt{n})}{n}}, & \text{if } M > \sqrt{n}, \end{cases} \qquad \psi_n^{\mathrm{L}}(M) = \frac{M}{n} \quad (M \le n).
$$

For convex aggregation, a phase transition occurs at $M \asymp \sqrt{n}$: when $M \le \sqrt{n}$ the simplex behaves like an $M$-dimensional Euclidean body ($M/n$), whereas when $M > \sqrt{n}$ sparse combinations of $O(\sqrt{n})$ dictionary elements dominate at the slower rate $\sqrt{\log(1 + M/\sqrt{n})/n}$.

## Depends on

- [Model-selection, convex, and linear aggregation problems](statistical-aggregation-problems.md)

## Proof depends on

- [Model-selection, convex, and linear aggregation problems](statistical-aggregation-problems.md)
- [Oracle inequalities for the Gibbs posterior](../../pac-bayes-bounds/pac-bayes-kl-and-catoni-bounds/gibbs-posterior-oracle-inequality.md)

## Expansion

A complete expansion proves matching upper and lower bounds for all three regimes in Tsybakov (2003) and Rigollet–Tsybakov (2012):

1. **Minimax lower bounds via Fano's lemma and Gilbert–Varshamov packings.** Construct $s$-sparse binary packings on the simplex ($s = 1$ for MS, $s \asymp \min(M, \sqrt{n})$ for C, $s = M$ for L with $M \le n$) in an orthonormal dictionary and bound pairwise Kullback–Leibler divergences in Gaussian regression.
2. **Upper bounds via exponential screening / progressive mixture aggregation.** Show that mirror-averaging / exponential-weights aggregation achieves $O(\frac{\log M}{n})$ in expectation for MS, and that greedy/sparse exponential weighting achieves $\psi_n^{\mathrm{C}}(M)$ for convex aggregation.
3. **Linear aggregation upper bound.** Establish the $O(M/n)$ rate for ordinary least-squares projection onto $\operatorname{span}(\mathcal{D})$ when $M \le n$.

## Sources

- A. B. Tsybakov, *Optimal rates of aggregation*, Learning Theory and Kernel Machines (COLT 2003), Lecture Notes in Computer Science 2777, 303–313, Theorem 1. <https://doi.org/10.1007/978-3-540-45167-9_23>
- P. Rigollet and A. B. Tsybakov, *Sparse estimation by exponential weighting*, Statistical Science 27(4) (2012), 558–575, Theorem 2.1 and Section 3. <https://doi.org/10.1214/12-STS393>
