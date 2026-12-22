# Improper versus proper learning separation in logistic regression

In statistical logistic regression over a Euclidean ball of radius $B$, proper predictors suffer polynomial degradation at moderate sample sizes $n = O(e^B)$ ($\Omega(B^{2/3}/n^{2/3})$ in $d = 1$ and $\Omega(\sqrt{B/n})$ in $d \ge 2$), whereas improper estimators achieve fast $O((d + B^2 R^2)/n)$ excess risk for every $B > 0$.

Consider statistical logistic regression with covariates $X_i \in \mathbb{R}^d$ satisfying $\|X_i\|_2 \le R$ (take $R = 1$ in the first item), binary labels $Y_i \in \{-1, +1\}$, logistic loss $\ell(w; x, y) = \log(1 + e^{-y \langle w, x \rangle})$, and parameter ball $\mathcal{W}_B = \{w \in \mathbb{R}^d : \|w\|_2 \le B\}$ with $B > 0$:

1. **Proper learning lower bounds (Hazan–Koren–Levy Theorems 2 and 4).** For any proper learner outputting $\hat{w}_n \in \mathcal{W}_B$ on sample budget $n = O(e^B)$: in dimension $d = 1$ (with $B \ge 1$), there exists a distribution $D$ on $[-1, 1] \times \{-1, +1\}$ forcing expected excess risk $\Omega(B^{2/3} / n^{2/3})$; in dimension $d \ge 2$ (with $B \ge 2$), there exists a distribution $D$ on $\{x \in \mathbb{R}^d : \|x\|_2 \le 1\} \times \{-1, +1\}$ forcing expected excess risk $\Omega(\sqrt{B / n})$.
2. **Improper fast rate (Mourtada–Gaïffas Corollary 14).** By contrast, the improper Ridge-regularized Sample Minmax Predictor (SMP) $\tilde{f}_{\lambda, n}$ with $\lambda = 2 R^2 / (n + 1)$ (which outputs conditional probability predictions outside the parametric logistic family) satisfies, for every $B > 0$ and $n \ge 1$,

$$
\mathbb{E}\bigl[R(\tilde{f}_{\lambda, n})\bigr] - \inf_{\|\theta\|_2 \le B} R(f_\theta) \le \frac{e \cdot d + B^2 R^2}{n}.
$$

## Depends on

- [Proper and improper PAC learners and sample complexity](proper-and-improper-pac-sample-complexity.md)
- [Expected risk](../../../../generalization-bounds-and-concentration/risk.md)

## Proof depends on

- [Proper and improper PAC learners and sample complexity](proper-and-improper-pac-sample-complexity.md)

## Sources

- E. Hazan, T. Koren, and K. Y. Levy, *Logistic regression: tight bounds for stochastic and online optimization*, Proceedings of the 27th Conference on Learning Theory (COLT 2014), PMLR 35, 197–209, Theorem 2 and Theorem 4. <https://proceedings.mlr.press/v35/hazan14a.html> The case $d = 1$ is stated for $B \ge 1$, the range of the radius in Figure 2 and in Lemma 3; Theorem 2 prints no bound on $B$.
- J. Mourtada and S. Gaïffas, *An improper estimator with optimal excess risk in misspecified density estimation and logistic regression*, Journal of Machine Learning Research 23(31) (2022), 1–49, Corollary 14, Equation (49). <https://jmlr.org/papers/v23/20-782.html>
