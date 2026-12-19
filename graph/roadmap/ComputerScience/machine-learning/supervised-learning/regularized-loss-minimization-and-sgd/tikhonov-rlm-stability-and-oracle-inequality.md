# Stability and oracle inequality of Tikhonov-regularized loss minimization

Let $E$ be a real inner product space, $K \subseteq E$ convex, $\ell : E \times Z \to \mathbb{R}$ a loss and $D$ a probability distribution on $Z$. For an integer $m \ge 1$, let $A$ be a regularized loss minimization (RLM) rule: on each sample $S \in Z^m$, $A(S)$ minimizes $L_S(w) + r\|w\|^2$ over $w \in K$, where $L_S$ is the empirical risk and $r > 0$. Write $L_D$ for the expected risk, take $S$ to consist of independent draws from $D$, and let $S^{(i)}$ denote the sample with coordinate $i$ replaced by a fresh independent draw $z'$ from $D$. Assume that the training-point losses $\ell(A(S), z_i)$ and $\ell(A(S^{(i)}), z_i)$ and the fresh-point losses $\ell(A(S), z')$ and $\ell(A(S^{(i)}), z')$ are integrable random variables for each $i$.

Let every loss be convex and $\rho$-Lipschitz on $K$, with $\rho \ge 0$. Then $A$ is on-average replace-one stable with rate $2\rho^2/(rm)$ (Shalev-Shwartz and Ben-David, Corollary 13.6), and for every $w \in K$ with integrable loss,

$$
\mathbb{E}_{S \sim D^m}\big[L_D(A(S))\big] \le L_D(w) + r\|w\|^2 + \frac{2\rho^2}{rm}
$$

(Corollary 13.8). If $\rho > 0$, $B > 0$ and $r = \sqrt{2\rho^2/(B^2 m)}$, then $\mathbb{E}_S[L_D(A(S))] \le L_D(w) + \rho B\sqrt{8/m}$ for every $w \in K$ with $\|w\| \le B$ (Corollary 13.9).

In particular, in a convex-Lipschitz-bounded problem with $K = H \subseteq \mathbb{R}^d$ and parameters $\rho,B > 0$, take $r = \sqrt{2\rho^2/(B^2m)}$. For every distribution $D$ on $Z$ under which the integrability assumptions above hold and $\ell(w,\cdot)$ is integrable for every $w \in H$, and every $\varepsilon > 0$, the sample size condition is

$$
m \ge \frac{8\rho^2 B^2}{\varepsilon^2}
\quad\Longrightarrow\quad
\mathbb{E}_{S\sim D^m}[L_D(A(S))] \le \min_{w\in H} L_D(w) + \varepsilon.
$$

Here the minimum notation presumes attainment; the comparator bound above applies to each $w \in H$ with integrable loss without requiring a minimizer of the population risk.

## Proof sketch

Strong convexity of the regularized objective gives $\|A(S^{(i)}) - A(S)\| \le 2\rho/(rm)$, hence $\ell(A(S^{(i)}), z_i) - \ell(A(S), z_i) \le \rho\|A(S^{(i)}) - A(S)\| \le 2\rho^2/(rm)$ (Section 13.3.1). The expected generalization gap equals the replace-one gap, and the expected empirical risk of $A(S)$ is at most $L_D(w) + r\|w\|^2$ since $A(S)$ minimizes the regularized objective (Section 13.4). Optimize $r$ for the last statement.

## Depends on

- [Convex-Lipschitz-bounded learning problems](../../pac-learning/learnability-of-convex-problems/convex-lipschitz-bounded-learning.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)
- [On-average replace-one stability](../../generalization-bounds-and-concentration/algorithmic-stability/on-average-replace-one-stability.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Uniform stability of RLM with a strongly convex regularizer](strongly-convex-rlm-uniform-stability.md)
- [Expected generalization gap as a replace-one difference](../../algorithmic-stability/integral-risk-sub-empirical-risk-eq.md)
- [The empirical risk is an unbiased estimate of the population risk](../../generalization-bounds-and-concentration/pac-bayes-bounds/integral-empirical-risk-pi.md)

## Related topics

- [Stability of regularized loss minimization](../../generalization-bounds-and-concentration/stability-of-regularized-loss-minimization.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 ([authors' copy](https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf)), equation (13.2) for the rule, Theorem 13.2 and §13.3.1, Corollary 13.6 for stability, and §13.4, equation (13.16) and Corollaries 13.8 and 13.9 (p. 179) for the Euclidean risk and sample bounds.
- O. Bousquet and A. Elisseeff, [*Stability and Generalization*](https://www.jmlr.org/papers/volume2/bousquet02a/bousquet02a.pdf), Journal of Machine Learning Research 2 (2002), §5.2.2, Theorem 22 (pp. 514 to 515), for the related uniform stability result in a reproducing kernel Hilbert space.
