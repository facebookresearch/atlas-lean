# Stability and oracle inequality of RLM for smooth nonnegative losses

Let $E$ be a real Hilbert space, $K \subseteq E$ convex, $\ell : E \times Z \to \mathbb{R}$ a loss and $D$ a probability distribution on $Z$. For an integer $m \ge 1$, let $A$ be a regularized loss minimization (RLM) rule: on every $S \in Z^m$, $A(S)$ minimizes $L_S(w) + r\|w\|^2$ over $w \in K$, where $L_S$ is the empirical risk and $r > 0$. Draw $S$ independently from $D$ in each coordinate. Independently draw $i$ uniformly from $\{1,\ldots,m\}$ and $z' \sim D$, and write $S^{(i)}$ for $S$ with its $i$-th example replaced by $z'$. Write $L_D$ for the expected risk. Assume that the training-point losses $\ell(A(S), z_i)$ and $\ell(A(S^{(i)}), z_i)$ and the fresh-point losses $\ell(A(S), z')$ and $\ell(A(S^{(i)}), z')$ are integrable random variables.

Let every loss be convex on $K$, nonnegative on $E$ and differentiable on $E$, with gradient $\nabla_w \ell(\cdot, z) : E \to E$ that is $\beta$-Lipschitz, where $\beta \ge 0$. Suppose $r \ge 2\beta/m$. Then $\mathbb{E}\big[\ell(A(S^{(i)}), z_i) - \ell(A(S), z_i)\big] \le \frac{48\beta}{rm}\mathbb{E}_S[L_S(A(S))]$ (Shalev-Shwartz and Ben-David, Corollary 13.7), and for every $w \in K$ with integrable loss

$$
\mathbb{E}_S\big[L_D(A(S))\big] \le \Big(1 + \frac{48\beta}{rm}\Big)\mathbb{E}_S\big[L_S(A(S))\big] \le \Big(1 + \frac{48\beta}{rm}\Big)\big(L_D(w) + r\|w\|^2\big)
$$

(Corollary 13.10). If moreover $0 \in K$, $\ell(0, z) \le 1$ for all $z$, $\varepsilon \in (0,1)$, $B > 0$, $m \ge 150\beta B^2/\varepsilon^2$ and $r = \varepsilon/(3B^2)$, then $\mathbb{E}_S[L_D(A(S))] \le L_D(w) + \varepsilon$ for every $w \in K$ with $\|w\| \le B$ (Corollary 13.11). In a convex-smooth-bounded problem with $E = \mathbb{R}^d$, $K = H$, parameters $\beta,B$, $0 \in H$ and $\ell(0,z) \le 1$ for all $z$, this reads, for every distribution $D$ on $Z$ under which the integrability assumptions above hold and $\ell(w,\cdot)$ is integrable for every $w \in H$, and when the minimum is attained,

$$
\mathbb{E}_{S\sim D^m}[L_D(A(S))] \le \min_{w\in H} L_D(w) + \varepsilon.
$$

## Proof sketch

For nonnegative $\beta$-smooth losses, $\|\nabla \ell(w,z)\|^2 \le 2\beta\,\ell(w,z)$ (self-bounding). Combined with the growth inequality of the strongly convex regularized objective this yields $\ell(A(S^{(i)}), z_i) - \ell(A(S), z_i) \le \frac{24\beta}{rm}(\ell(A(S), z_i) + \ell(A(S^{(i)}), z'))$ when $\beta \le rm/2$, and taking expectations, both terms average to the expected empirical risk (Section 13.3.2). The expected generalization gap equals the replace-one gap, and the expected empirical risk is at most $L_D(w) + r\|w\|^2$ (Section 13.4).

## Depends on

- [Convex-smooth-bounded learning problems](../../pac-learning/learnability-of-convex-problems/convex-smooth-bounded-learning.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Uniform distribution on a finite set](../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset.md)

## Proof depends on

- [Uniform stability of RLM with a strongly convex regularizer](strongly-convex-rlm-uniform-stability.md)
- [Descent lemma](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md)
- [Gradient norm bound for smooth lower-bounded functions](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-norm-gradient-sq-le.md)
- [Expected generalization gap as a replace-one difference](../../algorithmic-stability/integral-risk-sub-empirical-risk-eq.md)
- [The empirical risk is an unbiased estimate of the population risk](../../generalization-bounds-and-concentration/pac-bayes-bounds/integral-empirical-risk-pi.md)

## Related topics

- [Stability of regularized loss minimization](../../generalization-bounds-and-concentration/stability-of-regularized-loss-minimization.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 ([authors' copy](https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf)), equations (12.5) and (12.6) for smooth losses, equation (13.2) for the rule, Theorem 13.2 and §13.3.2, Corollary 13.7 for stability, and §13.4, equation (13.16) and Corollaries 13.10 and 13.11 (p. 180) for the Euclidean risk and sample bounds.
