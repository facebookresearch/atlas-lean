# Smooth boosting and learning with malicious noise

Servedio's SmoothBoost never places much weight on any single example, boosts weak learners to error epsilon, and thanks to this smoothness tolerates malicious noise, yielding noise-tolerant learning of large-margin halfspaces.

**Theorem (Servedio, 2003).** Let $S$ be a sample of $m$ labeled examples and suppose a weak learner, on every distribution $D$ over $S$ with $D(i) \le \frac{1}{\varepsilon m}$ for all $i$, returns a hypothesis $h$ with real outputs in $[-1, 1]$ and advantage $\sum_i D(i)\,y_ih(x_i) \ge 2\gamma$, with $0 < \gamma < 1/2$. Then SmoothBoost, run for $T = O\bigl(\frac{1}{\varepsilon\gamma^2\sqrt{1 - \gamma}}\bigr)$ rounds, calls the weak learner only on distributions satisfying $D(i) \le \frac{1}{\varepsilon m}$ and outputs a combined hypothesis $H = \sum_t h_t$ such that $y_iH(x_i) \ge \theta T$ for all but an $\varepsilon$ fraction of the examples, for a margin parameter $\theta = \gamma/(2 + \gamma)$. Consequently, combined with the Perceptron as weak learner, origin-centered halfspaces with margin $\gamma$ (on points of norm at most $1$) can be learned to error $\varepsilon$ in polynomial time in the presence of malicious noise at rate $\eta = O(\varepsilon\gamma)$.

## Expansion

SmoothBoost assigns to example $i$ in round $t$ a weight $M_t(i) = 1$ if its current margin $N_t(i) = y_i\sum_{s<t}h_s(x_i) - \theta(t-1) < 0$ and $M_t(i) = (1 - \gamma)^{N_t(i)/2}$ otherwise, and normalizes to $D_t = M_t/\sum_iM_t(i)$. As long as more than $\varepsilon m$ examples have nonpositive margin, $\sum_i M_t(i) \ge \varepsilon m$, which gives the smoothness bound $D_t(i) \le 1/(\varepsilon m)$. A potential argument tracking $\sum_t\sum_iM_t(i)$ shows that after $T$ rounds fewer than $\varepsilon m$ examples have margin below $\theta T$. Smoothness implies that a malicious adversary controlling an $\eta$ fraction of the sample can change the advantage under any $D_t$ by at most $\eta/\varepsilon$, so the weak learner's advantage survives when $\eta = O(\varepsilon\gamma)$; the Perceptron provides the weak learner for large-margin halfspaces.

Key unstated prerequisites needed before this node is ready for formalization:

- Smooth boosting and the bound $D_t(i) \le 1/(\varepsilon m)$.
- The SmoothBoost potential argument and margin guarantee.
- Robustness of smooth distributions to malicious corruptions and the Perceptron weak learner.

## Depends on

- [Weak learnability implies PAC learnability via boosting](../../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)

## Proof depends on

- [Weak learnability implies PAC learnability via boosting](../../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)
- [The perceptron converges](../../../online-learning-and-boosting/perceptron/train-converges.md)

## Sources

- R. A. Servedio, "Smooth boosting and learning with malicious noise", Journal of Machine Learning Research 4 (2003), 633–648, [jmlr.org](https://jmlr.org/papers/v4/servedio03a.html) (main theorem on SmoothBoost and the malicious-noise application).
