# Agnostic boosting

Kalai, Mansour and Verbin gave an agnostic boosting algorithm that converts weak agnostic learners into strong agnostic learners, and used it to learn parity functions agnostically under the uniform distribution in time two to the n over log n.

**Theorem (Kalai–Mansour–Verbin, 2008).** Let $\chi_S(x) = (-1)^{\sum_{i \in S}x_i}$ for $S \subseteq [n]$, and for a distribution $D$ on $\{0,1\}^n \times \{-1, 1\}$ with uniform marginal let $\mathrm{opt} = \min_S\Pr_D[\chi_S(x) \ne y]$. There is an algorithm that, given $n$, $0 < \varepsilon, \delta < 1$ and i.i.d. samples from any such $D$, outputs with probability at least $1 - \delta$ a hypothesis $h : \{0,1\}^n \to \{-1, 1\}$ with $\Pr_D[h(x) \ne y] \le \mathrm{opt} + \varepsilon$, in time $2^{O(n/\log n)}\cdot\mathrm{poly}(1/\varepsilon, \log(1/\delta))$. The algorithm is obtained by applying the agnostic booster of the source, which converts any weak agnostic learner (one achieving correlation with the labels at least a fixed fraction of the best correlation in the class under every reweighting of bounded density) into a strong agnostic learner, to the Blum–Kalai–Wasserman algorithm.

## Expansion

The booster maintains a real-valued combination $H_t = \sum_{s < t}\alpha_s h_s$ and, at each stage, relabels or reweights the examples according to the current margin $yH_t(x)$ through a potential function whose derivative gives the new example weights; the weights depend only on $x$ and on the current margin, and the booster accesses the original distribution only through rejection sampling with bounded acceptance probability, so the weak learner sees a distribution of bounded density relative to $D$. A potential argument shows that if the weak learner keeps returning hypotheses with correlation at least a constant fraction of the best possible, the potential drops until the error of $\mathrm{sign}(H_t)$ is within $\varepsilon$ of $\mathrm{opt}$. For parities, the Blum–Kalai–Wasserman algorithm finds, in time $2^{O(n/\log n)}$, a parity correlated with the labels whenever the best parity has nontrivial correlation, which is the needed weak learner.

Key unstated prerequisites needed before this node is ready for formalization:

- Weak agnostic learning, defined through correlation with the labels under reweighted distributions.
- Potential-based agnostic boosting with bounded-density reweighting implemented by rejection sampling.
- The Blum–Kalai–Wasserman algorithm for learning parity with noise.

## Depends on

- [Weak learnability implies PAC learnability via boosting](../../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)

## Proof depends on

- [Weak learnability implies PAC learnability via boosting](../../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)
- [The Blum–Kalai–Wasserman algorithm for learning parity with noise](../../../cryptographic-hardness-of-learning/bkw-algorithm-for-learning-parity-with-noise.md)

## Sources

- A. T. Kalai, Y. Mansour and E. Verbin, "On agnostic boosting and parity learning", Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC 2008), 629–638, [doi:10.1145/1374376.1374466](https://doi.org/10.1145/1374376.1374466) (agnostic boosting theorem and the $2^{O(n/\log n)}$ agnostic parity learner).
