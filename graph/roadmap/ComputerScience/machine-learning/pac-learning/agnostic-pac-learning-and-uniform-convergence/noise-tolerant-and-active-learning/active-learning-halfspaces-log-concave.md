# Active and passive learning of homogeneous halfspaces under log-concave distributions

Under isotropic log-concave marginals, homogeneous halfspaces are actively learnable with about $d\log(1/\varepsilon)$ labels and passively with $O((d + \log(1/\delta))/\varepsilon)$ examples by polynomial-time algorithms.

Let $C_d = \{x \mapsto \operatorname{sign}(\langle w, x\rangle)\}$ be homogeneous halfspaces on $\mathbb{R}^d$ with $d \ge 4$, and let labels be given by a target in $C_d$ (realizable case). In the active setting the learner has free access to unlabeled draws from the marginal $D$ and requests labels of chosen draws.

**Theorem (Balcan-Long).** (i) If $D$ is isotropic log-concave, there are constants $C_1, C_2, c$ such that for all $\varepsilon \in (0, 1/4)$ and $\delta \in (0,1)$, the margin-based Algorithm 1 run for $s = \lceil\log_2(1/(c\varepsilon))\rceil$ rounds, with band widths $b_k = C_1 2^{-k}$ and $m_k = C_2\big(d + \ln\frac{1 + s - k}{\delta}\big)$ labels in round $k$, outputs with probability at least $1 - \delta$ a halfspace of error at most $\varepsilon$, using $O\big((d + \log(1/\delta) + \log\log(1/\varepsilon))\log(1/\varepsilon)\big)$ labels in total. (ii) If $D$ is zero-mean log-concave, there is an absolute constant $C_3$ such that any algorithm outputting a homogeneous halfspace consistent with $m = C_3(d + \log(1/\delta))/\varepsilon$ labeled examples has error at most $\varepsilon$ with probability at least $1 - \delta$ (consistent halfspaces are found in polynomial time by linear programming), which is optimal up to constants.

## Expansion

The analysis rests on structural facts about isotropic log-concave distributions: the probability of disagreement between two homogeneous halfspaces is proportional to the angle between their normals, and the mass of a band of width $b$ around a hyperplane is proportional to $b$, while the region outside a band contributes little error. The active algorithm proceeds in rounds, shrinking the band and the angle by constant factors and querying labels only inside the band, so each round costs $O(d + \log(\cdot))$ labels and $O(\log(1/\varepsilon))$ rounds suffice; the passive bound uses the same localization to avoid the $\log(1/\varepsilon)$ factor of generic VC bounds. A good expansion adds pages for the log-concave angle and band lemmas and the margin-based localization procedure.

## Depends on

- [VC dimension of halfspaces](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vc-dimension-of-halfspaces.md)
- [Learners and agnostic PAC learnability](../learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Blumer-Ehrenfeucht-Haussler-Warmuth upper bound for consistent learners](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/realizable-vc-upper-bound-for-consistent-learners.md)
- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)

## Sources

- Maria-Florina Balcan, Philip M. Long, *Active and passive learning of linear separators under log-concave distributions*, Proceedings of the 26th Annual Conference on Learning Theory, PMLR 30 (2013), Theorem 5 (active, d >= 4) and Theorem 6 (passive, d >= 4). [https://proceedings.mlr.press/v30/Balcan13.html](https://proceedings.mlr.press/v30/Balcan13.html)
