# Non-explosivity of complex-balanced networks: further results

Let $E$ be a countable state space, with measurable singletons, and $q(x, y) \ge 0$ ($x, y \in E$) transition rates satisfying Condition 1: for every $x$ the rates $q(x, y)$, $y \ne x$, are summable, with total exit rate $q(x) = \sum_{y \ne x} q(x, y)$, and the entrance rates $q(y, x)$, $y \in E$, into every state $x$ are bounded. Let $\pi$ be a probability distribution on $E$ that is a constant solution of the Kolmogorov forward equation, $\sum_{y \ne x} \pi(y)\, q(y, x) = \pi(x)\, q(x)$ for every $x$, the series converging, and suppose that

$$\sum_{x \in E} \pi(x)\, q(x) < \infty.$$

Run the jump–hold chain with jump probabilities $q(x, y)/q(x)$ for $y \ne x$ and holding rate $q(x)$, a state with $q(x) = 0$ staying put with holding rate $1$. Then from every initial state $x_0$ with $\pi(x_0) \ne 0$ the chain is non-explosive: almost surely its jump times tend to infinity.

## Remarks

Anderson, Cappelletti, Koyama and Kurtz (Theorem 2) state the criterion for a process on a countable state space $E \subset \mathbb{Z}^d$ with rates satisfying their Condition 1: it is non-explosive whenever the support of the initial distribution is contained in the support of $\pi$. Starting from a single state of that support is the case of a point mass, and the fictitious self-loop at an absorbing state only adds clock epochs that diverge almost surely.

Their Remark 1 states that the summability condition holds if and only if the embedded discrete-time chain is positive recurrent, and shows that summability makes the normalized $\pi(x)q(x)$ a stationary law of the embedded chain. The converse needs the support of $\pi$ to be a single irreducible class of nonabsorbing states ($q(x) > 0$): then $\pi(x)q(x)$ is an invariant measure of an irreducible recurrent chain, hence a multiple of its stationary law. When $\pi$ is a mixture over several classes, summability is a separate hypothesis: positive recurrence of the embedded chain on each class does not imply it. For example, disjoint two-state classes indexed by $n \ge 1$, with jump rate $n^2$ each way and $\pi$ giving mass proportional to $n^{-2}$ to class $n$, have embedded chains returning in two steps, yet $\sum_x\pi(x)q(x)$ diverges. For a stochastic reaction system the condition reads $\sum_x\pi(x)\sum_k\lambda_k(x) < \infty$ (their Corollary 1), and the product-form Poisson distribution of a complex-balanced system satisfies it, which gives the [non-explosivity of complex-balanced stochastic reaction networks](non-explosivity-of-complex-balanced-stochastic-reaction-networks.md) (their Theorem 3).

## Sources

- D. F. Anderson, D. Cappelletti, M. Koyama and T. G. Kurtz, Non-explosivity of stochastically modeled reaction networks that are complex balanced, Bull. Math. Biol. 80 (2018), 2561–2579. <https://doi.org/10.1007/s11538-018-0473-8>
