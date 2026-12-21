# Discrete distribution generating (DDG) tree

Let $\alpha$ be a countable set of outcomes, possibly empty, and let $\bot \notin \alpha$. A *discrete distribution generating tree* (DDG tree) over $\alpha$ is a map $T$ from finite binary strings to $\alpha \cup \{\bot\}$ that is absorbing: if $T(w) = a \in \alpha$ then $T(wu) = a$ for every binary string $u$. It is a possibly infinite binary tree whose leaves carry outcomes; $T(w) = \bot$ means that the walk along $w$ is still at an internal node.

## Running the tree

Run $T$ on independent coin flips $b_1 b_2 \dots$, each equal to $1$ with probability $\rho \in [0,1]$. For [fair bits](coin-stream-half.md) ($\rho = 1/2$), each flip is [uniform](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md) on $\{0,1\}$. Write $B_n = b_1 \cdots b_n$, with $B_0$ the empty string. The stopping time $\tau$ is the least integer $n \ge 0$ with $T(B_n) \ne \bot$, or $\infty$ if there is no such $n$. A leaf at the root gives $\tau = 0$.

When $\tau < \infty$ the output is $T(B_\tau)$. For each $a \in \alpha$, the *output law* gives the probability of stopping with $a$, without conditioning on termination. It is the [limit of the finite-depth probabilities](tendsto-prefix-mass.md):

$$q_T(a) = \Pr[\tau < \infty,\ \text{output} = a] = \lim_{n \to \infty} \Pr[T(B_n) = a].$$

The tree *generates* a probability distribution $p$ on $\alpha$ if $q_T = p$.

Flip $n+1$ is read [exactly when](lt-stop-time-iff.md) $T(B_n) = \bot$, that is, when $\tau > n$. If this flip costs $w_n \ge 0$, the [expected cost](expected-cost-eq-lintegral.md) is $\sum_{n \ge 0} w_n \Pr[\tau > n] \in [0, \infty]$. With unit costs this is the [expected number of flips](expected-cost-one.md), $\mathbb{E}[\tau] = \sum_{n \ge 0} \Pr[\tau > n]$.

## Sources

- Donald E. Knuth and Andrew C. Yao, "The Complexity of Nonuniform Random Number Generation", in Algorithms and Complexity: New Directions and Recent Results, Academic Press, 1976.
- Thomas M. Cover and Joy A. Thomas, "Elements of Information Theory", 2nd ed., Wiley-Interscience, 2006.
