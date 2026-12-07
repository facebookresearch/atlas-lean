# Equal input model information trade-off

This page asks how much the leaf states of one discrete character, evolving on a fixed rooted tree under the equal input model, tell about the root state and about the equilibrium frequencies, viewed as functions of the expected global transition rate.

**Setting.** Let $T$ be a rooted phylogenetic tree with $n$ leaves and positive edge lengths (times). A single discrete character with states $\{1, \dots, k\}$ evolves along $T$ under the **equal input model**: from any state the process jumps to state $j$ at rate $\lambda\pi_j$, where $\pi$ is the equilibrium distribution; equivalently, *resampling events* occur at rate $\lambda$ along every edge, and at each event the state is redrawn from $\pi$ independently of its current value. The root state $\rho$ is drawn from $\pi$; $X$ denotes the leaf states. Given $\pi$, the global rate of actual state changes is $\lambda\big(1 - \sum_i \pi_i^2\big)$; treating $\pi$ as random, let $r = \lambda\,\mathbb{E}\big[1 - \sum_i\pi_i^2\big]$ be the expected global transition rate, proportional to $\lambda$, so that $r$ varies with $\lambda$ while the distribution of $\pi$ stays fixed. For random variables $A$, $B$ and $C$, $I(A; B)$ denotes the mutual information of $A$ and $B$, and $I(A; B \mid C)$ their mutual information conditional on $C$, averaged over $C$. Write $I_\rho(r) = I(\rho; X \mid \pi)$ for the information that the leaf data carry about the root state when the equilibrium frequencies are given (for a fixed, known $\pi$ this is just $I(\rho; X)$), and $I_\pi(r) = I(\pi; X)$ for the information that the leaf data carry about the equilibrium frequencies.

The *leaf record* is the following unobservable quantity. For each leaf, go up its path toward the root and take the first resampling event met, or the root if there is none. Leaves that meet the same point form one class, and each class carries the state drawn at that point (the root state $\rho$ for the class that meets the root). The leaf record is this partition of the leaves together with the one state of each class; it has at most $n$ state draws, and every leaf state equals the state of its class. Let $J(r)$ be the mutual information between $\pi$ and the leaf record.

**Theorem.** For every tree and every number of leaves:
1. $I_\rho(r)$ is monotone decreasing in $r$, with $I_\rho(r) \to 0$ as $r \to \infty$;
2. $I_\pi(r)$ is bounded above by a monotone increasing function $J(r)$ that agrees with $I_\pi$ at $r = 0$ and in the limit $r \to \infty$, where it equals the information about $\pi$ in $n$ independent draws from $\pi$ (a tree with infinitely long edges).

Hence, for a fixed tree, the rates most favourable for reconstructing the root are least favourable for learning the process, and conversely, which generally limits the accuracy of estimating both at once; this is a trade-off, not an impossibility (compare [Joint root and rate estimability by tree shape](joint-root-and-rate-estimability-by-tree-shape.md)).

## Depends on

None.

## Proof depends on

None.

## Expansion

Both parts of the theorem use the data-processing inequality: if $U \to V \to W$ is a Markov chain then $I(U; W) \le I(U; V)$. For the root, letting edge rates vary individually, raising the rate on one edge is equivalent (by coupling) to inserting extra resampling, which garbles the signal passing through that edge, so for each fixed $\pi$ the information $I(\rho; X)$ cannot increase, and hence $I(\rho; X \mid \pi)$ cannot increase. For $\pi$, the leaf states are a function of the leaf record, so its information $J(r)$ about $\pi$ dominates $I(\pi; X)$. The partition does not depend on $\pi$, and with more resampling events the partition has more classes, so the record contains more independent draws from $\pi$ (at most $n$), and this bound $J(r)$ increases with $r$. At $r = 0$ there is one class and every leaf shows $\rho$; as $r \to \infty$ every leaf becomes its own class and the leaf states are $n$ independent draws from $\pi$.

## Sources

- O. Gascuel and M. Steel, "A Darwinian uncertainty principle", Systematic Biology 69 (2020), 521–529, Theorem 1 (Appendix, Statement and Sketch Proof of Theorem 1), <https://doi.org/10.1093/sysbio/syz054>, PMCID: PMC7188465.
