# Suboptimality of pessimistic value iteration in linear MDPs

Let $\mathcal D$ contain $K$ trajectories compliant with the linear MDP of Jin, Yang and Wang, with measurable features. Fix an optimal policy $\pi^*$ and $0<\xi<1$. Run the linear ridge updates with $\lambda=1$ and $\beta=c\,dH\sqrt{\log(2dHK/\xi)}$ for a sufficiently large absolute constant $c$, using the natural logarithm.

Let $\mathcal E$ be the event that the penalty bounds the absolute backup error at every stage and every state and action pair. Assume it is measurable. It has data probability at least $1-\xi$, and on it every initial state $x\in S$ satisfies

$$
\mathrm{SubOpt}(\mathrm{Pess}(\mathcal D);x)
\le 2\beta\sum_{h=1}^H\mathbb E_{\pi^*}\!\left[
\|\phi(s_h,a_h)\|_{\Lambda_h^{-1}}\mid s_1=x\right].
$$

Here suboptimality is the expected total reward of $\pi^*$ minus that of the output policy, starting at $x$. In the expectation on the right, the data matrices $\Lambda_h$ are fixed and the states $s_h$ and actions $a_h$ follow $\pi^*$ in the true process. No uniform coverage of state and action pairs is required.

## Depends on

- [Linear MDP with an integral bound on the transition measures](linear-mdp-for-offline-learning.md)
- [Pessimistic value iteration](pessimistic-value-iteration.md)
- [Ridge updates for pessimistic value iteration in linear MDPs](linear-pevi-algorithm.md)

## Proof depends on

- [The elliptical penalty is an uncertainty quantifier](linear-pevi-uncertainty-quantifier.md)
- [Suboptimality bound for pessimistic value iteration](pessimistic-value-iteration-suboptimality.md)

## Sources

- Y. Jin, Z. Yang and Z. Wang, [*Is Pessimism Provably Efficient for Offline RL?*](https://proceedings.mlr.press/v139/jin21e/jin21e.pdf), ICML 2021, PMLR 139, §2.1, (2.6), Assumption 2.2, §4.2, Theorem 4.4(ii), (4.8) and the discussion following it; [supplement](https://proceedings.mlr.press/v139/jin21e/jin21e-supp.pdf), §C.2, proof of Theorem 4.4. See also [arXiv:2012.15085v3](https://arxiv.org/abs/2012.15085v3), §4.2, Theorem 4.4.
