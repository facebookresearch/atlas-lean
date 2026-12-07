# Unnormalized swap regret lower bound

This page asks how large the total, unnormalized swap regret of an online learner with $N$ actions must be over $T$ rounds, as a function of both $N$ and $T$, when the adversary is oblivious.

In online learning with $N$ actions, at each round $t = 1, \dots, T$ the learner chooses a distribution $p_t$ over the actions $[N] = \{1, \dots, N\}$ and an adversary chooses a loss vector $\ell_t \in [0,1]^N$. We write $p_t(a)$ and $\ell_t(a)$ for their entries at action $a$. The **(unnormalized) swap regret** over $T$ rounds is

$$
\max_{\phi : [N] \to [N]} \sum_{t=1}^T \sum_{a} p_t(a)\big(\ell_t(a) - \ell_t(\phi(a))\big),
$$

where the maximum runs over all swap functions $\phi$ from $[N]$ to $[N]$. Its expectation is taken over the random choices of the learner and the adversary. An adversary is **oblivious** if it draws all its vectors from a fixed distribution before the first round, independently of the learner's actions. Below, $\Omega(g)$ means at least a positive constant times $g$, and $o(1)$ is a quantity that tends to $0$ as $N \to \infty$.

**Theorem.** There is an oblivious adversary such that every algorithm has expected (unnormalized) swap regret $\Omega\big(\min\{T/\log T,\; \sqrt{N^{1-o(1)}T}\}\big)$ over $T$ rounds.

## Depends on

- [Swap regret](../../../../GameTheory/noncooperative-games/no-regret-dynamics/external-and-swap-regret/swap-regret.md)

## Proof depends on

None.

## Sources

- B. Peng, A. Rubinstein, "Fast Swap Regret Minimization and Applications to Approximate Correlated Equilibria", STOC (2024), arXiv:2310.19647, Theorem 1.2.
