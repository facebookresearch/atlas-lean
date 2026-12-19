# Epoch-greedy regret with deterministic exploitation counts

Let $B$ be epoch-greedy with a nonempty policy class $H$. In each epoch $\ell\ge 1$ let the exploitation count be a fixed nonnegative integer $s_\ell$ satisfying

$$
s_\ell\,\mu_\ell(H,1)\le 1.
$$

For positive one-step cost this means $s_\ell\le\lfloor 1/\mu_\ell(H,1)\rfloor$; at zero cost the product condition holds for every such count. For each positive integer horizon $T$ let

$$
L_T=\min\left\{L\ge 1:L\text{ is an integer and } L+\sum_{\ell=1}^L s_\ell\ge T\right\}.
$$

Then $\Delta R(B,H,T)\le 2L_T$.

## Depends on

- [Expected regret in contextual bandits with side information](expected-regret-with-side-information.md)
- [The epoch-greedy algorithm](epoch-greedy-algorithm.md)
- [Exploitation cost of an epoch](epoch-greedy-exploitation-cost.md)

## Proof depends on

- [Epoch-greedy regret with sample-dependent exploitation counts](epoch-greedy-regret-by-epochs.md)

## Sources

- J. Langford and T. Zhang, [*The Epoch-Greedy Algorithm for Multi-armed Bandits with Side Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/4b04a686b0ad13dce35fa99fa4161c65-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), Corollary 3.1 and Theorem 3.1, PDF p. 5.
