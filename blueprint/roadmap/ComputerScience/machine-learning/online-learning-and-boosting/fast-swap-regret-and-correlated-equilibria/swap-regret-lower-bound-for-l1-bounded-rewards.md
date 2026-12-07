# Swap regret lower bound for l1-bounded rewards

This page asks how many rounds an online learner with $N$ actions needs before its expected distributional swap regret can be at most $\varepsilon$, when the adversary is oblivious and its reward vectors have $\ell_1$ norm at most $1$.

In online learning with $N$ actions, at each round $t = 1, \dots, T$ the learner chooses a distribution $p_t$ over the actions $[N] = \{1, \dots, N\}$ and an adversary chooses a loss vector $\ell_t \in [0,1]^N$. We write $p_t(a)$ and $\ell_t(a)$ for their entries at action $a$. The **(normalized, distributional) swap regret** is

$$
\mathrm{SwapReg}_T = \frac{1}{T}\max_{\phi : [N] \to [N]} \sum_{t=1}^T \sum_{a} p_t(a)\big(\ell_t(a) - \ell_t(\phi(a))\big),
$$

where the maximum runs over all swap functions $\phi$ from $[N]$ to $[N]$. The learner achieves **$\varepsilon$-swap regret** after $T$ rounds if $\mathbb{E}[\mathrm{SwapReg}_T] \le \varepsilon$ against every adaptive adversary, where $\mathbb{E}$ is the expectation over the random choices of the learner and the adversary. An adversary is **oblivious** if it draws all its vectors from a fixed distribution before the first round, independently of the learner's actions. For a reward vector $u \in [0,1]^N$, $\|u\|_1 = \sum_{a} u(a)$ is its $\ell_1$ norm, and $\mathbf{1}$ is the all-ones vector. Below, $c, c' > 0$ are absolute constants, $O(g)$ and $\Omega(g)$ mean at most and at least a positive constant times $g$, and $\tilde\Omega(g)$ means at least $g$ divided by a factor polylogarithmic in $N$ and $T$.

**Theorem.** For every $N$ and $\varepsilon \in (0,1)$ and every number of rounds $T \le c\cdot\min\Big\{ \exp\big(c'\varepsilon^{-1/6}\big),\; \frac{N}{\log^{12}(N)\,\varepsilon^2} \Big\}$, there is an oblivious adversary, drawing reward vectors $u$ from $\{u \in [0,1]^N : \|u\|_1 \le 1\}$ (equivalently losses $\ell = \mathbf{1} - u$, which have the same swap regret), forcing expected distributional swap regret at least $\varepsilon$; equivalently, swap regret $\tilde\Omega\big(\min(1, \sqrt{N/T})\big)$ is unavoidable in that range. Hence the number of rounds must be exponential in a power of $1/\varepsilon$, at least $\exp(\Omega(\varepsilon^{-1/6}))$ (unless it is nearly linear in $N$), qualitatively matching the $(\log(N)/\varepsilon^2)^{O(1/\varepsilon)}$ upper bounds.

## Proof sketch

The adversary uses a complete binary tree of depth $D$ with two actions $a_v, \dot a_v$ at every node and splits time into $2^D$ batches, one per leaf in depth-first order. During the batch of a leaf, only the actions on its root-to-leaf path are rewarded: an internal node at depth $d$ gives reward $d/(2D)$ to $a_v$ while the leaf lies to its left and, once the leaf lies to its right, to $a_v$ or $\dot a_v$ according to a fair coin drawn in advance, and the leaf rewards one of its two actions by a fresh fair coin each round. All coins are drawn before play, so the adversary is oblivious; every reward vector has the same $\ell_1$ norm, and rescaling makes it at most $1$. With $D = \log_2\min\{T, (N+2)/4\}$ and batches of size $T/2^D$, the analysis shows that every learner incurs expected swap regret $\tilde\Omega(\min\{1, \sqrt{N/T}\})$ on this distribution; the coins hide which action of each node will carry the reward later, and the swap function exploits the resulting misallocation separately at each depth.

## Depends on

- [Swap regret](../../../../GameTheory/noncooperative-games/no-regret-dynamics/external-and-swap-regret/swap-regret.md)

## Proof depends on

None.

## Sources

- Y. Dagan, C. Daskalakis, M. Fishelson, N. Golowich, "From External to Swap Regret 2.0: An Efficient Reduction for Large Action Spaces", STOC (2024), arXiv:2310.19786, Theorem 1.7 (restatement of Corollary 4.2).
