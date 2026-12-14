# Bellman closure of linear Q-functions forces linear transitions

If the class of [linear action-value functions](../linear-qclass.md) is mapped into itself by the Bellman operator of every policy, and each state has two actions with different features, then on a finite state space the transition kernel is linear in the features. Linear realizability of the optimal action values alone does not give this, while the closure hypothesis implies it.

**Statement.** Let $\mathcal{S}$ be a finite set of states (with a σ-algebra in which singletons are measurable), $\mathcal{A}$ a set of actions and $d \in \mathbb{N}$, and fix, as at one step of an episodic MDP, a reward $r : \mathcal{S}\times\mathcal{A} \to \mathbb{R}$, a transition kernel $\mathbb{P}$ assigning to each pair $(x, a)$ a probability mass function $\mathbb{P}(\cdot \mid x, a)$ on $\mathcal{S}$, and a feature map $\phi : \mathcal{S} \times \mathcal{A} \to \mathbb{R}^d$. Let $\mathcal{Q} = \{ (x,a) \mapsto \phi(x,a)^{\mathsf T} w : w \in \mathbb{R}^d \}$. For a policy $\pi : \mathcal{S} \to \mathcal{A}$ and $Q : \mathcal{S} \times \mathcal{A} \to \mathbb{R}$ let

$$
(\mathbb{T}^\pi Q)(x,a) = r(x,a) + \mathbb{E}_{x' \sim \mathbb{P}(\cdot \mid x,a)}\big[Q(x', \pi(x'))\big].
$$

When $\mathcal{A}$ is finite and nonempty, let $V_k$ be the finite-horizon optimal value with $k$ steps remaining ($k$ steps of undiscounted value iteration from the zero terminal value) and $Q_k(x, a) = r(x, a) + \sum_{x'} \mathbb{P}(x' \mid x, a) V_k(x')$, the optimal action values with $k + 1$ steps remaining.

1. Assume that for every $x \in \mathcal{S}$ there are actions $a, \bar a$ with $\phi(x,a) \ne \phi(x,\bar a)$. If $\mathbb{T}^\pi \mathcal{Q} \subseteq \mathcal{Q}$ for every policy $\pi$, then there are vectors $\mu(x') \in \mathbb{R}^d$, $x' \in \mathcal{S}$, with

    $$
    \mathbb{P}(x' \mid x, a) = \langle \phi(x,a), \mu(x') \rangle \quad \text{for all } x, x' \in \mathcal{S},\ a \in \mathcal{A},
    $$

    that is, the transition kernel factors through the features as in a [linear MDP](linear-mdp.md). The conclusion is this factorization only; it makes no claim about the normalization of $\mu$ or the reward.
2. Linear realizability of the optimal action values alone does not give this: on one state and two actions there are a reward with values in $[0, 1]$, a transition kernel and a feature map into $\mathbb{R}^1$ such that the two actions have different features and $Q_k \in \mathcal{Q}$ for every $k$, and yet the kernel does not factor through the features, nor is $\mathcal{Q}$ closed under $\mathbb{T}^\pi$ for every policy $\pi$.
3. The closure hypothesis gives linear realizability of the optimal action values: if $\mathcal{A}$ is finite and nonempty and $\mathbb{T}^\pi \mathcal{Q} \subseteq \mathcal{Q}$ for every policy $\pi$, then $Q_k \in \mathcal{Q}$ for every $k \in \mathbb{N}$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", Conference on Learning Theory (COLT 2020), PMLR 125; journal version Mathematics of Operations Research 48(3):1496–1521, 2023, doi:10.1287/moor.2022.1309. Numbers from arXiv:1907.05388v2: Proposition 5.1 with Eq. (8), proved in Appendix A, for part 1, with finitely many actions and rewards in $[0, 1]$; the source gives neither part 2 nor part 3. <https://arxiv.org/abs/1907.05388v2>
