# Bellman closure of linear Q-functions forces linear transitions

Let $\mathcal{S}$ be a
finite set of states carrying a σ-algebra in which singletons are measurable, $\mathcal{A}$ a
finite set of actions and $H, d \in \mathbb{N}$. Fix an episodic Markov decision process with
horizon $H$ on $\mathcal{S}$ and $\mathcal{A}$, a stage $h \in \{0, \dots, H - 1\}$ of it (there
is none when $H = 0$), with its deterministic reward
$r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and its transition kernel $\mathbb{P}_h$, which
assigns to each pair $(x, a)$ a probability mass function $\mathbb{P}_h(\cdot \mid x, a)$ on
$\mathcal{S}$, and a feature map
$\phi : \mathcal{S} \times \mathcal{A} \to \mathbb{R}^d$. Let
$\mathcal{Q} = \{(x, a) \mapsto \phi(x, a)^{\mathsf T} w : w \in \mathbb{R}^d\}$. For a policy
$\pi : \mathcal{S} \to \mathcal{A}$ and $Q : \mathcal{S} \times \mathcal{A} \to \mathbb{R}$ let

$$
(\mathbb{T}^\pi_h Q)(x, a) = r_h(x, a)
  + \mathbb{E}_{x' \sim \mathbb{P}_h(\cdot \mid x, a)}\big[Q(x', \pi(x'))\big],
$$

where the expectation of a real function under a probability mass function is its integral
against the associated probability measure; on the finite set $\mathcal{S}$ it is
$\sum_{x' \in \mathcal{S}} \mathbb{P}_h(x' \mid x, a) \, Q(x', \pi(x'))$. Assume that for every
$x \in \mathcal{S}$ there are actions $a, \bar a$ with $\phi(x, a) \ne \phi(x, \bar a)$. If
$\mathbb{T}^\pi_h \mathcal{Q} \subseteq \mathcal{Q}$ for every policy $\pi$, then there are vectors
$\mu_h(x') \in \mathbb{R}^d$, $x' \in \mathcal{S}$, with

$$
\mathbb{P}_h(x' \mid x, a) = \langle \phi(x, a), \mu_h(x') \rangle
  \quad \text{for all } x, x' \in \mathcal{S},\ a \in \mathcal{A},
$$

each mass read as a real number: the transition kernel at stage $h$ factors through the features
as in a linear MDP. The conclusion is this factorization only; it makes no claim about the
normalization of $\mu_h$ or about the reward.

Two remarks, which this statement does not formalize: linear realizability of a single value
function does not give this factorization; and the hypothesis, which quantifies over all
policies, is a completeness condition on the whole linear class, much stronger than linear
realizability of the optimal action-value function $Q^\star$ alone. They are not credited to the
source below. For a process whose stages all have the same reward and the same kernel, parts 2
and 3 of `Cslib.Algorithms.Lean.MarkovDecision.bellman_closure_forces_linear_transitions` prove
both comparisons.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Proposition 5.1 with Eq. (8), proved in Appendix A (not read; unverified); Conference on Learning Theory (COLT 2020), PMLR 125 (not read; unverified); Mathematics of Operations Research 48(3) (2023), 1496–1521, doi:10.1287/moor.2022.1309 (not read; unverified).
