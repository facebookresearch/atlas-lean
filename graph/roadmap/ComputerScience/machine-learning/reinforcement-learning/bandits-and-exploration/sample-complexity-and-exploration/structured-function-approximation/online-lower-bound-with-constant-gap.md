# Online lower bound for linearly realizable MDPs with a constant gap

In online episodic RL, linear realizability of $Q^\star$ together with a constant minimum suboptimality gap still allows instances where finding a $0.05$-optimal policy with probability above $0.1$ needs $2^{\Omega(\min\{d,H\})}$ samples. Gap assumptions that make generative-model planning easy do not rescue online learning.

**Setting.** An episodic MDP $(\mathcal{S}, \mathcal{A}, H, P, \{R_h\})$ with $|\mathcal{A}| = A$, a stationary transition kernel $P$, reward distributions $R_h$, and an initial distribution $\mu$. In the online setting the agent interacts only through episodes started from $s_1 \sim \mu$; there is no generative model. The agent receives a feature map $\phi : \mathcal{S}\times\mathcal{A} \to \mathbb{R}^d$. The assumptions are:

1. *Realizability*: for every $h \in [H]$ there is $\theta^\ast_h \in \mathbb{R}^d$ with $Q^\ast_h(s,a) = \phi(s,a)^{\mathsf T}\theta^\ast_h$ for all $(s,a)$, with the regularity $\lVert\theta^\ast_h\rVert_2 = O(1)$ and $\lVert\phi(s,a)\rVert_2 = O(1)$.
2. *Minimum gap*: with $\Delta_h(s,a) = V^\ast_h(s) - Q^\ast_h(s,a)$, $\min\{\Delta_h(s,a) : \Delta_h(s,a) > 0\} \ge \Delta_{\min}$.

**Theorem.** There are universal constants $c_0, c_1 > 0$ such that for every online RL algorithm that takes $\phi$ as input, there is an MDP with a feature map satisfying both assumptions with $\Delta_{\min} \ge c_0$ on which the algorithm needs $2^{c_1 \min\{d, H\}}$ samples to output a policy $\pi$ with

$$
\mathbb{E}_{s_1\sim\mu} V^\pi(s_1) \ge \mathbb{E}_{s_1\sim\mu} V^\ast(s_1) - 0.05
$$

with probability greater than $0.1$.

**Scope.** The hard family is a "leaking complete graph" on $m + 1$ states with $m = \lfloor \exp(\gamma^2 d/8) \rfloor$ actions, $\gamma = 1/6$, and features of dimension $d + 1$, a shift that only changes the constants in the exponent. It has a single $\theta^\ast = (1, v(a^\ast))$ for all stages and rewards that can be negative (for example $-1$ at the terminal state for every action other than action $1$). Exponentially many actions are needed in this construction. The assumption constrains $Q^\ast$ only, not the transition model. The source contrasts this with the generative-model setting, where realizability plus a gap admits polynomial sample complexity.

## Depends on

- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on


- [Johnson–Lindenstrauss lemma](../../../../../../Geometry/metric-geometry/metric-embeddings/johnson-lindenstrauss.md)
- [Leaking complete graph MDP](leaking-complete-graph-mdp.md)
- [Linear realizability in the leaking complete graph](leaking-graph-linear-realizability.md)

## Expansion

The [construction](leaking-complete-graph-mdp.md) specifies the shared features, rewards, and transitions, including the exceptions that choosing the hidden action or the action naming the current state sends the process to the absorbing state. The [realizability lemma](leaking-graph-linear-realizability.md) gives the optimal action-value formula at every stage.

The vector-existence step is separate: obtain $m$ Euclidean unit vectors in $\mathbb R^d$ whose pairwise absolute inner products are at most $\gamma$. Lemma 1 gives the range $m\le\exp(\gamma^2d/8)$ used in the source. For the exponential lower bound, a smaller positive absolute constant in the exponent also suffices: apply Johnson–Lindenstrauss to the standard basis and the origin, then use polarization and normalize. The construction and realizability lemma accept the resulting smaller $m$ in the same dimension $d$.

The constant-gap bound (Lemma 3) remains a separate result. Its statement uses the constructed family; its proof uses the action-value formula from Lemma 2. Verify the lower bound of $1/24$ on every positive gap at states indexed by actions other than $a^\star$ and at the state indexed by $a^\star$, and account for the gap of $1$ for actions other than action $1$ at the absorbing state.

The information argument in Section 4.2, Lemma 4, and Appendix B also remains separate. Compare adaptive histories with a reference process independent of $a^\star$ up to the first selection of $a^\star$ at a nonterminal state or the first visit to a nonterminal state at stage $H$. The reference process must preserve the absorbing-state rewards. Bound the hidden-action event by counting actions in the reference process, and bound the stage-$H$ event using the $H-1$ transitions needed to reach that stage, each with nonterminal continuation probability at most $3\gamma$. Finally, justify why an output policy within $0.05$ of optimality gives a constant probability of choosing the hidden action when executed, and use the information bound to obtain the exponential episode and sample lower bounds. The $1/24$ minimum gap alone does not justify the policy-to-action conversion at tolerance $0.05$.

## Sources


- Y. Wang, R. Wang and S. M. Kakade, "An Exponential Lower Bound for Linearly Realizable MDP with Constant Suboptimality Gap", Advances in Neural Information Processing Systems 34 (NeurIPS 2021). Numbers from arXiv:2103.12690v2: Section 3 (setting), Assumptions 1 and 2, Theorem 1, Section 4.1 (construction, Lemma 1, Lemma 2). <https://arxiv.org/abs/2103.12690v2>
- Yuanhao Wang, Ruosong Wang, and Sham M. Kakade, "An Exponential Lower Bound for Linearly-Realizable MDPs with Constant Suboptimality Gap", Advances in Neural Information Processing Systems 34 (NeurIPS 2021), arXiv:2103.12690v2, Section 4.1, Lemma 3, p. 7.

