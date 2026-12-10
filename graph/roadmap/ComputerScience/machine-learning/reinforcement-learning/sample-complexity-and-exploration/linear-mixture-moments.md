# One-step moments in a linear mixture MDP

Let $\mathcal{S}$ be a countable set of states
carrying a σ-algebra in which singletons are measurable, $\mathcal{A}$ a finite set of actions and
$H, d \in \mathbb{N}$. Let $M$ be an inhomogeneous episodic Markov decision process on
$\mathcal{S}$ and $\mathcal{A}$ with horizon $H$, rewards in $[0, 1]$ and transition
probabilities $P_h(s' \mid s, a)$, let $\phi$ be an admissible feature map into $\mathbb{R}^d$
(for every $V : \mathcal{S} \to [0, 1]$ and every pair $(s, a)$ the family
$(V(s')\,\phi(s' \mid s, a))_{s'}$ is summable and its sum
$\phi_V(s, a) = \sum_{s'} \phi(s' \mid s, a) V(s')$ has $\lVert \phi_V(s, a) \rVert_2 \le 1$),
and let $\theta_h \in \mathbb{R}^d$, one for each stage $h$, satisfy
$P_h(s' \mid s, a) = \langle \phi(s' \mid s, a), \theta_h \rangle$ for all $s, s', a$ and $h$.
For a bounded $V : \mathcal{S} \to \mathbb{R}$ write
$(P_h V)(s, a) = \mathbb{E}_{s' \sim P_h(\cdot \mid s, a)}[V(s')]$ for its expectation under the
probability mass function $P_h(\cdot \mid s, a)$,
$\phi_V(s, a) = \sum_{s'} \phi(s' \mid s, a) V(s')$, and $V^2$ for the function
$s' \mapsto V(s')^2$. Then for every bounded $V : \mathcal{S} \to \mathbb{R}$, in particular every
$V : \mathcal{S} \to [0, 1]$, every stage $h$ and every pair $(s, a)$:

1. the families $(P_h(s' \mid s, a) V(s'))_{s'}$ and $(V(s')\,\phi(s' \mid s, a))_{s'}$ are
summable, and
$(P_h V)(s, a) = \sum_{s'} P_h(s' \mid s, a) V(s') = \langle \phi_V(s, a), \theta_h \rangle$;
2. $(P_h V^2)(s, a) = \langle \phi_{V^2}(s, a), \theta_h \rangle$;
3. the conditional variance is
$(P_h V^2)(s, a) - (P_h V)(s, a)^2 = \langle \phi_{V^2}(s, a), \theta_h \rangle -
\langle \phi_V(s, a), \theta_h \rangle^2$.

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, *Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes*, COLT 2021, PMLR 134:4532–4576; arXiv:2012.08507v2, Sections 4.1 and 5.1 for part 1 and Eq. (5.4) for parts 2 and 3, each stated there for the value functions $V_{k, h+1}$ of its algorithm, which take values in $[0, H]$.
