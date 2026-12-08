# Conditional variance in a linear mixture MDP is not linear in the parameter

Let
$B > 1$. There are a feature map $\phi$ from a set $\mathcal{S}$ of two states and a single action
into $\mathbb{R}^2$, admissible (for every $V : \mathcal{S} \to [0, 1]$ and every pair $(s, a)$,
$\lVert \sum_{s'} \phi(s' \mid s, a) V(s') \rVert_2 \le 1$), and a function
$V : \mathcal{S} \to [0, 1]$ such that, for every horizon $H \in \mathbb{N}$, every stage $h$
and every pair $(s, a)$, no vector $w \in \mathbb{R}^2$ satisfies

$$
(P_h V^2)(s, a) - (P_h V)(s, a)^2 = \langle w, \theta_h \rangle
$$

for every inhomogeneous episodic Markov decision process on these states and this action with
horizon $H$, rewards in $[0, 1]$ and transition probabilities
$P_h(s' \mid s, a) = \langle \phi(s' \mid s, a), \theta_h \rangle$ for vectors
$\theta_h \in \mathbb{R}^2$ with $\lVert \theta_h \rVert_2 \le B$, one for each stage. Here
$(P_h f)(s, a)$ is the expectation of $f(s')$ for $s'$ distributed as $P_h(\cdot \mid s, a)$, and
$V^2$ is the function $s' \mapsto V(s')^2$.

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, *Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes*, COLT 2021, PMLR 134:4532–4576; arXiv:2012.08507v2, Eq. (5.4), which writes the variance as $\langle \phi_{V^2}(s, a), \theta_h \rangle - \langle \phi_V(s, a), \theta_h \rangle^2$ and estimates its two terms separately; the source does not state the example.
