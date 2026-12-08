# Linear combinations of base models need not keep the total reward in the unit interval

There are two base models on the four states $\mathcal{S} = \{0, 1, 2, 3\}$, one action and
horizon $H = 3$, with the initial distribution $P_1 = \delta_0$, deterministic transitions
$P^k(\cdot \mid s, a) = \delta_{n_k(s)}$ and deterministic rewards
$R^k(\cdot \mid s, a) = \delta_{r(s)}$ shared by the two models, each an episodic MDP whose total
reward lies in $[0, 1]$ almost surely under every policy, such that for $d = 1$, the feature map
$\phi \equiv 1$ and the parameter $W = (1/2, 1/2)^{\mathsf{T}} \in \mathcal{W}_0$ the transition and
reward laws of the linearly combined model $M(W)$ are probability measures but $M(W)$ is not such
an MDP: its total reward does not lie in $[0, 1]$ almost surely. So the bound on the total reward
of the base models does not carry over to the models $M(W)$.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1, Section 2, which assumes the bound in all MDPs of interest; the source does not state the example.
