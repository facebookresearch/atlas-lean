# Data collected by a fixed behavior policy are compliant with an episodic MDP

Let $M$ be an
episodic Markov decision process with a finite set of states $S$, a finite set of actions $A$ and
horizon $H$, with rewards $r_h(x, a) \in [0, 1]$ and transition probabilities
$P_h(x' \mid x, a)$, every set of states and every set of actions being measurable. Let $\rho$ be
a probability distribution on $S$, let $\mu = (\mu_h)_{h=1}^{H}$ be a stochastic Markov policy,
the behavior policy, and let $K \in \mathbb{N}$. Collect $K$ independent trajectories, each from
a first state $x_1 \sim \rho$ by taking $a_h \sim \mu_h(\cdot \mid x_h)$ and observing
$x_{h+1} \sim P_h(\cdot \mid x_h, a_h)$ at the steps $h = 1, \ldots, H$: their law gives the
states $x^\tau_h$ and actions $a^\tau_h$ of the trajectories $\tau = 1, \ldots, K$ the probability

$$\prod_{\tau=1}^{K} \rho(x^\tau_1) \prod_{h=1}^{H} \mu_h(a^\tau_h \mid x^\tau_h)\,
P_h(x^\tau_{h+1} \mid x^\tau_h, a^\tau_h).$$

Then the dataset of these trajectories, with the rewards $r^\tau_h = r_h(x^\tau_h, a^\tau_h)$, is
compliant with $M$ (`IsCompliant`). Trajectories and steps are numbered from $0$: `(ω τ).1 h` is
the state $x^{\tau+1}_{h+1}$ of the outcome `ω` and `(ω τ).2 h` its action $a^{\tau+1}_{h+1}$.

## Sources

- Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR 139:5084–5096; arXiv:2012.15085v3, Section 2.2, which notes after Assumption 2.2, without a proof, that the assumption holds if the experimenter follows a fixed behavior policy.
