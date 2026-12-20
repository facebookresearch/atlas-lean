# State-action distribution of a policy in an episodic MDP

Consider an episodic Markov
decision process with a measurable state space $S$, a measurable action space $A$, transition
kernels $T_h$ from $S \times A$ to $S$ for the stages $h = 0, \dots, H - 1$, a fixed starting state
$x_0$ and a single available action $a_0$ at time $0$, and let $\pi$ be a policy, a kernel from $S$
to $A$ that gives the law $\pi(\cdot \mid x)$ of the action in each state $x$. The state-action
distribution $d^\pi_h$ of $\pi$ at stage $h \in \mathbb{N}$ is the measure on $S \times A$ defined
by $d^\pi_0 = \delta_{(x_0, a_0)}$ and, for $h < H$,

$$
d^\pi_{h+1} = \Big( \int T_h(\cdot \mid x, a) \, d^\pi_h(x, a) \Big) \otimes \pi ,
$$

the composition-product with $\pi$ of the measure $\int T_h(\cdot \mid x, a) \, d^\pi_h(x, a)$ on
$S$; it is $0$ for $h > H$. Mathlib's composition-product of a measure and a kernel is $0$ unless
both are s-finite, so the definition is meant for Markov kernels. When the $T_h$ and $\pi$ are
Markov kernels, executing $\pi$ generates $x_{h+1} \sim T_h(\cdot \mid x_h, a_h)$ and
$a_{h+1} \sim \pi(\cdot \mid x_{h+1})$, and $d^\pi_h$ is the law of $(x_h, a_h)$. For $H \ge 1$,
$d^\pi_H$ also draws an action in the last state $x_H$; for $H = 0$ the only pair is the initial
$(x_0, a_0)$.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Section 2: trajectories $(x_0, a_0, x_1, \dots, x_H)$ from a fixed starting state with a single action at time $0$ and $x_{h+1} \sim T_h(\cdot \mid x_h, a_h)$, policies $\pi : \mathcal{X} \to \Delta(\mathcal{A})$, and the expectations $\mathbb{E}[\cdot \mid \pi, \mathcal{M}]$ over the states and actions observed when $\pi$ is executed.
