# Trajectory law of a Markov policy in an episodic MDP

Let $M$ be an episodic Markov decision
process on a countable set of states $\mathcal{S}$ and a finite set of actions $\mathcal{A}$ with
horizon $H$, whose stages $h = 0, \dots, H - 1$ have transition probabilities
$P_h(\cdot \mid x, a)$, a probability mass function on $\mathcal{S}$ for each pair $(x, a)$. Let
$\pi = (\pi_0, \dots, \pi_{H-1})$ be a deterministic Markov policy, with
$\pi_h : \mathcal{S} \to \mathcal{A}$, and let $h, k \in \mathbb{N}$ with $h + k = H$. Started in
state $x$ at stage $h$, the policy generates the states $x_h = x$ and
$x_{h'+1} \sim P_{h'}(\cdot \mid x_{h'}, \pi_{h'}(x_{h'}))$ for $h \le h' < H$. The trajectory law
is the joint law of $(x_h, x_{h+1}, \dots, x_{h+k})$, a probability mass function on the sequences
$(\omega_0, \dots, \omega_k)$ of states, with $\omega_i$ standing for $x_{h+i}$: for $k = 0$ it is
the point mass at $(x)$; for $k \ge 1$ it draws $y$ from $P_h(\cdot \mid x, \pi_h(x))$, then
$(\omega'_0, \dots, \omega'_{k-1})$ from the trajectory law of $\pi$ started in $y$ at stage
$h + 1$, and returns $(x, \omega'_0, \dots, \omega'_{k-1})$.

Stages are numbered from $0$: stage $h$ here is stage $h + 1$ when the stages are numbered
$1, \dots, H$.

## Sources

- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably Efficient?*, NeurIPS 2018, Section 2, which generates the states this way, with stages $1, \dots, H$, and does not write out their joint law.
