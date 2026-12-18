# Rested Markov bandit

Let $k \ge 1$. For every arm $i \in \{1, \dots, k\}$, let $(S_i, P_i, r_i)$ be a
[finite Markov arm](../../../../../heuristic-search-and-planning/markov-decision-processes/markov-arm.md): a finite set
$S_i$ of states, a transition matrix $P_i$ on $S_i$ with nonnegative entries and rows summing to $1$, and a reward
function $r_i : S_i \to \mathbb{R}$. A joint state is a tuple $x = (x(1), \dots, x(k))$ in
$S = S_1 \times \dots \times S_k$. The rested Markov bandit with these arms is the
[Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md) with state set $S$ and
action set $\{1, \dots, k\}$, every arm being available in every joint state, in which arm $a$ played in the joint
state $x$ yields the reward $r_a(x(a))$ and moves $x$ to the joint state $y$ with probability

$$
p(x, a, y) = P_a\bigl(x(a), y(a)\bigr) \prod_{b \ne a} \mathbf{1}\{y(b) = x(b)\}.
$$

The played arm moves according to its own transition matrix, and every other arm keeps its state. This Markov decision
process is [stochastic](../../../../../heuristic-search-and-planning/value-iteration/stochastic.md).

A policy for the bandit is a
[history-dependent randomized policy](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
of this process. After each history $h_t = (x_0, a_0, x_1, \dots, a_{t-1}, x_t)$ with $t \ge 0$, made of the joint
states seen and the arms played so far, it gives a probability distribution $\pi(\cdot \mid h_t)$ on the arms, and the
arm $a_t$ of round $t$ is drawn from it. A policy and an initial joint state $x_0$ determine the law of the histories
of every length.

## Remarks

The source's claims beyond the statement above. The source observes that one state space and one transition kernel
for all the chains is no restriction: the state spaces of the arms can be merged into one whose kernel splits into a
separate block for each arm (§35.4.2, p. 449). It also places these bandits among discounted Markov decision processes
(§35.6, Note 4, p. 455).

## Depends on

- [Finite Markov arm](../../../../../heuristic-search-and-planning/markov-decision-processes/markov-arm.md)
- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [History-dependent randomized policies and trajectory laws](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)

## Proof depends on

None.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), §35.4.2,
  pp. 449–450: the bandit with Markov arms, its protocol (Figure 35.3, p. 450) and its policies (p. 449). The source
  takes Borel state spaces, one state space, transition kernel and reward function shared by all arms, and rounds
  numbered from $1$; the page takes a finite state space, a transition matrix and a reward function for each arm, and
  rounds numbered from $0$. <https://tor-lattimore.com/downloads/book/book.pdf>
