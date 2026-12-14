# Two-state and composite MDPs for the diameter lower bound

Let $A' \ge 1$ and $k \ge 1$ be integers and let $\delta$ and $\varepsilon$ be reals with $0 < \delta \le \frac12$ and $0 \le \varepsilon \le 1 - 2\delta$, so that $\delta$, $\delta + \varepsilon$, $1 - \delta$ and $1 - \delta - \varepsilon$ lie in $(0, 1)$.

- **The two-state MDP.** It is the [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md) with the two states $s_\circ$, the initial state, and $s_p$, the actions $1, \dots, A'$, the deterministic rewards $r(s_\circ, a) = 0$ and $r(s_p, a) = 1$ for every action $a$, and the transition probabilities $p(s_p \mid s_\circ, a) = \delta$ for every action $a$ except a single *good* action $a^*$, for which $p(s_p \mid s_\circ, a^*) = \delta + \varepsilon$, and $p(s_\circ \mid s_p, a) = \delta$ for every action $a$; the remaining probability stays in the current state.
- **The composite MDP $M$.** Take $k$ copies of the two-state MDP with $A'$ actions, of which only one copy has a good action $a^*$; in the other copies every action has $p(s_p \mid s_\circ, a) = \delta$. Number the copies $1, \dots, k$, and make their states $s_\circ$ the nodes of the complete $A'$-ary tree in breadth-first order: node $1$ is the root, and the children of node $i$ are the nodes $A'(i - 1) + 2, \dots, A' i + 1$ that are at most $k$. Add $A' + 1$ further actions in every state, with deterministic transitions and reward $0$ in every state. In the $s_p$-states they do not leave the state. In the state $s_\circ$ of copy $i$, one of them moves to the state $s_\circ$ of the parent of $i$, and the other $A'$ move to the states $s_\circ$ of its children, one each; an action with no such target (toward the parent at the root, or toward a child that does not exist) leaves the state unchanged. Write $i^*$ for the copy that has the good action and $s_\circ^*$ for its state $s_\circ$.
- **The merged MDP $M'$.** It is the two-state MDP of the first item with $kA'$ actions, indexed by the pairs $(i, a)$ of a copy $i$ and an action $a \in \{1, \dots, A'\}$ and numbered $1, \dots, kA'$, whose good action is the pair $(i^*, a^*)$: in $s_p$ every one of the $kA'$ actions returns to $s_\circ$ with probability $\delta$, and $s_\circ$ is the initial state. Write $\mathbb P_a$ and $\mathbb E_a$ for probabilities and expectations in $M'$ when $a \in \{1, \dots, kA'\}$ is the good action, and $\mathbb P_{\mathrm{unif}}$ and $\mathbb E_{\mathrm{unif}}$ when there is no good action, that is, when $p(s_p \mid s_\circ, a) = \delta$ for every action. For a run of $T$ steps, $N_p$ and $N_\circ$ are the numbers of visits to $s_p$ and to $s_\circ$, and, for an action $a$, $N_\circ^*(a)$ is the number of steps $t \le T$ with $s_t = s_\circ$ at which $a$ is chosen.

In the lower bound, $\delta = 4/D$ for the target diameter $D$, $k = \lfloor S/2 \rfloor$ and $A' = \lfloor (A - 1)/2 \rfloor$ for the numbers $S$ and $A$ of states and actions, and $0 < \varepsilon < \delta$.

## Depends on

- [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)

## Proof depends on

None.

## Sources

- T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), 1563–1600, [PDF](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf): Section 6, p. 1582 (the two-state MDP of Figure 3, with $A' = \lfloor (A-1)/2 \rfloor$ actions, $\delta = 4/D$ and $0 < \varepsilon < \delta$; the $k = \lfloor S/2 \rfloor$ copies of which only one has a good action), p. 1583 (the $A' + 1$ additional actions, the $A'$-ary tree of Figure 4, and the merged MDP $M'$ with $kA'$ actions, of which the source says: "in the analysis we will consider the simpler MDP where all $s_\circ$-states are identified. We set this state to be the initial state. This MDP is equivalent to a single MDP $M'$ like the one in Figure 3 with $kA'$ actions"; the notation $\mathbb E_{\mathrm{unif}}$, $\mathbb E_a$, $N_p$, $N_\circ$ and $N_\circ^*$), and Lemma 13, p. 1585 (the parameters $\delta \le \frac12$ and $\varepsilon \le 1 - 2\delta$).
