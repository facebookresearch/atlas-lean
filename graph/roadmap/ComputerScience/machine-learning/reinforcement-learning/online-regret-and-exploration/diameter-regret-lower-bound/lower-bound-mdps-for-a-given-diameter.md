# Two-state and composite MDPs for the diameter lower bound

Let $A' \ge 1$ and $k \ge 1$ be integers and let $\delta$ and $\varepsilon$ be reals with $0 < \delta \le \frac12$ and $0 \le \varepsilon \le 1 - 2\delta$, so that $\delta$, $\delta + \varepsilon$, $1 - \delta$ and $1 - \delta - \varepsilon$ lie in $(0, 1)$.

- **The two-state MDP.** It is the [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md) with the two states $s_\circ$, the initial state, and $s_p$, the actions $1, \dots, A'$, the deterministic rewards $r(s_\circ, a) = 0$ and $r(s_p, a) = 1$ for every action $a$, and the transition probabilities $p(s_p \mid s_\circ, a) = \delta$ for every action $a$ except a single *good* action $a^*$, for which $p(s_p \mid s_\circ, a^*) = \delta + \varepsilon$, and $p(s_\circ \mid s_p, a) = \delta$ for every action $a$; the remaining probability stays in the current state.
- **The composite MDP $M$.** Take $k$ copies of the two-state MDP with $A'$ actions, of which only one copy has a good action $a^*$; in the other copies every action has $p(s_p \mid s_\circ, a) = \delta$. Add $A' + 1$ further actions in every state, with deterministic transitions and reward $0$ in every state. In the $s_p$-states they do not leave the state. On the $k$ states $s_\circ$ they induce an $A'$-ary tree structure: one action goes toward the root, and $A'$ actions go toward the leaves. Write $s_\circ^*$ for the state $s_\circ$ of the copy that has the good action.
- **The merged MDP $M'$.** Identify all $k$ states $s_\circ$ of $M$ into one state $s_\circ$, the initial state, and keep only the actions of the copies. The result is the two-state MDP with $kA'$ actions, numbered $1, \dots, kA'$, whose good action is the pair $(s_\circ^*, a^*)$. Write $\mathbb P_a$ and $\mathbb E_a$ for probabilities and expectations in $M'$ when $a \in \{1, \dots, kA'\}$ is the good action, and $\mathbb P_{\mathrm{unif}}$ and $\mathbb E_{\mathrm{unif}}$ when there is no good action, that is, when $p(s_p \mid s_\circ, a) = \delta$ for every action. For a run of $T$ steps, $N_p$ and $N_\circ$ are the numbers of visits to $s_p$ and to $s_\circ$, and $N_\circ^*$ is the number of steps at which the good action is chosen in state $s_\circ$.

In the lower bound, $\delta = 4/D$ for the target diameter $D$, $k = \lfloor S/2 \rfloor$ and $A' = \lfloor (A - 1)/2 \rfloor$ for the numbers $S$ and $A$ of states and actions, and $0 < \varepsilon < \delta$.

## Depends on

- [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)

## Proof depends on

None.

## Sources

- T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), 1563–1600, [PDF](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf): Section 6, p. 1582 (the two-state MDP of Figure 3, with $A' = \lfloor (A-1)/2 \rfloor$ actions, $\delta = 4/D$ and $0 < \varepsilon < \delta$; the $k = \lfloor S/2 \rfloor$ copies of which only one has a good action), p. 1583 (the $A' + 1$ additional actions, the $A'$-ary tree of Figure 4, and the merged MDP $M'$ with $kA'$ actions, in which "all $s_\circ$-states are identified" and which is set as the initial state; the notation $\mathbb E_{\mathrm{unif}}$, $\mathbb E_a$, $N_p$, $N_\circ$ and $N_\circ^*$), and Lemma 13, p. 1585 (the parameters $\delta \le \frac12$ and $\varepsilon \le 1 - 2\delta$).
