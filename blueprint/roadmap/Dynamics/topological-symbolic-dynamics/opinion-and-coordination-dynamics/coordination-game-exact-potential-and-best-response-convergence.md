# Exact potential and best-response convergence in networked coordination games

On any finite undirected simple graph $G = (V, E)$, the binary symmetric $2 \times 2$ networked coordination game with matching payoffs $q$ (for $A$) and $1 - q$ (for $B$) is an exact potential game. Consequently, every asynchronous sequence of strictly improving unilateral deviations terminates at a pure Nash equilibrium.

## Statement

Let $G = (V, E)$ be a finite undirected simple graph and let $q \in \mathbb{R}$. Each vertex $u \in V$ selects strategy $s_u \in \{A, B\}$ and receives total payoff

$$
U_u(s) = \sum_{v \in N_G(u)} \Bigl(q\,\mathbf{1}_{s_u = s_v = A} + (1 - q)\,\mathbf{1}_{s_u = s_v = B}\Bigr).
$$

Define $\Phi : \{A, B\}^V \to \mathbb{R}$ by summing the pairwise coordination payoff once over each undirected edge:

$$
\Phi(s) = \sum_{\{u, v\} \in E} \Bigl(q\,\mathbf{1}_{s_u = s_v = A} + (1 - q)\,\mathbf{1}_{s_u = s_v = B}\Bigr).
$$

Then:

1. (**Exact potential property.**) For every profile $s \in \{A, B\}^V$, every player $u \in V$, and every unilateral deviation $s_u' \in \{A, B\}$,

    $$
    \Phi(s_u', s_{-u}) - \Phi(s_u, s_{-u}) = U_u(s_u', s_{-u}) - U_u(s_u, s_{-u}).
    $$

2. (**Finite improvement property and equilibrium reachability.**) From any initial strategy profile $s(0) \in \{A, B\}^V$, every sequence of strictly payoff-improving asynchronous single-player best-response steps terminates after finitely many steps at a pure Nash equilibrium of the networked coordination game.

## Proof idea

When only vertex $u$ changes strategy from $s_u$ to $s_u'$, every edge $\{x, y\} \in E$ with $u \notin \{x, y\}$ keeps the same endpoints and cancels in $\Phi(s_u', s_{-u}) - \Phi(s_u, s_{-u})$. The remaining edges are precisely $\{\{u, v\} : v \in N_G(u)\}$, each contributing once to $\Phi$ and once to $U_u$, giving the exact potential identity. Since $\{A, B\}^V$ is finite, the generalized ordinal potential theorem implies the finite improvement property and finite-time convergence to a pure Nash equilibrium.

## Depends on

- [Networked coordination game and contagion threshold](../../../GameTheory/noncooperative-games/potential-games/network-contagion-and-influence/networked-coordination-game-and-contagion-threshold.md)
- [Generalized ordinal potentials give the finite improvement property](../../../GameTheory/noncooperative-games/potential-games/potential-game-characterizations/generalized-ordinal-potentials-give-the-finite-improvement-property.md)

## Proof depends on

- [Networked coordination game and contagion threshold](../../../GameTheory/noncooperative-games/potential-games/network-contagion-and-influence/networked-coordination-game-and-contagion-threshold.md)
- [Generalized ordinal potentials give the finite improvement property](../../../GameTheory/noncooperative-games/potential-games/potential-game-characterizations/generalized-ordinal-potentials-give-the-finite-improvement-property.md)

## Sources

- D. Monderer and L. S. Shapley, ["Potential games"](https://doi.org/10.1006/game.1996.0044), *Games and Economic Behavior* 14 (1996), no. 1, 124–143, Section 2, Lemma 2.3.
- S. Morris, ["Contagion"](https://doi.org/10.1111/1467-937X.00121), *The Review of Economic Studies* 67 (2000), no. 1, 57–78.
- N. Nisan, T. Roughgarden, É. Tardos, and V. V. Vazirani (eds.), [*Algorithmic Game Theory*](https://doi.org/10.1017/CBO9780511800481), Cambridge University Press, 2007, Chapter 24 (J. Kleinberg, "Cascading behavior in networks: algorithmic and economic issues").
