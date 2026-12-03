# Bayes correlated equilibrium

Fix finitely many players $i = 1, \dots, I$ and a finite set $\Theta$ of payoff states. A *basic game* $G = ((A_i, u_i)_{i=1}^I, \psi)$ consists of a finite action set $A_i$ and a utility function $u_i : A \times \Theta \to \mathbb{R}$ for each player, where $A = A_1 \times \dots \times A_I$, and a common prior $\psi$ on $\Theta$ with full support. An *information structure* $S = ((T_i)_{i=1}^I, \pi)$ consists of a finite signal set $T_i$ for each player, with $T = T_1 \times \dots \times T_I$, and a signal distribution $\pi : \Theta \to \Delta(T)$. A *decision rule* of $(G, S)$ is a map $\sigma : T \times \Theta \to \Delta(A)$.

A decision rule $\sigma$ is *obedient* for $(G, S)$ if, for every player $i$, every signal $t_i \in T_i$ and all actions $a_i, a_i' \in A_i$,

$$
\sum_{a_{-i}, t_{-i}, \theta} \psi(\theta)\, \pi((t_i, t_{-i}) \mid \theta)\, \sigma((a_i, a_{-i}) \mid (t_i, t_{-i}), \theta)\, \bigl[u_i((a_i, a_{-i}), \theta) - u_i((a_i', a_{-i}), \theta)\bigr] \ge 0 .
$$

A *Bayes correlated equilibrium* (BCE) of $(G, S)$ is an obedient decision rule. The *outcome* induced by $\sigma$ is $\nu : \Theta \to \Delta(A)$,

$$
\nu(a \mid \theta) = \sum_{t \in T} \sigma(a \mid t, \theta)\, \pi(t \mid \theta),
$$

and a BCE outcome of $(G, S)$ is an outcome induced by some BCE of $(G, S)$.

Read as a mediator's recommendation scheme, $\sigma$ draws an action profile after seeing the state and every player's signal and tells each player only her own action; obedience says that no player, knowing her signal and her recommendation, gains by deviating. With a single state, the BCE outcomes of $(G, S)$ are exactly the [correlated equilibria](../../../../GameTheory/noncooperative-games/correlated-equilibria/is-correlated-eq.md) of the complete-information game with action sets $A_i$ and costs $c_i = -u_i(\cdot, \theta)$, $\theta$ the single state, whatever $S$ is: summing the obedience inequalities of a BCE over $t_i$ gives the correlated-equilibrium inequalities for its outcome, and conversely a correlated equilibrium $\nu$, played as $\sigma(\cdot \mid t) = \nu$ for every $t$, satisfies each obedience inequality, which is then the correlated-equilibrium inequality multiplied by the probability of $t_i$. With one player and the null information structure, a BCE is a joint distribution of states and actions under which every recommended action is optimal against the posterior it induces.

## Depends on

- [Correlated equilibrium](../../../../GameTheory/noncooperative-games/correlated-equilibria/is-correlated-eq.md)

## Proof depends on

None: a definition has no proof.

## Sources

- D. Bergemann and S. Morris, "Bayes correlated equilibrium and the comparison of information structures in games", *Theoretical Economics* 11(2) (2016), 487–522, <https://doi.org/10.3982/te1808>: Section 2.1 (basic game, information structure, decision rule (1)), Definitions 1 and 2, and the definition of outcome in Section 4.
