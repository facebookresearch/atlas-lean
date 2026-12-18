# Esparza-Ganty-Leroux-Majumdar theorem: well-specification of population protocols is decidable

Whether a population protocol is well specified, meaning it computes some predicate, is decidable, and the problem is at least as hard as reachability in Petri nets.

Let a population protocol have finite state set $Q$, input alphabet $\Sigma$, transitions and output map as in the population-protocol model, with global fairness. The protocol is well specified if for every input $x$ with $|x|\ge2$ all fair executions from the initial configuration stabilize to the same output value $\psi(x)$; it then computes $\psi$.

**Theorem (Esparza, Ganty, Leroux and Majumdar, 2017).** Under the hypotheses above, the well-specification problem for population protocols is decidable, and it is at least as hard as the reachability problem for Petri nets; moreover, given a well-specified protocol and a Presburger formula $\varphi$, it is decidable whether the protocol computes $\varphi$:

$$
\{\,\mathcal P:\ \mathcal P\ \text{well specified}\,\}\ \text{is decidable and}\ \ \mathrm{PN\text{-}REACH}\ \le\ \mathrm{WS}.
$$

Decidability rests on reachability for Petri nets and on semilinear inductive invariants; the reduction from reachability shows that no algorithm can avoid that difficulty.

## Depends on

None.

## Proof depends on

- [Reachability in Petri nets is decidable](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/reachability-is-decidable.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Population protocols as Petri nets with global fairness; bottom strongly connected components of the reachability graph.
2. Reduction of well-specification to reachability questions between semilinear sets of configurations.
3. Decision procedure using decidability of Petri-net reachability and semilinear invariants.
4. Hardness by reduction from reachability, and the correctness-checking corollary.

## Sources

- [J. Esparza, P. Ganty, J. Leroux and R. Majumdar, *Verification of population protocols*, Acta Informatica 54(2) (2017), 191-215.](https://doi.org/10.1007/s00236-016-0272-3)
