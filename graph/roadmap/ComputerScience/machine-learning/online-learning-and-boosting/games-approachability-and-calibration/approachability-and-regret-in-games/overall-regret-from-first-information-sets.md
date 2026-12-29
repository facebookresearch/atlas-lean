# Overall regret from first information sets

For a player $i$ in a finite extensive-form game with perfect recall, let $\mathcal I_i$ be the set of all their information sets. Let $\mathcal I_i^0$ consist of those with no earlier move by $i$ on any history leading to them.

Given $T\ge 1$ behavior profiles $\sigma^1,\ldots,\sigma^T$, let $\sigma^t_{-i}$ denote the other players' strategies in round $t$ and $u_i$ the expected terminal payoff of $i$. Choose a fixed behavior strategy $\tau_i$ maximizing $\sum_{t=1}^T u_i(\tau_i,\sigma^t_{-i})$. Write $R_i^T$ for average overall regret and $F_i^T(I,\tau_i)$ for full cumulative counterfactual regret at $I$.

Let $\pi_i^{\tau_i}(I)$ be the own reach under $\tau_i$. For each action $a\in A(I)$, let $\tau_i(I)(a)$ be its probability at $I$ and $C_i^T(I,a)$ its cumulative counterfactual regret. Then

$$
\begin{aligned}
T R_i^T
  &=\sum_{I\in\mathcal I_i^0}F_i^T(I,\tau_i) \\
  &=\sum_{I\in\mathcal I_i}\pi_i^{\tau_i}(I)
    \sum_{a\in A(I)}\tau_i(I)(a)C_i^T(I,a).
\end{aligned}
$$

If $i$ has no information sets, both sums and the regret are zero.

## Depends on

- [Finite extensive-form game with information sets](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md)
- [Perfect recall](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md)
- [Behavior Strategy](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md)
- [Counterfactual reach and utility](counterfactual-reach-and-utility.md)
- [Immediate counterfactual regret](immediate-counterfactual-regret.md)
- [Expected Payoff](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/expected-payoff.md)
- [Average overall regret in extensive-form games](average-overall-regret-in-extensive-games.md)
- [Decomposition of full counterfactual regret](full-counterfactual-regret-decomposition.md)

## Proof depends on

- [Decomposition of full counterfactual regret](full-counterfactual-regret-decomposition.md)

## Sources

- R. Gibson, [*Regret Minimization in Games and the Development of Champion Multiplayer Computer Poker-Playing Agents*](https://doi.org/10.7939/R39P2WF2V), PhD thesis, University of Alberta (2014), [University of Alberta PDF](https://poker.cs.ualberta.ca/publications/gibson.phd.pdf), §2.2, (2.2), p. 15, for cumulative regret; §5.1, (5.1) and Theorem 5.1, p. 56, including the empty case; Appendix C.2, proof of Theorem 5.1, p. 133, for both equalities.
